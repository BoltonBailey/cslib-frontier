/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Discharge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Internal outer `refine(ε)` loop invariant and phase bounds

Defines the outer relabel-to-front loop invariant (`RefineInv`), lexicographic termination measure
(`refineRank`), global scan-and-relabel work potential (`totalWork`), remaining relabel budget
(`remRel`), and proves `refine_step_inv`, `initRefineState_inv`, `refinePhase_inv`, and
`refinePhase_core_bounds` shared by `Solver` and the Word-RAM refinement proofs.

## Implementation notes

* Re-exports `Internal.Discharge` publicly because `RefineInv`, `RefineStepPost`, and
  `refineInv_to_dischargeInit` expose `DischargeResult`, `DischargeInv`, `discharge`, and `uWork`.
* `totalWork_sub_eq_uWork_sub` factors the accounting identity relating global `totalWork` drops to
  the active vertex's `uWork u` drop out of `refine_step_inv`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

/-! ### Outer `RefineInv`, work potentials, and `refineLoop` specification -/

section RefineInvariants

/-- Outer relabel-to-front loop invariant for one `refine(ε)` phase. -/
structure RefineInv {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (st : RefineState M) : Prop where
  /-- Current pseudoflow and potentials are `ε`-optimal. -/
  epsOpt : st.flow.IsEpsOptimal st.pi (ε : ℤ)
  /-- `st.ord` is a topological order of the admissible graph. -/
  ordOk : AdmissibleOrdered st.flow st.pi st.ord
  /-- Scan position lies in `[0, n]`. -/
  posLe : st.pos ≤ n
  /-- Every vertex strictly before `st.pos` in `st.ord` is inactive. -/
  prefixInact : ∀ i < st.pos, ∀ x, st.ord[i]? = some x → st.flow.excess x ≤ 0
  /-- Every vertex cursor lies in `[0, 2 * n]`. -/
  curLe : ∀ x, st.cur x ≤ 2 * n
  /-- No residual arc before `st.cur x` is admissible. -/
  curInv : ∀ x j (_hj : j < st.cur x) (hj2 : j < 2 * n),
    ¬ st.flow.IsAdmissible st.pi (slotArc x j hj2)
  /-- Vertices with negative excess retain `π₀`. -/
  deficitEq : ∀ w, st.flow.excess w < 0 → st.pi w = π₀ w
  /-- Potential drop equals `relCount v * ε`. -/
  piTrack : ∀ v, st.pi v = π₀ v - (st.relCount v : ℤ) * (ε : ℤ)
  /-- Per-vertex relabel count is at most `3 * (n - 1)`. -/
  relBound : ∀ v, st.relCount v ≤ 3 * (n - 1)
  /-- Nonsaturating push bound `(∑ v, relCount v) * (n - 1) + st.pos`. -/
  nspBound : st.nonsatPushes ≤ (∑ v : Fin n, st.relCount v) * (n - 1) + st.pos

/-- Lexicographic outer termination measure for `refineLoop`. -/
@[expose] def refineRank {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  (3 * n * (n - 1) - ∑ v : Fin n, st.relCount v) * n + (n - st.pos)

/-- Total remaining per-vertex scan-and-relabel work across all vertices in `st`. -/
@[expose] def totalWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  ∑ v : Fin n, ((3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))

/-- Remaining global relabel budget in `st`. -/
@[expose] def remRel {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  3 * n * (n - 1) - ∑ v : Fin n, st.relCount v

private theorem sum_relCount_le {n : ℕ} {rel : Fin n → ℕ} (hb : ∀ v, rel v ≤ 3 * (n - 1)) :
    (∑ v : Fin n, rel v) ≤ 3 * n * (n - 1) := by
  calc (∑ v : Fin n, rel v)
      ≤ ∑ _ : Fin n, 3 * (n - 1) := Finset.sum_le_sum fun v _ => hb v
    _ = n * (3 * (n - 1)) := by simp
    _ = 3 * n * (n - 1) := by rw [← Nat.mul_assoc, Nat.mul_comm n 3]

private theorem sum_fin_add_of_eq_other {n : ℕ} {f₀ f₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → f₁ v = f₀ v) :
    (∑ v : Fin n, f₁ v) + f₀ u = (∑ v : Fin n, f₀ v) + f₁ u := by
  rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ f₀ (Finset.mem_univ u),
    Finset.sum_congr rfl fun v hv => hother v (Finset.mem_erase.mp hv).1,
    Nat.add_right_comm (f₁ u), Nat.add_comm (f₁ u), Nat.add_right_comm (f₀ u)]

private theorem sum_relCount_ge_of_inc {n : ℕ} {rel₀ rel₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → rel₁ v = rel₀ v) (hinc : rel₀ u + 1 ≤ rel₁ u) :
    (∑ v : Fin n, rel₀ v) + 1 ≤ ∑ v : Fin n, rel₁ v := by
  have h := sum_fin_add_of_eq_other hother
  omega

private theorem totalWork_sub_eq_uWork_sub {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {st : RefineState M} {res : DischargeResult M} {u : Fin n}
    (hrel_other : ∀ v, v ≠ u → res.relCount v = st.relCount v)
    (hcur_other : ∀ v, v ≠ u → res.cur v = st.cur v)
    (huw_le : uWork u res ≤ uWork u (initDischarge st)) (ord' : List (Fin n)) (pos' : ℕ) :
    totalWork ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ ≤
        totalWork st ∧
      totalWork st -
          totalWork ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ =
        uWork u (initDischarge st) - uWork u res := by
  have hsum := sum_fin_add_of_eq_other (u := u)
    (f₀ := fun v => (3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))
    (f₁ := fun v => (3 * (n - 1) - res.relCount v) * (2 * n + 1) + (2 * n - res.cur v))
    fun v hvu => by simp only [hrel_other v hvu, hcur_other v hvu]
  unfold totalWork at hsum ⊢
  unfold uWork at huw_le ⊢
  dsimp only [initDischarge] at huw_le ⊢
  omega

theorem refineLoop_of_not_lt {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (st : RefineState M)
    (h : ¬ st.pos < n) : ∀ fuel, refineLoop M ε fuel st = st
  | 0 => rfl
  | fuel + 1 => by simp [refineLoop, h]

theorem refineLoop_succ_eq {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (fuel : ℕ)
    (st : RefineState M) :
    refineLoop M ε (fuel + 1) st = refineLoop M ε fuel (refineLoop M ε 1 st) := by
  conv_lhs => unfold refineLoop
  conv_rhs =>
    rhs
    unfold refineLoop
  by_cases hpos : st.pos < n
  · simp only [hpos, ↓reduceIte]
    cases hget : st.ord[st.pos]? with
    | none =>
      dsimp only [refineLoop]
      induction fuel with
      | zero => rfl
      | succ k _ => simp [refineLoop, hpos, hget]
    | some u => rfl
  · simp only [hpos, ↓reduceIte]
    exact (refineLoop_of_not_lt M ε st hpos fuel).symm

theorem refineInv_to_dischargeInit {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} {st : RefineState M}
    (hinv : RefineInv M ε f₀ π₀ st) (u : Fin n) :
    DischargeInv M ε f₀ π₀ st.ord st.pos u st.relCount st.nonsatPushes (initDischarge st) ∧
      dischargeRank u (initDischarge st) ≤ (3 * n + 1) * (2 * n + 1) + 2 := by
  refine ⟨{ epsOpt := hinv.epsOpt
            ordOk := by simpa [initDischarge] using hinv.ordOk
            prefixInact := fun _ => hinv.prefixInact
            curLe := hinv.curLe
            curInv := hinv.curInv
            deficitEq := hinv.deficitEq
            piTrack := hinv.piTrack
            relBound := hinv.relBound
            relOther := fun _ _ => rfl
            relMono := le_rfl
            relIf := fun h => by simp at h
            relNot := fun _ => rfl
            nspBound := by simp }, ?_⟩
  unfold dischargeRank uWork
  have h2 := Nat.mul_le_mul_right (2 * n + 1)
    ((Nat.sub_le (3 * (n - 1)) (st.relCount u)).trans (Nat.mul_le_mul_left 3 (Nat.sub_le n 1)))
  have h1 : (if 0 < st.flow.excess u then 1 else 0) ≤ 1 := by
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le 1
  rw [Nat.add_mul, one_mul, ← Nat.add_assoc (3 * n * (2 * n + 1))]
  exact (Nat.add_le_add (Nat.add_le_add h2 (Nat.sub_le (2 * n) (st.cur u))) h1).trans
    (Nat.le_add_right _ 2)

theorem refineLoop_one_eq {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {st : RefineState M} {u : Fin n} (hpos : st.pos < n) (hget : st.ord[st.pos]? = some u) :
    refineLoop M ε 1 st =
      refineNext st (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)) := by
  simp only [refineLoop, refineNext, hpos, ↓reduceIte, hget]

/-- Bundled postcondition for one outer step `st' = refineLoop M ε 1 st` discharging vertex `u`. -/
structure RefineStepPost {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (st : RefineState M) (u : Fin n) (st' : RefineState M) : Prop where
  /-- `RefineInv` is preserved. -/
  inv : RefineInv M ε f₀ π₀ st'
  /-- `refineRank` strictly decreases. -/
  rank_lt : refineRank st' < refineRank st
  /-- `totalWork` is nonincreasing. -/
  totalWork_le : totalWork st' ≤ totalWork st
  /-- The drop in `totalWork` matches the drop in `uWork u` during `discharge`. -/
  totalWork_diff :
    totalWork st - totalWork st' =
      uWork u (initDischarge st) -
        uWork u (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st))
  /-- `remRel` drops by at least `1` on a relabel and is preserved otherwise. -/
  remRel_step :
    if (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)).didRelabel then
      remRel st' + 1 ≤ remRel st
    else remRel st' = remRel st

theorem refine_step_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (st : RefineState M) (hinv : RefineInv M ε f₀ π₀ st) (hpos : st.pos < n)
    {u : Fin n} (hget : st.ord[st.pos]? = some u) :
    RefineStepPost M ε f₀ π₀ st u (refineLoop M ε 1 st) := by
  obtain ⟨hr₀_inv, hr₀_rank⟩ := refineInv_to_dischargeInit hinv u
  obtain ⟨hdis_inv, hex_u_le⟩ :=
    discharge_spec hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)
      hr₀_inv hr₀_rank
  obtain ⟨huw_le, hcur_other⟩ :=
    discharge_cur_other_and_uWork hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2)
      (initDischarge st) hr₀_inv
  set res := discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st) with hres
  have hnsp_res : res.nonsatPushes ≤ st.nonsatPushes + 1 := by
    simpa only [hex_u_le, ↓reduceIte] using hdis_inv.nspBound
  have htw_eq := totalWork_sub_eq_uWork_sub hdis_inv.relOther hcur_other huw_le
  have mkInv : ∀ (ord' : List (Fin n)) (pos' : ℕ),
      AdmissibleOrdered res.flow res.pi ord' → pos' ≤ n →
      (∀ i < pos', ∀ x : Fin n, ord'[i]? = some x → res.flow.excess x ≤ 0) →
      res.nonsatPushes ≤ (∑ v : Fin n, res.relCount v) * (n - 1) + pos' →
      RefineInv M ε f₀ π₀ ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ :=
    fun _ _ hord hple hpre hnsp =>
      { epsOpt := hdis_inv.epsOpt, ordOk := hord, posLe := hple, prefixInact := hpre
        curLe := hdis_inv.curLe, curInv := hdis_inv.curInv, deficitEq := hdis_inv.deficitEq
        piTrack := hdis_inv.piTrack, relBound := hdis_inv.relBound, nspBound := hnsp }
  rw [refineLoop_one_eq hpos hget, refineNext]
  cases hdid : res.didRelabel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi st.ord := by
      simpa only [hdid, Bool.false_eq_true, ↓reduceIte] using hdis_inv.ordOk
    have hsum_eq : (∑ v : Fin n, res.relCount v) = ∑ v : Fin n, st.relCount v :=
      Finset.sum_congr rfl fun v _ =>
        if hvu : v = u then hvu ▸ hdis_inv.relNot hdid else hdis_inv.relOther v hvu
    have hinv' := mkInv st.ord (st.pos + 1) hord_res (Nat.succ_le_of_lt hpos)
      (fun i hi x hgx => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
        (fun hi' => hdis_inv.prefixInact hdid i hi' x hgx)
        (fun hi' => (Option.some.inj (hget.symm.trans (hi' ▸ hgx))) ▸ hex_u_le))
      (hsum_eq.symm ▸ hnsp_res.trans (Nat.add_le_add_right hinv.nspBound 1))
    obtain ⟨htw1, htw2⟩ := htw_eq st.ord (st.pos + 1)
    exact ⟨hinv', by
        simp only [refineRank, ← hres, hsum_eq]
        exact Nat.add_lt_add_left (Nat.sub_lt_sub_left hpos (Nat.lt_succ_self _)) _,
      htw1, htw2, by simp only [remRel, ← hres, hdid, Bool.false_eq_true, ↓reduceIte, hsum_eq]⟩
  · simp only [↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi (moveToFront st.ord st.pos) := by
      simpa only [hdid, ↓reduceIte] using hdis_inv.ordOk
    have hsum_inc : (∑ v : Fin n, st.relCount v) + 1 ≤ ∑ v : Fin n, res.relCount v :=
      sum_relCount_ge_of_inc hdis_inv.relOther (hdis_inv.relIf hdid)
    have hsum_le : (∑ v : Fin n, res.relCount v) ≤ 3 * n * (n - 1) :=
      sum_relCount_le hdis_inv.relBound
    have hinv' := mkInv (moveToFront st.ord st.pos) 1 hord_res (Nat.zero_lt_of_lt hpos)
      (fun i hi x hgx => by
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        rw [moveToFront_eq_cons hget, List.getElem?_cons_zero, Option.some.injEq] at hgx
        exact hgx ▸ hex_u_le)
      ((hnsp_res.trans (Nat.add_le_add_right hinv.nspBound 1)).trans
        ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_sub_one_of_lt hpos) _) 1).trans
          (Nat.add_le_add_right
            (Nat.succ_mul _ (n - 1) ▸ Nat.mul_le_mul_right (n - 1) hsum_inc) 1)))
    obtain ⟨htw1, htw2⟩ := htw_eq (moveToFront st.ord st.pos) 1
    have hrem : (3 * n * (n - 1) - ∑ v : Fin n, res.relCount v) + 1 ≤
        3 * n * (n - 1) - ∑ v : Fin n, st.relCount v :=
      Nat.le_sub_of_add_le (by
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact (Nat.add_le_add_left hsum_inc _).trans (Nat.sub_add_cancel hsum_le).le)
    refine ⟨hinv', ?_, htw1, htw2, by simpa only [remRel, ← hres, hdid, ↓reduceIte] using hrem⟩
    unfold refineRank
    rw [← hres]
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.sub_lt (Nat.zero_lt_of_lt hpos) Nat.zero_lt_one) _)
      (((Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n hrem)).trans (Nat.le_add_right _ _))

private theorem refineLoop_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    ∀ (fuel : ℕ) (st : RefineState M),
      RefineInv M ε f₀ π₀ st → refineRank st ≤ fuel →
      RefineInv M ε f₀ π₀ (refineLoop M ε fuel st) ∧ (refineLoop M ε fuel st).pos = n
  | 0, st, hinv, hrank => ⟨hinv, Nat.le_antisymm hinv.posLe (Nat.sub_eq_zero_iff_le.mp
      (Nat.eq_zero_of_le_zero (Nat.le_of_add_left_le hrank)))⟩
  | fuel + 1, st, hinv, hrank => by
    rw [refineLoop_succ_eq]
    by_cases hpos : st.pos < n
    · obtain ⟨hinv₁, hrank₁, _, _, _⟩ := refine_step_inv hε hopt₀ st hinv hpos
        (List.getElem?_eq_getElem ((admissibleOrdered_length_eq hinv.ordOk).symm ▸ hpos))
      exact refineLoop_spec hε hopt₀ fuel _ hinv₁
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrank₁ hrank))
    · rw [refineLoop_of_not_lt M ε st hpos 1, refineLoop_of_not_lt M ε st hpos fuel]
      exact ⟨hinv, Nat.le_antisymm hinv.posLe (not_lt.mp hpos)⟩

theorem initRefineState_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} :
    RefineInv M ε f₀ π₀ (initRefineState M (ofFlow f₀) π₀) ∧
      refineRank (initRefineState M (ofFlow f₀) π₀) ≤ 3 * n * n * n + n + 1 := by
  have h0opt := saturateNeg_zero_optimal M (ofFlow f₀) π₀
  refine ⟨{ epsOpt := fun a ha =>
              (neg_nonpos.mpr (Int.natCast_nonneg ε)).trans (neg_zero (G := ℤ) ▸ h0opt a ha)
            ordOk := ⟨List.nodup_finRange n, List.mem_finRange, fun a ⟨hcap, hlt⟩ =>
              absurd hlt (not_lt_of_ge (neg_zero (G := ℤ) ▸ h0opt a hcap))⟩
            posLe := Nat.zero_le n
            prefixInact := fun _ hi => absurd hi (Nat.not_lt_zero _)
            curLe := fun _ => Nat.zero_le _
            curInv := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
            deficitEq := fun _ _ => rfl
            piTrack := fun _ => by simp
            relBound := fun _ => Nat.zero_le _
            nspBound := by simp }, ?_⟩
  simp only [refineRank, Finset.sum_const_zero, Nat.sub_zero]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.mul_le_mul_left (3 * n)
    (Nat.sub_le n 1))) n).trans (Nat.le_succ _)

theorem refinePhase_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    RefineInv M ε f₀ π₀
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)) ∧
      (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).pos = n := by
  obtain ⟨hinv₀, hrank₀⟩ := initRefineState_inv (M := M) (ε := ε) (f₀ := f₀) (π₀ := π₀)
  exact refineLoop_spec hε hopt (3 * n * n * n + n + 1) _ hinv₀ hrank₀

theorem refinePhase_core_bounds {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    (∀ v, (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).flow.excess v = 0) ∧
      (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).flow.IsEpsOptimal
        (refineLoop M ε (3 * n * n * n + n + 1)
          (initRefineState M (ofFlow f₀) π₀)).pi (ε : ℤ) ∧
      AdmissibleOrdered
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).flow
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).pi
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).ord ∧
      (∑ v : Fin n, (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).relCount v) ≤ 3 * n * (n - 1) ∧
      (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).nonsatPushes ≤ 3 * n ^ 3 ∧
      (∀ v,
        0 ≤ π₀ v - (refineLoop M ε (3 * n * n * n + n + 1)
            (initRefineState M (ofFlow f₀) π₀)).pi v ∧
        π₀ v - (refineLoop M ε (3 * n * n * n + n + 1)
            (initRefineState M (ofFlow f₀) π₀)).pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ)) := by
  obtain ⟨hinv, hpos⟩ := refinePhase_inv hε hopt
  set st := refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)
  have hle0 : ∀ v : Fin n, st.flow.excess v ≤ 0 := fun v => by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hinv.ordOk.mem v)
    have hlen := admissibleOrdered_length_eq hinv.ordOk
    exact hinv.prefixInact i (by omega) v ((List.getElem?_eq_getElem hi).trans (congrArg some hget))
  have hex0 : ∀ v : Fin n, st.flow.excess v = 0 :=
    pseudoflow_excess_eq_zero_of_le_zero f₀ st.flow hle0
  have hsum_rel : (∑ v : Fin n, st.relCount v) ≤ 3 * n * (n - 1) :=
    sum_relCount_le hinv.relBound
  have hnsp : st.nonsatPushes ≤ 3 * n ^ 3 := by
    have h1 := hinv.nspBound
    rw [hpos] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h1 ⊢
      omega
    · have h2 : (∑ v : Fin n, st.relCount v) * (n - 1) ≤ 3 * n * (n - 1) * (n - 1) :=
        Nat.mul_le_mul_right (n - 1) hsum_rel
      have h3 : 3 * n * (n - 1) * (n - 1) + n ≤ 3 * n ^ 3 := by
        rcases n with _ | _ | k
        · exact Nat.zero_le _
        · simp
        · set m := k + 2
          have hsq : (k + 1) * (k + 1) + 1 ≤ m * m := by
            have hm : m * m = (k + 1) * (k + 1) + (k + 1) + (k + 2) := by
              rw [show m = (k + 1) + 1 from rfl, Nat.succ_mul (k + 1), Nat.mul_succ (k + 1)]
            rw [hm, Nat.add_assoc]
            exact Nat.add_le_add_left (Nat.le_add_left 1 _) _
          have h3m : 3 * m * (k + 1) * (k + 1) + m ≤ 3 * m * ((k + 1) * (k + 1) + 1) := by
            rw [Nat.mul_assoc (3 * m) (k + 1) (k + 1),
              Nat.mul_add (3 * m) ((k + 1) * (k + 1)) 1, Nat.mul_one]
            exact Nat.add_le_add_left (Nat.le_mul_of_pos_left m (Nat.succ_pos 2)) _
          exact h3m.trans ((Nat.mul_le_mul_left (3 * m) hsq).trans (by
            rw [pow_succ, Nat.pow_two, Nat.mul_assoc 3, ← Nat.mul_assoc m]))
      exact (h1.trans (Nat.add_le_add_right h2 n)).trans h3
  have hpi : ∀ v, 0 ≤ π₀ v - st.pi v ∧ π₀ v - st.pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ) := fun v => by
    rw [hinv.piTrack v, sub_sub_cancel]
    exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hinv.relBound v)) (Int.natCast_nonneg ε)⟩
  exact ⟨hex0, hinv.epsOpt, hinv.ordOk, hsum_rel, hnsp, hpi⟩

end RefineInvariants

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
