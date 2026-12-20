/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith

/-!
# Short DAG resolution refutations of the ordering principle (`GT_n` and `EGT_n`)

**Stålmarck's `O(n³)` resolution refutation** [Stålmarck][Stalmarck1996]: both the wide ordering
principle `GT_n` (`Cslib.Logic.PL.CNF.ordering`) and its `3`-CNF extension `EGT_n`
(`Cslib.Logic.PL.CNF.orderingExt`) admit cubic-size general (DAG-like) resolution refutations for
every `n ≥ 1`:

* `Cslib.Logic.PL.CNF.refutableInSize_ordering`: `(ordering n).RefutableInSize (n ^ 3)`;
* `Cslib.Logic.PL.CNF.refutableInSize_orderingExt_exact`:
  `(orderingExt n).RefutableInSize (n ^ 3 + 2 * n ^ 2 + 2 * n)`;
* `Cslib.Logic.PL.CNF.refutableInSize_orderingExt`:
  `(orderingExt n).RefutableInSize (5 * n ^ 3)`.

The refutation eliminates element `e = m` at level `m = n - 1, …, 1`. Suppose we have already
derived, for every `j ≤ m`, a clause `C(m + 1, j)` whose literals are all positive variables
`x_{i, j}` with `i ≤ m` and `i ≠ j` (asserting that `j` has a predecessor among `{0, …, m}`).
To derive `C(m, j)` for `j < m` when `x_{m, j} ∈ C(m + 1, j)`, we start from `C(m + 1, m)` and
resolve each literal `x_{i, m}` (`i < m`) with either asymmetry `¬x_{j, m} ∨ ¬x_{m, j}` (when
`i = j`) or transitivity `¬x_{i, m} ∨ ¬x_{m, j} ∨ x_{i, j}` (when `i ≠ j`), obtaining a clause
whose literals are `¬x_{m, j}` and positive literals `x_{i, j}` (`i < m, i ≠ j`). One final
resolution with `C(m + 1, j)` on `x_{m, j}` produces `C(m, j)` in at most `2 * m + 1` new lines.
At `m = 1`, the clause `C(1, 0)` has no allowed literals and is therefore the empty clause `[]`.

For `EGT_n`, unfolding each start/step/stop chain first derives `C(n, j)` in at most `2 * n + 3`
lines per element `j`, after which the exact same elimination runs unchanged.

## Main results

* `Cslib.Logic.PL.CNF.width_le_three_of_mem_orderingExt`: every clause of `EGT_n` has width at
  most `3`.
* `Cslib.Logic.PL.CNF.refutableInSizeAndWidth_ordering`: simultaneous size-and-width refinement
  of the elimination for `GT_n` (`≤ n ^ 3` lines and width
  `≤ if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)` for `n ≥ 1`).
* `Cslib.Logic.PL.CNF.refutableInSize_ordering`: `GT_n` has a DAG resolution refutation of at most
  `n ^ 3` lines for `n ≥ 1`.
* `Cslib.Logic.PL.CNF.refutableInSize_orderingExt_exact`,
  `Cslib.Logic.PL.CNF.refutableInSize_orderingExt`: `EGT_n` has a DAG resolution refutation of at
  most `n ^ 3 + 2 * n ^ 2 + 2 * n ≤ 5 * n ^ 3` lines for `n ≥ 1`.

## References

* [B. Krishnamurthy, *Short proofs for tricky formulas*][Krishnamurthy1985]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
-/

public section

namespace Cslib.Logic.PL

namespace CNF

variable {n : ℕ}

/-- Every clause of `EGT_n` has width at most `3`. -/
theorem width_le_three_of_mem_orderingExt {c : Clause (OrdExtVar n)} (hc : c ∈ orderingExt n) :
    c.width ≤ 3 :=
  (List.toFinset_card_le c).trans (length_le_three_of_mem_orderingExt hc)

/-! ### Generic Stålmarck elimination -/

section Stalmarck

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- A clause asserting that `j` has a predecessor among `{0, …, m - 1}`: every literal is positive
of the form `(rel i j, true)` with `i < m` and `i ≠ j`. -/
private def IsPredClause (rel : Fin n → Fin n → V) (m : ℕ) (j : Fin n) (c : Clause V) : Prop :=
  ∀ l ∈ c, ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = (rel i j, true)

/-- Intermediate invariant during the inner elimination loop for fixed `e = ⟨m, hm⟩` and `j < m`
after eliminating `(rel j e, true)` by asymmetry: every literal of `d` is `(rel e j, false)`,
a positive predecessor `(rel i j, true)` with `i < r ∧ i ≠ j`, or a remaining literal
`(rel i e, true)` with `r ≤ i < m ∧ i ≠ j`. -/
private def IsElimClause (rel : Fin n → Fin n → V) (m r : ℕ) (e j : Fin n)
    (d : Clause V) : Prop :=
  ∀ l ∈ d,
    l = (rel e j, false) ∨
    (∃ i : Fin n, i.val < r ∧ i ≠ j ∧ l = (rel i j, true)) ∨
    (∃ i : Fin n, r ≤ i.val ∧ i.val < m ∧ i ≠ j ∧ l = (rel i e, true))

/-- Every clause satisfying `IsElimClause rel m r ⟨m, hm⟩ j` has width at most `max 3 (n - 1)`. -/
private theorem width_le_of_isElimClause {rel : Fin n → Fin n → V} {m r : ℕ}
    (hm : m < n) {j : Fin n} (hjm : j.val < m) (hr : r ≤ m) {d : Clause V}
    (hd : IsElimClause rel m r ⟨m, hm⟩ j d) : d.width ≤ max 3 (n - 1) := by
  let e : Fin n := ⟨m, hm⟩
  let S := Finset.univ.filter fun i : Fin n => i.val < m
  let U := S.erase j
  let f : Fin n → Literal V := fun i => if i.val < r then (rel i j, true) else (rel i e, true)
  have hsub : d.toFinset ⊆ insert (rel e j, false) (U.image f) := fun l hl => by
    rcases hd l (List.mem_toFinset.1 hl) with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem <| Finset.mem_image.2
        ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩,
          by simp [f, hir]⟩
    · exact Finset.mem_insert_of_mem <| Finset.mem_image.2
        ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_filter.2 ⟨Finset.mem_univ _, him⟩⟩,
          by simp [f, e, show ¬ i.val < r by omega]⟩
  have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjm⟩
  have hS : S.card ≤ m :=
    (Finset.card_le_card_of_injOn Fin.val
      (fun _ hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
      fun _ _ _ _ h => Fin.ext h).trans_eq (Finset.card_range m)
  have hle : d.width ≤ m := by finset_card [Clause.width]
  omega

/-- First step of eliminating `e = ⟨m, hm⟩` for `j < m`: resolves away `(rel j e, true)` with the
asymmetry axiom `[(rel j e, false), (rel e j, false)]` first, keeping width `≤ max 3 (n - 1)`. -/
private theorem elim_asym {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ce : Clause V} (hce_mem : ce ∈ ls) (hce : IsPredClause rel (m + 1) ⟨m, hm⟩ ce) :
    ∃ ext₀ : List (Clause V),
      φ.IsProof (ext₀ ++ ls) ∧ ext₀.length ≤ 2 ∧
      (∀ c ∈ ext₀, c.width ≤ max 3 (n - 1)) ∧
      ∃ d₀ ∈ ext₀ ++ ls, IsElimClause rel m 0 ⟨m, hm⟩ j d₀ := by
  let e : Fin n := ⟨m, hm⟩
  by_cases hje : (rel j e, true) ∈ ce
  · let ax : Clause V := [(rel j e, false), (rel e j, false)]
    have hax : ax ∈ φ := hasym j e hjm
    let d₀ := ce.resolvent ax (rel j e)
    have hd₀ : IsElimClause rel m 0 e j d₀ := fun l hl => by
      rcases Clause.mem_resolvent.1 hl with ⟨hlce, hne⟩ | ⟨hlax, hne⟩
      · obtain ⟨i, him1, hie, rfl⟩ := hce l hlce
        have : i.val ≠ m := Fin.val_ne_of_ne hie
        exact Or.inr (Or.inr ⟨i, Nat.zero_le _, by omega, fun h => hne (by rw [h]), rfl⟩)
      · grind
    have hax_w : ax.width ≤ 3 := (List.toFinset_card_le ax).trans (by simp [ax])
    refine ⟨[d₀, ax],
      (hls.mem hax).resolvent (rel j e) (List.mem_cons_of_mem _ hce_mem) List.mem_cons_self
        hje List.mem_cons_self,
      le_rfl, fun c hc => ?_, d₀, List.mem_cons_self, hd₀⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact width_le_of_isElimClause hm hjm (Nat.zero_le m) hd₀
    · exact (List.mem_singleton.1 hc ▸ hax_w).trans (le_max_left 3 _)
  · refine ⟨[], hls, Nat.zero_le _, by simp, ce, hce_mem, fun l hl => ?_⟩
    obtain ⟨i, him1, hie, rfl⟩ := hce l hl
    have : i.val ≠ m := Fin.val_ne_of_ne hie
    exact Or.inr (Or.inr ⟨i, Nat.zero_le _, by omega, fun h => hje (h ▸ hl), rfl⟩)

/-- Inner transitivity loop over `r ≤ m`: starting from `d₀` (`IsElimClause rel m 0 ⟨m, hm⟩ j d₀`),
resolves away every remaining `(rel i e, true)` (`i < r, i ≠ j`) in at most
`2 * (r - if j.val < r then 1 else 0)` lines, keeping every added clause within width
`max 3 (n - 1)`. -/
private theorem elim_trans_loop {rel : Fin n → Fin n → V}
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {d₀ : Clause V} (hd₀_mem : d₀ ∈ ls) (hd₀ : IsElimClause rel m 0 ⟨m, hm⟩ j d₀) :
    ∀ r ≤ m, ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧
      ext.length ≤ 2 * (r - if j.val < r then 1 else 0) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∃ d ∈ ext ++ ls, IsElimClause rel m r ⟨m, hm⟩ j d := by
  let e : Fin n := ⟨m, hm⟩
  intro r hr
  induction r with
  | zero => exact ⟨[], hls, Nat.zero_le _, by simp, d₀, hd₀_mem, hd₀⟩
  | succ r ih =>
    obtain ⟨ext, hproof, hlen, hw, d, hd_mem, hd⟩ := ih (by omega)
    let i₀ : Fin n := ⟨r, by omega⟩
    have hadv {l : Literal V} (hl : l ∈ d)
        (hno : ∀ i : Fin n, i.val = r → i ≠ j → l ≠ (rel i e, true)) :
        l = (rel e j, false) ∨
        (∃ i : Fin n, i.val < r + 1 ∧ i ≠ j ∧ l = (rel i j, true)) ∨
        (∃ i : Fin n, r + 1 ≤ i.val ∧ i.val < m ∧ i ≠ j ∧ l = (rel i e, true)) := by
      rcases hd l hl with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, by omega, hij, rfl⟩)
      · have : i.val ≠ r := fun heq => hno i heq hij rfl
        exact Or.inr (Or.inr ⟨i, by omega, him, hij, rfl⟩)
    by_cases hstep : i₀ ≠ j ∧ (rel i₀ e, true) ∈ d
    · obtain ⟨hij₀, hmem⟩ := hstep
      let ax : Clause V := [(rel i₀ e, false), (rel e j, false), (rel i₀ j, true)]
      have hax : ax ∈ φ :=
        htrans i₀ e j (Fin.ne_of_val_ne (show r ≠ m by omega))
          (Fin.ne_of_val_ne (show m ≠ j.val by omega)) hij₀
      let d' := d.resolvent ax (rel i₀ e)
      have hd' : IsElimClause rel m (r + 1) e j d' := fun l hl =>
        (Clause.mem_resolvent.1 hl).elim
          (fun h => hadv h.1 fun i heq _ => (show i = i₀ from Fin.ext heq) ▸ h.2)
          fun _ => by grind
      have hax_w : ax.width ≤ 3 := (List.toFinset_card_le ax).trans (by simp [ax])
      refine ⟨d' :: ax :: ext,
        (hproof.mem hax).resolvent (rel i₀ e) (List.mem_cons_of_mem _ hd_mem) List.mem_cons_self
          hmem List.mem_cons_self,
        ?_, fun c hc => ?_, d', List.mem_cons_self, hd'⟩
      · have hj_ne_r : j.val ≠ r := fun heq => hij₀ (Fin.ext heq.symm)
        simp only [List.length_cons]
        split_ifs at hlen ⊢ <;> omega
      · exact (List.mem_cons.1 hc).elim (· ▸ width_le_of_isElimClause hm hjm hr hd') fun hc =>
          (List.mem_cons.1 hc).elim (· ▸ hax_w.trans (le_max_left 3 _)) (hw c)
    · refine ⟨ext, hproof, ?_, hw, d, hd_mem, fun l hl => hadv hl fun i heq hij h =>
        hstep ⟨(show i = i₀ from Fin.ext heq) ▸ hij, (show i = i₀ from Fin.ext heq) ▸ h ▸ hl⟩⟩
      split_ifs at hlen ⊢ <;> omega

/-- Eliminates element `e = ⟨m, hm⟩` from `C(m + 1, j)` for a single `j < m` in at most
`2 * m + 1` lines, with every added clause of width at most `max 3 (n - 1)`. -/
private theorem elim_one_elem {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ce cj : Clause V} (hce_mem : ce ∈ ls) (hce : IsPredClause rel (m + 1) ⟨m, hm⟩ ce)
    (hcj_mem : cj ∈ ls) (hcj : IsPredClause rel (m + 1) j cj) :
    ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ 2 * m + 1 ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∃ c ∈ ext ++ ls, IsPredClause rel m j c := by
  set e : Fin n := ⟨m, hm⟩
  have hcj_rest : ∀ l ∈ cj, l ≠ (rel e j, true) →
      ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = (rel i j, true) := fun l hl hne => by
    obtain ⟨i, him, hij, rfl⟩ := hcj l hl
    have : i.val ≠ m := fun heq => hne (by simp [show i = e from Fin.ext heq])
    exact ⟨i, by omega, hij, rfl⟩
  by_cases hej : (rel e j, true) ∈ cj
  · obtain ⟨ext₀, hp₀, hlen₀, hw₀, d₀, hd₀_mem, hd₀⟩ :=
      elim_asym hasym hls hm hjm hce_mem hce
    obtain ⟨ext₁, hp₁, hlen₁, hw₁, d, hd_mem, hd⟩ :=
      elim_trans_loop htrans hp₀ hm hjm hd₀_mem hd₀ m le_rfl
    simp only [hjm, ↓reduceIte] at hlen₁
    have hd_rest : ∀ l ∈ d, l ≠ (rel e j, false) →
        ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = (rel i j, true) := fun l hl hne => by
      rcases hd l hl with rfl | hpred | ⟨_, _, _, _⟩
      · exact absurd rfl hne
      · exact hpred
      · omega
    have hw_app : ∀ c ∈ ext₁ ++ ext₀, c.width ≤ max 3 (n - 1) := fun c hc =>
      (List.mem_append.1 hc).elim (hw₁ c) (hw₀ c)
    by_cases hdneg : (rel e j, false) ∈ d
    · let c' := cj.resolvent d (rel e j)
      have hc' : IsPredClause rel m j c' := fun l hl =>
        (Clause.mem_resolvent.1 hl).elim (fun h => hcj_rest l h.1 h.2) fun h => hd_rest l h.1 h.2
      refine ⟨c' :: (ext₁ ++ ext₀),
        by simpa only [List.append_assoc, List.cons_append] using
          hp₁.resolvent (rel e j) (List.mem_append_right _ (List.mem_append_right _ hcj_mem))
            hd_mem hej hdneg,
        by
          simp only [List.length_cons, List.length_append]
          omega,
        fun c hc => (List.mem_cons.1 hc).elim
          (· ▸ width_le_of_isElimClause hm hjm le_rfl fun l hl => Or.inr (Or.inl (hc' l hl)))
          (hw_app c),
        c', List.mem_cons_self, hc'⟩
    · refine ⟨ext₁ ++ ext₀, by simpa only [List.append_assoc] using hp₁,
        by
          rw [List.length_append]
          omega,
        hw_app, d, by simpa only [List.append_assoc] using hd_mem,
        fun l hl => hd_rest l hl fun h => hdneg (h ▸ hl)⟩
  · exact ⟨[], hls, by simp, by simp, cj, hcj_mem, fun l hl => hcj_rest l hl fun h => hej (h ▸ hl)⟩

/-- Eliminates element `e = ⟨m, hm⟩` across all `j < m` in at most `m * (2 * m + 1)` lines,
keeping every added clause within width `max 3 (n - 1)`. -/
private theorem elim_level {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n)
    (hprev : ∀ j : Fin n, j.val ≤ m → ∃ c ∈ ls, IsPredClause rel (m + 1) j c) :
    ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ m * (2 * m + 1) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∀ j : Fin n, j.val < m → ∃ c ∈ ext ++ ls, IsPredClause rel m j c := by
  obtain ⟨ce, hce_mem, hce⟩ := hprev ⟨m, hm⟩ le_rfl
  suffices ∀ r ≤ m, ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ r * (2 * m + 1) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∀ j : Fin n, j.val < r → ∃ c ∈ ext ++ ls, IsPredClause rel m j c from
    this m le_rfl
  intro r hr
  induction r with
  | zero => exact ⟨[], hls, by simp, by simp, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨ext₁, hproof₁, hlen₁, hw₁, hcov₁⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    obtain ⟨cj, hcj_mem, hcj⟩ := hprev j₀ (show r ≤ m by omega)
    obtain ⟨ext₂, hproof₂, hlen₂, hw₂, c', hc'_mem, hc'⟩ :=
      elim_one_elem hasym htrans hproof₁ hm (show r < m by omega)
        (List.mem_append_right _ hce_mem) hce (List.mem_append_right _ hcj_mem) hcj
    refine ⟨ext₂ ++ ext₁, by simpa [List.append_assoc] using hproof₂, ?_,
      fun c hc => (List.mem_append.1 hc).elim (hw₂ c) (hw₁ c), fun j hj => ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · by_cases hjr : j.val < r
      · obtain ⟨c, hc_mem, hc⟩ := hcov₁ j hjr
        exact ⟨c, by simpa [List.append_assoc] using List.mem_append_right ext₂ hc_mem, hc⟩
      · have hjeq : j = j₀ := Fin.ext (show j.val = r by omega)
        exact ⟨c', by simpa [List.append_assoc] using hc'_mem, hjeq ▸ hc'⟩

/-- Cumulative line-count budget `∑_{m=1}^{k} m * (2 * m + 1)` of Stålmarck's elimination. -/
private def elimCost : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (2 * (k + 1) + 1) + elimCost k

/-- Exact cubic bound `elimCost k + (k + 1) ≤ (k + 1) ^ 3`. -/
private theorem elimCost_add_le_cube (k : ℕ) : elimCost k + (k + 1) ≤ (k + 1) ^ 3 := by
  induction k with
  | zero => simp [elimCost]
  | succ k ih =>
    simp only [elimCost]
    nlinarith

/-- Eliminating from level `k + 1` down to level `1` derives the empty clause in at most
`elimCost k` lines, with every added clause of width at most `max 3 (n - 1)`. -/
private theorem elim_down {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ) :
    ∀ k : ℕ, k + 1 ≤ n → ∀ {ls : List (Clause V)}, φ.IsProof ls →
      (∀ j : Fin n, j.val < k + 1 → ∃ c ∈ ls, IsPredClause rel (k + 1) j c) →
      ∃ ext : List (Clause V),
        φ.IsProof (ext ++ ls) ∧ [] ∈ ext ++ ls ∧ ext.length ≤ elimCost k ∧
        ∀ c ∈ ext, c.width ≤ max 3 (n - 1) := by
  intro k
  induction k with
  | zero =>
    intro hkn ls hls hprev
    obtain ⟨c, hc_mem, hc⟩ := hprev ⟨0, hkn⟩ (by simp)
    have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      obtain ⟨i, hi1, hi0, -⟩ := hc l hl
      exact hi0 (Fin.ext (show i.val = 0 by omega))
    exact ⟨[], hls, hnil ▸ hc_mem, by simp [elimCost], by simp⟩
  | succ k ih =>
    intro hkn ls hls hprev
    obtain ⟨ext₁, hproof₁, hlen₁, hw₁, hcov₁⟩ :=
      elim_level hasym htrans hls (by omega) fun j hj => hprev j (by omega)
    obtain ⟨ext₂, hproof₂, hnil₂, hlen₂, hw₂⟩ := ih (by omega) hproof₁ hcov₁
    refine ⟨ext₂ ++ ext₁, by simpa [List.append_assoc] using hproof₂,
      by simpa [List.append_assoc] using hnil₂, ?_,
      fun c hc => (List.mem_append.1 hc).elim (hw₂ c) (hw₁ c)⟩
    rw [List.length_append, elimCost]
    omega

end Stalmarck

/-! ### Stålmarck's `O(n³)` DAG resolution refutation of `GT_n` -/

private theorem ordering_refute_two :
    ∃ ls : List (Clause (Fin 2 × Fin 2)),
      (ordering 2).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 2 ^ 3 ∧ ∀ c ∈ ls, c.width ≤ 2 := by
  let c0 := orderingNoMinClause 2 0
  let c1 := orderingNoMinClause 2 1
  let ax := orderingAsymClause (0 : Fin 2) 1
  let r1 := c1.resolvent ax (0, 1)
  let r2 := c0.resolvent r1 (1, 0)
  have hp : (ordering 2).IsProof [r2, r1, ax, c1, c0] :=
    ((((IsProof.nil.mem (by decide : c0 ∈ ordering 2)).mem
      (by decide : c1 ∈ ordering 2)).mem
      (by decide : ax ∈ ordering 2)).resolvent (0, 1)
      (by decide) (by decide) (by decide) (by decide)).resolvent (1, 0)
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨[r2, r1, ax, c1, c0], hp, by decide, by decide, by decide⟩

/-- **Simultaneous size-and-width refinement of the `GT_n` elimination** (an original width-tracked
refinement of the elimination in `refutableInSize_ordering`, resolving asymmetry first): for every
`n ≥ 1`, the wide ordering principle `ordering n` has a general (DAG-like) resolution refutation of
at most `n ^ 3` lines whose every clause has width at most
`if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)`. -/
theorem refutableInSizeAndWidth_ordering (hn : 1 ≤ n) :
    ∃ ls : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ n ^ 3 ∧
      ∀ c ∈ ls, c.width ≤ (if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨[[]], IsProof.nil.mem (mem_ordering.2 (Or.inl ⟨0, rfl⟩)), List.mem_cons_self,
      by decide, fun c hc => by simp [List.mem_singleton.1 hc]⟩
  · rcases eq_or_ne n 2 with rfl | hn2
    · simpa only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using ordering_refute_two
    · simp only [hn1, hn2, ↓reduceIte]
      let init : List (Clause (Fin n × Fin n)) := (List.finRange n).map (orderingNoMinClause n)
      have hinit_proof : (ordering n).IsProof init := IsProof.of_forall_mem fun c hc => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
        exact mem_ordering.2 (.inl ⟨j, rfl⟩)
      have hinit_w : ∀ c ∈ init, c.width ≤ max 3 (n - 1) := fun c hc => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
        have hsub : (orderingNoMinClause n j).toFinset ⊆
            (Finset.univ.erase j).image (fun i => ((i, j), true)) := fun l hl => by
          simp only [List.mem_toFinset, orderingNoMinClause, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq] at hl
          obtain ⟨i, hij, rfl⟩ := hl
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
        exact (by finset_card [Clause.width] : (orderingNoMinClause n j).width ≤ n - 1).trans
          (le_max_right 3 _)
      have hcov : ∀ j : Fin n, j.val < (n - 1) + 1 →
          ∃ c ∈ init, IsPredClause (fun i j => (i, j)) ((n - 1) + 1) j c := fun j _ =>
        ⟨orderingNoMinClause n j, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, fun l hl => by
          simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq] at hl
          obtain ⟨i, hij, rfl⟩ := hl
          exact ⟨i, by omega, hij, rfl⟩⟩
      obtain ⟨ext, hproof, hnil, hlen, hw_ext⟩ := elim_down (rel := fun i j => (i, j))
        (fun i j hij => mem_ordering.2 (.inr (.inl ⟨i, j, hij, rfl⟩)))
        (fun i j k hij hjk hik => mem_ordering.2 (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)))
        (n - 1) (by omega) hinit_proof hcov
      refine ⟨ext ++ init, hproof, hnil, ?_,
        fun c hc => (List.mem_append.1 hc).elim (hw_ext c) (hinit_w c)⟩
      have hcube := elimCost_add_le_cube (n - 1)
      have hkn : (n - 1) + 1 = n := by omega
      rw [hkn] at hcube
      simp only [List.length_append, init, List.length_map, List.length_finRange]
      omega

/-- **Stålmarck's theorem for `GT_n`** [Stålmarck][Stalmarck1996]: for every `n ≥ 1`, the wide
ordering principle `ordering n` has a general (DAG-like) resolution refutation of at most `n ^ 3`
lines. -/
theorem refutableInSize_ordering (hn : 1 ≤ n) : (ordering n).RefutableInSize (n ^ 3) :=
  let ⟨ls, hp, hnil, hlen, _⟩ := refutableInSizeAndWidth_ordering hn
  ⟨ls, hp, hnil, hlen⟩

/-! ### Stålmarck's `O(n³)` DAG resolution refutation of `EGT_n` -/

/-- Unfolding the start/step/stop chain for a single element `j : Fin n` derives a predecessor
clause `IsPredClause (fun i j => .inl (i, j)) n j c` from `EGT_n` in at most `2 * n + 3` lines. -/
private theorem unfold_chain_one (n : ℕ) (j : Fin n) :
    ∃ ls : List (Clause (OrdExtVar n)),
      (orderingExt n).IsProof ls ∧ ls.length ≤ 2 * n + 3 ∧
      ∃ c ∈ ls, IsPredClause (fun i j => .inl (i, j)) n j c := by
  let item : Fin n → Option (Literal (OrdExtVar n)) :=
    fun k => if k = j then none else some (.inl (k, j), true)
  obtain ⟨ls, hp, hlen, -, hmem⟩ := IsProof.exists_chain (φ := orderingExt n)
    (fun k => .inr (j, k)) item
    (fun k r l h => by grind)
    (mem_orderingExt.2 (.inl ⟨j, rfl⟩))
    (mem_orderingExt.2 (.inr (.inl ⟨j, rfl⟩)))
    (fun k => by
      have h := mem_orderingExt.2 (.inr (.inr (.inl ⟨j, k, rfl⟩)))
      dsimp only [item]
      split_ifs with hkj <;> simpa [ordExtStepClause, hkj] using h)
  refine ⟨ls, hp, hlen, (List.finRange n).filterMap item, hmem, fun l hl => ?_⟩
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hl
  grind [Fin.isLt]

/-- Unfolding all `n` chains derives predecessor clauses for every `j : Fin n` from `EGT_n` in at
most `n * (2 * n + 3)` lines. -/
private theorem unfold_all_chains (n : ℕ) :
    ∃ ls : List (Clause (OrdExtVar n)),
      (orderingExt n).IsProof ls ∧ ls.length ≤ n * (2 * n + 3) ∧
      ∀ j : Fin n, ∃ c ∈ ls, IsPredClause (fun i j => .inl (i, j)) n j c := by
  suffices ∀ r ≤ n, ∃ ls : List (Clause (OrdExtVar n)),
      (orderingExt n).IsProof ls ∧ ls.length ≤ r * (2 * n + 3) ∧
      ∀ j : Fin n, j.val < r → ∃ c ∈ ls, IsPredClause (fun i j => .inl (i, j)) n j c from
    let ⟨ls, hp, hl, hc⟩ := this n le_rfl
    ⟨ls, hp, hl, fun j => hc j j.isLt⟩
  intro r hr
  induction r with
  | zero => exact ⟨[], .nil, by simp, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨ls₁, hproof₁, hlen₁, hcov₁⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    obtain ⟨ls₂, hproof₂, hlen₂, c₀, hc₀_mem, hc₀⟩ := unfold_chain_one n j₀
    refine ⟨ls₂ ++ ls₁, hproof₂.append hproof₁, ?_, fun j hj => ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · by_cases hjr : j.val < r
      · obtain ⟨c, hc_mem, hc⟩ := hcov₁ j hjr
        exact ⟨c, List.mem_append_right _ hc_mem, hc⟩
      · have hjeq : j = j₀ := Fin.ext (show j.val = r by omega)
        exact ⟨c₀, List.mem_append_left _ hc₀_mem, hjeq ▸ hc₀⟩

/-- **Stålmarck's theorem for the `3`-CNF `EGT_n` (exact cubic bound)**
[Stålmarck][Stalmarck1996] [Bonet and Galesi][BonetGalesi2001]: for every `n ≥ 1`, `orderingExt n`
has a general (DAG-like) resolution refutation of at most `n ^ 3 + 2 * n ^ 2 + 2 * n` lines. -/
theorem refutableInSize_orderingExt_exact (hn : 1 ≤ n) :
    (orderingExt n).RefutableInSize (n ^ 3 + 2 * n ^ 2 + 2 * n) := by
  obtain ⟨init, hinit_proof, hinit_len, hcov⟩ := unfold_all_chains n
  have hkn : (n - 1) + 1 = n := by omega
  obtain ⟨ext, hproof, hnil, hlen, -⟩ := elim_down (rel := fun i j => .inl (i, j))
    (fun i j hij => mem_orderingExt.2 (.inr (.inr (.inr (.inl ⟨i, j, hij, rfl⟩)))))
    (fun i j k hij hjk hik =>
      mem_orderingExt.2 (.inr (.inr (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)))))
    (n - 1) (by omega) hinit_proof (fun j _ => hkn.symm ▸ hcov j)
  refine ⟨ext ++ init, hproof, hnil, ?_⟩
  have hcube := elimCost_add_le_cube (n - 1)
  rw [hkn] at hcube
  rw [List.length_append]
  nlinarith

/-- **Stålmarck's theorem for `EGT_n` (`O(n³)` form)** [Stålmarck][Stalmarck1996]
[Bonet and Galesi][BonetGalesi2001]: for every `n ≥ 1`, `orderingExt n` has a general (DAG-like)
resolution refutation of at most `5 * n ^ 3` lines. -/
theorem refutableInSize_orderingExt (hn : 1 ≤ n) :
    (orderingExt n).RefutableInSize (5 * n ^ 3) :=
  let ⟨ls, hp, hnil, hlen⟩ := refutableInSize_orderingExt_exact hn
  ⟨ls, hp, hnil, hlen.trans (by nlinarith)⟩

end CNF

end Cslib.Logic.PL
