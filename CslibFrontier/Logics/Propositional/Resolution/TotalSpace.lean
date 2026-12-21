/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.PigeonholeSpace
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Tactic.FinsetCard

/-!
# Total space and variable space in resolution

This file formalizes **variable space**, **total space**, and **bounded wide-clause configuration
space** for configuration-style resolution (`Cslib.Logic.PL.CNF.ConfigStep`), together with their
width-based lower bounds:

* **Variable space** (`Cslib.Logic.PL.CNF.varSpace`, `Cslib.Logic.PL.CNF.RefutableInVarSpace`)
  counts the number of distinct propositional variables occurring across all clauses simultaneously
  held in memory [Buss and Nordström][BussNordstrom2021].
* **Total space** (`Cslib.Logic.PL.CNF.totalSpace`, `Cslib.Logic.PL.CNF.RefutableInTotalSpace`)
  sums the widths `c.width` of the distinct clauses held in memory — the literal-occurrence
  measure originally called variable space in [Alekhnovich, Ben-Sasson, Razborov and
  Wigderson][AlekhnovichBenSassonRazborovWigderson2002] and standardized as total space in
  [Bonacina][Bonacina2016], [Buss and Nordström][BussNordstrom2021], and [Galesi, Kołodziejczyk
  and Thapen, Section 2][GalesiKolodziejczykThapen2025].
* **Wide-clause space** (`Cslib.Logic.PL.CNF.RefutableInWideSpace`) bounds the number of clauses of
  width strictly greater than `m` held simultaneously in memory [Galesi, Kołodziejczyk and Thapen,
  Theorem 3.4][GalesiKolodziejczykThapen2025].

Variable space is always bounded above by total space (`CNF.varSpace_le_totalSpace`,
`CNF.RefutableInTotalSpace.refutableInVarSpace`), and clause space is at most `totalSpace + 1`
(`CNF.card_le_totalSpace_add_one`, `CNF.RefutableInTotalSpace.refutableInSpace`). All bounded-space
variants are sound (`CNF.RefutableInVarSpace.not_satisfiable`,
`CNF.RefutableInTotalSpace.not_satisfiable`).

## Variable space vs. width

Every `p`-pebble Duplicator strategy `S : CNF.DuplicatorStrategy φ p` yields `p + 1 ≤ s` for any
variable-space-`s` refutation (`CNF.DuplicatorStrategy.add_one_le_of_refutableInVarSpace`), without
any clause-width bound on `φ`: along the refutation, `S` maintains a partial assignment on exactly
the variables currently in memory satisfying every clause in memory. For `k`-CNFs this gives
`φ.RefutableInWidth (max (s - 1) k)` (`CNF.RefutableInVarSpace.refutableInWidth`), yielding
linear `Ω(n)` variable-space lower bounds for extended pigeonhole `EPHP^m_n` (`n ≤ s`, and
`n + 1 ≤ s` for `n ≥ 1`) and `120`-regular expander Tseitin formulas (`n ≤ 18000 * s`).

## Total space vs. width squared

Following [Galesi, Kołodziejczyk and Thapen, Section 3][GalesiKolodziejczykThapen2025], Theorem 3.4
shows that if `φ` is a `k`-CNF (`k ≤ m`) refutable while keeping at most `s` clauses of width
greater than `m` in memory, then `φ.RefutableInWidth (2 * m + s)`
(`CNF.RefutableInWideSpace.refutableInWidth`, proved via
`CNF.DuplicatorStrategy.le_two_mul_add_of_refutableInWideSpace`). Applying this with total-space
Markov counting (`#(Big M) ≤ t / (m + 1)`) establishes Bonacina's quadratic lower bound
[Bonacina][Bonacina2016] [Galesi, Kołodziejczyk and Thapen,
Corollary 3.5][GalesiKolodziejczykThapen2025]:

* `CNF.DuplicatorStrategy.sub_two_mul_sq_le_eight_mul_totalSpace`: `(p - 2 * k) ^ 2 ≤ 8 * t` for
  every `k`-CNF `φ` with a `p`-pebble Duplicator strategy and total-space-`t` refutation.
* `CNF.DuplicatorStrategy.sq_le_eight_mul_totalSpace`: `p ^ 2 ≤ 8 * t` when `4 * k ≤ p`.
* `CNF.RefutableInTotalSpace.refutableInWidth`: unconditional width bound `2 * k + Nat.sqrt (8 * t)`
  (and `4 * k ≤ w + 1 → ¬ φ.RefutableInWidth w → (w + 1) ^ 2 ≤ 8 * t`).
* `CNF.sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt`,
  `CNF.exists_forall_refutableInTotalSpace_le`: `Ω(n²)` total-space lower bounds for `EPHP^m_n`
  (`n ^ 2 ≤ 8 * t` for `n ≥ 12`, and `(n - 6) ^ 2 ≤ 8 * t` unconditionally) and `120`-regular
  expander Tseitin formulas (`n ^ 2 ≤ 2592000000 * t` for `n ≥ 8640000`).

## Main definitions

* `Cslib.Logic.PL.CNF.clauseVars`, `Cslib.Logic.PL.CNF.varSpace`,
  `Cslib.Logic.PL.CNF.totalSpace`: distinct variables of a clause, variable space, and total
  space of a configuration.
* `Cslib.Logic.PL.CNF.varConfigLTS`, `Cslib.Logic.PL.CNF.totalConfigLTS`,
  `Cslib.Logic.PL.CNF.wideClauseConfigLTS`: bounded-space resolution LTSs.
* `Cslib.Logic.PL.CNF.RefutableInVarSpace`, `Cslib.Logic.PL.CNF.RefutableInTotalSpace`,
  `Cslib.Logic.PL.CNF.RefutableInWideSpace`: configurational refutability measures.

## Main results

* `Cslib.Logic.PL.CNF.varSpace_le_totalSpace`,
  `Cslib.Logic.PL.CNF.RefutableInTotalSpace.refutableInVarSpace`: variable space is at most total
  space.
* `Cslib.Logic.PL.CNF.DuplicatorStrategy.add_one_le_of_refutableInVarSpace`,
  `Cslib.Logic.PL.CNF.RefutableInVarSpace.refutableInWidth`: variable-space lower bounds from
  Duplicator strategies and resolution width.
* `Cslib.Logic.PL.CNF.RefutableInWideSpace.refutableInWidth`: GKT Theorem 3.4 (`2 * m + s`).
* `Cslib.Logic.PL.CNF.DuplicatorStrategy.sq_le_eight_mul_totalSpace`,
  `Cslib.Logic.PL.CNF.RefutableInTotalSpace.refutableInWidth`: Bonacina's `Ω(w²)` total-space
  lower bound.
* `Cslib.Logic.PL.CNF.le_refutableInVarSpace_pigeonholeExt`,
  `Cslib.Logic.PL.CNF.sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt`,
  `Cslib.Logic.PL.CNF.exists_forall_refutableInVarSpace_le`,
  `Cslib.Logic.PL.CNF.exists_forall_refutableInTotalSpace_le`: `Ω(n)` variable-space and
  `Ω(n²)` total-space lower bounds for `EPHP^m_n` and Tseitin expanders.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [A. Atserias, V. Dalmau, *A Combinatorial Characterization of Resolution
  Width*][AtseriasDalmau2008]
* [I. Bonacina, *Total Space in Resolution Is at Least Width Squared*][Bonacina2016]
* [S. Buss, J. Nordström, *Proof Complexity and SAT Solving*][BussNordstrom2021]
* [N. Galesi, L. A. Kołodziejczyk, N. Thapen, *Polynomial Calculus Space and Resolution
  Width*][GalesiKolodziejczykThapen2025]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Finset

namespace CNF

section SpaceMeasures

variable {V : Type*} [DecidableEq V]

/-- The finite set of propositional variables occurring in a clause `c`. -/
def clauseVars (c : Clause V) : Finset V :=
  c.toFinset.image Prod.fst

/-- The variables occurring in a clause are bounded in number by the clause's width. -/
theorem card_clauseVars_le_width (c : Clause V) : (clauseVars c).card ≤ c.width :=
  Finset.card_image_le

/-- Every literal of a clause has its variable in `clauseVars c`. -/
theorem fst_mem_clauseVars {c : Clause V} {l : Literal V} (hl : l ∈ c) : l.1 ∈ clauseVars c :=
  Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.2 hl)

/-- The variables of a resolvent occur in one of the two premises. -/
theorem clauseVars_resolvent_subset (c₁ c₂ : Clause V) (v : V) :
    clauseVars (c₁.resolvent c₂ v) ⊆ clauseVars c₁ ∪ clauseVars c₂ := fun _ hx => by
  simp only [clauseVars, Finset.mem_image, List.mem_toFinset, Finset.mem_union] at hx ⊢
  grind [Clause.mem_resolvent]

/-- The finite set of distinct propositional variables occurring across a configuration `M`. -/
def configVars (M : Finset (Clause V)) : Finset V :=
  M.biUnion clauseVars

/-- The **variable space** of a configuration `M`: the number of distinct propositional variables
occurring across all clauses in `M`. -/
def varSpace (M : Finset (Clause V)) : ℕ :=
  (configVars M).card

/-- The **total space** of a configuration `M`: the sum of distinct-literal widths of all
distinct clauses held simultaneously in `M`. -/
def totalSpace (M : Finset (Clause V)) : ℕ :=
  ∑ c ∈ M, c.width

/-- Every clause in `M` has its variables inside `configVars M`. -/
theorem clauseVars_subset_configVars {M : Finset (Clause V)} {c : Clause V} (hc : c ∈ M) :
    clauseVars c ⊆ configVars M :=
  Finset.subset_biUnion_of_mem clauseVars hc

/-- The empty configuration has variable space `0`. -/
@[simp] theorem varSpace_empty : varSpace (∅ : Finset (Clause V)) = 0 := rfl

/-- The empty configuration has total space `0`. -/
@[simp] theorem totalSpace_empty : totalSpace (∅ : Finset (Clause V)) = 0 := rfl

/-- Variable space is monotone under configuration inclusion. -/
theorem varSpace_mono {M N : Finset (Clause V)} (h : M ⊆ N) : varSpace M ≤ varSpace N :=
  Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- Total space is monotone under configuration inclusion. -/
theorem totalSpace_mono {M N : Finset (Clause V)} (h : M ⊆ N) : totalSpace M ≤ totalSpace N :=
  Finset.sum_le_sum_of_subset h

/-- Variable space is bounded above by total space. -/
theorem varSpace_le_totalSpace (M : Finset (Clause V)) : varSpace M ≤ totalSpace M :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => card_clauseVars_le_width c)

/-- Clause count is at most `totalSpace M + 1` (since only the empty clause has width `0`). -/
theorem card_le_totalSpace_add_one (M : Finset (Clause V)) : M.card ≤ totalSpace M + 1 := by
  have h : (M.erase []).card ≤ totalSpace M :=
    (Finset.card_eq_sum_ones _).trans_le <| (Finset.sum_le_sum fun c hc =>
      let ⟨l, hl⟩ := List.exists_mem_of_ne_nil c (Finset.mem_erase.1 hc).1
      Finset.one_le_card.2 ⟨l, List.mem_toFinset.2 hl⟩).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ M))
  finset_card [h]

/-- Configuration-style resolution from `φ` in variable space at most `s`. -/
def varConfigLTS (φ : CNF V) (s : ℕ) : LTS (Finset (Clause V)) (ConfigMove V) where
  Tr M m M' := φ.ConfigStep M m M' ∧ varSpace M' ≤ s

/-- Configuration-style resolution from `φ` in total space at most `s`. -/
def totalConfigLTS (φ : CNF V) (s : ℕ) : LTS (Finset (Clause V)) (ConfigMove V) where
  Tr M m M' := φ.ConfigStep M m M' ∧ totalSpace M' ≤ s

/-- Configuration-style resolution from `φ` holding at most `s` clauses of width greater than
`m` in any configuration. -/
def wideClauseConfigLTS (φ : CNF V) (m s : ℕ) : LTS (Finset (Clause V)) (ConfigMove V) where
  Tr M mv M' := φ.ConfigStep M mv M' ∧ #{c ∈ M' | m < c.width} ≤ s

/-- `φ` is **refutable in variable space `s`** [Buss and Nordström][BussNordstrom2021]. -/
def RefutableInVarSpace (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V)) (M : Finset (Clause V)), (φ.varConfigLTS s).MTr ∅ ms M ∧ [] ∈ M

/-- `φ` is **refutable in total space `s`** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Section 2][GalesiKolodziejczykThapen2025]. -/
def RefutableInTotalSpace (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V)) (M : Finset (Clause V)), (φ.totalConfigLTS s).MTr ∅ ms M ∧ [] ∈ M

/-- `φ` is **refutable with at most `s` wide clauses above width `m`** [Galesi, Kołodziejczyk and
Thapen, Theorem 3.4][GalesiKolodziejczykThapen2025]. -/
def RefutableInWideSpace (φ : CNF V) (m s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V)) (M : Finset (Clause V)),
    (φ.wideClauseConfigLTS m s).MTr ∅ ms M ∧ [] ∈ M

end SpaceMeasures

section LTSProperties

variable {V : Type*} [DecidableEq V] {φ : CNF V} {s t m : ℕ}

/-- **Soundness** of bounded-variable-space refutations. -/
theorem RefutableInVarSpace.not_satisfiable (h : φ.RefutableInVarSpace s) : ¬ φ.Satisfiable :=
  let ⟨_, _, hM, hnil⟩ := h
  (derives_of_configStep_mTr hM (by simp) [] hnil).not_satisfiable

/-- **Soundness** of bounded-total-space refutations. -/
theorem RefutableInTotalSpace.not_satisfiable (h : φ.RefutableInTotalSpace s) :
    ¬ φ.Satisfiable :=
  let ⟨_, _, hM, hnil⟩ := h
  (derives_of_configStep_mTr hM (by simp) [] hnil).not_satisfiable

/-- **Soundness** of bounded-wide-clause refutations. -/
theorem RefutableInWideSpace.not_satisfiable (h : φ.RefutableInWideSpace m s) :
    ¬ φ.Satisfiable :=
  let ⟨_, _, hM, hnil⟩ := h
  (derives_of_configStep_mTr hM (by simp) [] hnil).not_satisfiable

/-- Monotonicity of variable-space refutability. -/
theorem RefutableInVarSpace.mono (h : φ.RefutableInVarSpace s) (hst : s ≤ t) :
    φ.RefutableInVarSpace t :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, configStep_mTr_mono (fun _ hle => hle.trans hst) hM, hnil⟩

/-- Monotonicity of total-space refutability. -/
theorem RefutableInTotalSpace.mono (h : φ.RefutableInTotalSpace s) (hst : s ≤ t) :
    φ.RefutableInTotalSpace t :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, configStep_mTr_mono (fun _ hle => hle.trans hst) hM, hnil⟩

/-- Monotonicity of wide-clause refutability in the wide-clause count. -/
theorem RefutableInWideSpace.mono (h : φ.RefutableInWideSpace m s) (hst : s ≤ t) :
    φ.RefutableInWideSpace m t :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, configStep_mTr_mono (fun _ hle => hle.trans hst) hM, hnil⟩

/-- Every total-space-`s` refutation is a variable-space-`s` refutation. -/
theorem RefutableInTotalSpace.refutableInVarSpace (h : φ.RefutableInTotalSpace s) :
    φ.RefutableInVarSpace s :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, configStep_mTr_mono (fun A hle => (varSpace_le_totalSpace A).trans hle) hM, hnil⟩

/-- Every total-space-`s` refutation is a clause-space-`(s + 1)` refutation. -/
theorem RefutableInTotalSpace.refutableInSpace (h : φ.RefutableInTotalSpace s) :
    φ.RefutableInSpace (s + 1) :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, configStep_mTr_mono
    (fun A hle => (card_le_totalSpace_add_one A).trans (Nat.succ_le_succ hle)) hM, hnil⟩

/-- Every clause-space-`s` refutation is a wide-clause-`s` refutation for every width cutoff `m`. -/
theorem RefutableInSpace.refutableInWideSpace (h : φ.RefutableInSpace s) (m : ℕ) :
    φ.RefutableInWideSpace m s :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, configStep_mTr_mono (fun _A hle => (Finset.card_filter_le _ _).trans hle) hM, hnil⟩

/-- **Markov counting for total space**: a total-space-`t` refutation holds at most `t / (m + 1)`
clauses of width strictly greater than `m`. -/
theorem RefutableInTotalSpace.refutableInWideSpace (h : φ.RefutableInTotalSpace t) (m : ℕ) :
    φ.RefutableInWideSpace m (t / (m + 1)) :=
  let ⟨ms, M, hM, hnil⟩ := h
  ⟨ms, M, configStep_mTr_mono (fun A hA => (Nat.le_div_iff_mul_le (Nat.succ_pos m)).2 <|
    (Finset.card_nsmul_le_sum _ _ (m + 1) fun _ hc => (Finset.mem_filter.1 hc).2).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ A)).trans hA)) hM, hnil⟩

/-- **Completeness of total space**: every unsatisfiable formula is refutable in some total space
(bounded by `w * s` for any width-`w`, size-`s` refutation). -/
theorem IsProof.refutableInTotalSpace {ls : List (Clause V)} (h : φ.IsProof ls)
    (hnil : [] ∈ ls) {w : ℕ} (hw : ∀ c ∈ ls, c.width ≤ w) :
    φ.RefutableInTotalSpace (w * ls.length) := by
  suffices ∃ ms, (φ.totalConfigLTS (totalSpace ls.toFinset)).MTr ∅ ms ls.toFinset from
    ⟨this.choose, ls.toFinset, configStep_mTr_mono (fun _ hA => hA.trans <|
      (Finset.sum_le_sum fun c hc => hw c (List.mem_toFinset.1 hc)).trans <| by
        simpa [mul_comm] using Nat.mul_le_mul_right w (List.toFinset_card_le ls)) this.choose_spec,
      List.mem_toFinset.2 hnil⟩
  clear hnil hw
  induction ls with
  | nil => exact ⟨[], .refl⟩
  | cons c ls' ih =>
    obtain ⟨ms, hms⟩ := ih (by cases h <;> assumption)
    obtain ⟨mv, hstep⟩ : ∃ mv, φ.ConfigStep ls'.toFinset mv (insert c ls'.toFinset) := by
      cases h with
      | mem _ hc => exact ⟨_, .download hc⟩
      | resolvent v _ h₁ h₂ hv₁ hv₂ =>
        exact ⟨_, .infer v (List.mem_toFinset.2 h₁) (List.mem_toFinset.2 h₂) hv₁ hv₂⟩
    exact ⟨ms ++ [mv], (configStep_mTr_mono (fun _ hA => hA.trans <| totalSpace_mono <|
      List.toFinset_cons (a := c) ▸ Finset.subset_insert c _) hms).stepR _
      ⟨List.toFinset_cons (a := c) ▸ hstep, le_rfl⟩⟩

/-- **Resolution refutes exactly the unsatisfiable formulas**, in some total space. -/
theorem exists_refutableInTotalSpace_iff_not_satisfiable :
    (∃ t, φ.RefutableInTotalSpace t) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    let ⟨_, _, hls, hnil, _⟩ := exists_refutableInSize_iff_not_satisfiable.2 h
    ⟨_, hls.refutableInTotalSpace hnil fun _ hc => hls.width_le hc⟩⟩

/-- **Resolution refutes exactly the unsatisfiable formulas**, in some variable space. -/
theorem exists_refutableInVarSpace_iff_not_satisfiable :
    (∃ s, φ.RefutableInVarSpace s) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    let ⟨t, ht⟩ := exists_refutableInTotalSpace_iff_not_satisfiable.2 h
    ⟨t, ht.refutableInVarSpace⟩⟩

end LTSProperties

section VarSpaceLowerBounds

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- **Duplicator strategies give variable-space lower bounds**: if Duplicator wins the
`p`-pebble game on `φ` and `φ` is refutable in variable space `s`, then `p + 1 ≤ s`. This holds
for arbitrary CNFs without any clause-width restriction. -/
theorem DuplicatorStrategy.add_one_le_of_refutableInVarSpace {p s : ℕ}
    (S : DuplicatorStrategy φ p) (h : φ.RefutableInVarSpace s) : p + 1 ≤ s := by
  by_contra! hle
  obtain ⟨_, _, hM, hnil⟩ := h
  have hinv : ∀ {A B ns}, (φ.varConfigLTS s).MTr A ns B →
      (∃ σ, S.Mem σ (configVars A) ∧ ∀ c ∈ A, c.eval σ = true) →
      ∃ σ', S.Mem σ' (configVars B) ∧ ∀ c ∈ B, c.eval σ' = true := fun htr hA => by
    induction htr with
    | refl => exact hA
    | @stepL A _ _ _ _ hstep _ ih =>
      obtain ⟨σ, hσ, hsat⟩ := hA
      refine ih <| by
        cases hstep.1 with
        | @download c hc =>
          have hexp : configVars A ∪ (clauseVars c \ configVars A) = configVars (insert c A) := by
            simp only [configVars, Finset.biUnion_insert, Finset.union_sdiff_self_eq_union,
              Finset.union_comm]
          obtain ⟨τ, hτ, hag⟩ := S.exists_extend_union hσ (clauseVars c \ configVars A)
            (by have := hstep.2; dsimp only [varSpace] at this; finset_card)
          exact ⟨τ, hexp ▸ hτ, fun d hd => (Finset.mem_insert.1 hd).elim
            (fun e => Classical.byContradiction fun h' =>
              S.not_falsifies (hexp ▸ hτ) d (e ▸ hc) fun l hl =>
                ⟨clauseVars_subset_configVars (e ▸ Finset.mem_insert_self c A)
                  (fst_mem_clauseVars hl),
                  fun heq => h' ((Clause.eval_eq_true_iff τ d).2 ⟨l, hl, heq⟩)⟩)
            fun hd => let ⟨l, hl, htl⟩ := (Clause.eval_eq_true_iff σ d).1 (hsat d hd)
              (Clause.eval_eq_true_iff τ d).2 ⟨l, hl,
                (hag l.1 (clauseVars_subset_configVars hd (fst_mem_clauseVars hl))).trans htl⟩⟩
        | @infer c₁ c₂ v h₁ h₂ _ _ =>
          exact ⟨σ, (show configVars (insert (c₁.resolvent c₂ v) A) = configVars A from
            (Finset.biUnion_insert ..).trans <| Finset.union_eq_right.2 <|
              (clauseVars_resolvent_subset c₁ c₂ v).trans <| Finset.union_subset
                (clauseVars_subset_configVars h₁) (clauseVars_subset_configVars h₂)) ▸ hσ,
            fun d hd => (Finset.mem_insert.1 hd).elim
              (· ▸ Clause.eval_resolvent v (hsat _ h₁) (hsat _ h₂)) (hsat d)⟩
        | erase _ =>
          exact ⟨σ, S.restrict hσ (Finset.biUnion_subset_biUnion_of_subset_left _ <|
            Finset.erase_subset _ _), fun d hd => hsat d (Finset.mem_of_mem_erase hd)⟩
  obtain ⟨σ₀, _, hσ₀⟩ := S.nonempty
  obtain ⟨_, -, hsat⟩ := hinv hM
    ⟨σ₀, by simpa [configVars] using S.restrict hσ₀ (Finset.empty_subset _), by simp⟩
  simpa using hsat [] hnil

/-- **Variable space bounds resolution width** (proved via the existential pebble game
characterization of width [Atserias and Dalmau][AtseriasDalmau2008]): if `φ` is a `k`-CNF
refutable in variable space `s`, then `φ` has a resolution refutation of width at most
`max (s - 1) k` (in fact `s - 1` whenever `s ≥ k + 1`). -/
theorem RefutableInVarSpace.refutableInWidth {k s : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : φ.RefutableInVarSpace s) : φ.RefutableInWidth (max (s - 1) k) := by
  by_contra hw
  have := (DuplicatorStrategy.ofNotRefutableInWidth
    (fun c hc => by have := hk c hc; omega) hw).add_one_le_of_refutableInVarSpace h
  omega

end VarSpaceLowerBounds

section TotalSpaceLowerBounds

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- Partial assignment extension `(σ, d) ⊆ (τ, e)`. -/
private def Extends (σ : V → Bool) (d : Finset V) (τ : V → Bool) (e : Finset V) : Prop :=
  d ⊆ e ∧ ∀ x ∈ d, τ x = σ x

omit [DecidableEq V] in
private theorem Extends.refl (σ : V → Bool) (d : Finset V) : Extends σ d σ d :=
  ⟨Finset.Subset.refl d, fun _ _ => rfl⟩

/-- Satisfaction of a clause on `d`. -/
private def Satisfies (σ : V → Bool) (d : Finset V) (c : Clause V) : Prop :=
  ∃ l ∈ c, l.1 ∈ d ∧ σ l.1 = l.2

omit [DecidableEq V] in
private theorem Satisfies.mono {σ τ : V → Bool} {d e : Finset V} {c : Clause V}
    (hext : Extends σ d τ e) (h : Satisfies σ d c) : Satisfies τ e c :=
  let ⟨l, hl, hld, hσl⟩ := h
  ⟨l, hl, hext.1 hld, (hext.2 l.1 hld).trans hσl⟩

/-- The clauses of `M` whose width exceeds `m`. -/
private def bigClauses (M : Finset (Clause V)) (m : ℕ) : Finset (Clause V) :=
  M.filter fun c => m < c.width

/-- The clauses of `M` whose width is at most `m`. -/
private def smallClauses (M : Finset (Clause V)) (m : ℕ) : Finset (Clause V) :=
  M.filter fun c => c.width ≤ m

@[local simp, local grind =]
private theorem mem_bigClauses {M : Finset (Clause V)} {m : ℕ} {c : Clause V} :
    c ∈ bigClauses M m ↔ c ∈ M ∧ m < c.width :=
  Finset.mem_filter

@[local simp]
private theorem mem_smallClauses {M : Finset (Clause V)} {m : ℕ} {c : Clause V} :
    c ∈ smallClauses M m ↔ c ∈ M ∧ c.width ≤ m :=
  Finset.mem_filter

/-- Convert an LTS run into an indexed sequence of configurations. -/
private theorem mTr_to_path {State Label : Type*} {L : LTS State Label}
    {a b : State} {ms : List Label} (h : L.MTr a ms b) :
    ∃ (T : ℕ) (cs : ℕ → State),
      cs 0 = a ∧ cs T = b ∧ ∀ i < T, ∃ m, L.Tr (cs i) m (cs (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => _, rfl, rfl, by simp⟩
  | @stepL a m _ _ _ hstep _ ih =>
    obtain ⟨T, cs, h0, hlast, htr⟩ := ih
    exact ⟨T + 1, fun | 0 => a | n + 1 => cs n, rfl, hlast,
      fun | 0, _ => ⟨m, by simpa [h0] using hstep⟩ | n + 1, hn => htr n (by omega)⟩

/-- Predicate at step `j`: some narrow clause in `cs j` is falsified on its own variables by a
position in Duplicator's strategy `S`. -/
private def WideBad {φ : CNF V} {p : ℕ} (S : DuplicatorStrategy φ p)
    (cs : ℕ → Finset (Clause V)) (m j : ℕ) : Prop :=
  ∃ c₀ ∈ smallClauses (cs j) m, ∃ σ₀ : V → Bool,
    S.Mem σ₀ (clauseVars c₀) ∧ Falsifies σ₀ (clauseVars c₀) c₀

/-- Forward invariant at step `i` relative to a falsified narrow target `(c₀, σ₀)`: Duplicator
maintains a position `(σ, clauseVars c₀ ∪ W)` agreeing with `σ₀` on `clauseVars c₀` with at most
one pebble per wide clause in `cs i` that satisfies every wide clause in `cs i`. -/
private def WideFwdInv {φ : CNF V} {p : ℕ} (S : DuplicatorStrategy φ p)
    (cs : ℕ → Finset (Clause V)) (m : ℕ) (c₀ : Clause V) (σ₀ : V → Bool) (i : ℕ) : Prop :=
  ∃ (σ : V → Bool) (W : Finset V),
    S.Mem σ (clauseVars c₀ ∪ W) ∧ (∀ x ∈ clauseVars c₀, σ x = σ₀ x) ∧
    W.card ≤ (bigClauses (cs i) m).card ∧
    ∀ B ∈ bigClauses (cs i) m, Satisfies σ (clauseVars c₀ ∪ W) B

/-- Witness a satisfied literal of `a ∈ cs k` from `(σ', d')` extending `(σ, d)`:
if `a` is narrow (`a.width ≤ m`), extend `(σ', d')` by `e` (failing only if `WideBad` holds at `k`);
if `a` is wide (`m < a.width`), reuse the forward invariant `hsatBig` directly. -/
private theorem wideSpace_witness_clause {φ : CNF V} {p m : ℕ}
    {S : DuplicatorStrategy φ p} {cs : ℕ → Finset (Clause V)}
    {k : ℕ} {a : Clause V} (haM : a ∈ cs k)
    {σ σ' : V → Bool} {d d' e : Finset V} (hσ' : S.Mem σ' d') (hext_σd' : Extends σ d σ' d')
    (hsatBig : ∀ B ∈ bigClauses (cs k) m, Satisfies σ d B)
    (hsub : clauseVars a ⊆ d' ∪ e) (hbud : a.width ≤ m → d'.card + e.card ≤ p) :
    WideBad S cs m k ∨
    ∃ (τ : V → Bool) (e' : Finset V), S.Mem τ e' ∧ Extends σ' d' τ e' ∧
      Satisfies τ e' a := by
  by_cases haw : a.width ≤ m
  · obtain ⟨τ, hτ, hag⟩ := S.exists_extend_union hσ' e (hbud haw)
    by_cases hfal : Falsifies τ (clauseVars a) a
    · exact .inl ⟨a, mem_smallClauses.2 ⟨haM, haw⟩, τ, S.restrict hτ hsub, hfal⟩
    · obtain ⟨l, hl, hτl⟩ : ∃ l ∈ a, l.1 ∈ clauseVars a → τ l.1 = l.2 := by
        simpa only [Falsifies, not_forall, not_and, not_not, exists_prop] using hfal
      exact .inr ⟨τ, d' ∪ e, hτ, ⟨Finset.subset_union_left, hag⟩,
        l, hl, hsub (fst_mem_clauseVars hl), hτl (fst_mem_clauseVars hl)⟩
  · exact .inr ⟨σ', d', hσ', Extends.refl _ _,
      (hsatBig a (mem_bigClauses.2 ⟨haM, not_le.1 haw⟩)).mono hext_σd'⟩

/-- Forward step across an inference introducing a new wide resolvent `R = a₁.resolvent a₂ v`. -/
private theorem wideSpace_step_big_infer {φ : CNF V} {p m s : ℕ}
    {S : DuplicatorStrategy φ p} {cs : ℕ → Finset (Clause V)}
    {c₀ : Clause V} {σ₀ : V → Bool} {k : ℕ} {a₁ a₂ : Clause V} {v : V}
    (hp : 2 * m + s < p) (hc₀w : c₀.width ≤ m) (hwide_succ : (bigClauses (cs (k + 1)) m).card ≤ s)
    (ha₁ : a₁ ∈ cs k) (ha₂ : a₂ ∈ cs k) (hav₂ : (v, false) ∈ a₂)
    (heq' : cs (k + 1) = insert (a₁.resolvent a₂ v) (cs k))
    (hRbig : m < (a₁.resolvent a₂ v).width ∧ a₁.resolvent a₂ v ∉ cs k)
    (hinv : WideFwdInv S cs m c₀ σ₀ k) :
    WideBad S cs m k ∨ WideFwdInv S cs m c₀ σ₀ (k + 1) := by
  obtain ⟨σ, W, hσ, hag₀, hW, hsatBig⟩ := hinv
  set R := a₁.resolvent a₂ v
  set d := clauseVars c₀ ∪ W
  have hbig_ins : bigClauses (cs (k + 1)) m = insert R (bigClauses (cs k) m) :=
    Finset.ext fun _ => by grind
  have hRnmem : R ∉ bigClauses (cs k) m := by grind
  have hd_budget : d.card + 1 ≤ m + s := by
    finset_card [card_clauseVars_le_width c₀, hW, hbig_ins, hRnmem, hwide_succ]
  have finish {τ : V → Bool} {e : Finset V} (hτ : S.Mem τ e) (hext : Extends σ d τ e)
      {l : Literal V} (hlR : l ∈ R) (hle : l.1 ∈ e) (hτl : τ l.1 = l.2) :
      WideFwdInv S cs m c₀ σ₀ (k + 1) :=
    ⟨τ, insert l.1 W, S.restrict hτ (Finset.union_subset (Finset.subset_union_left.trans hext.1)
        (Finset.insert_subset hle (Finset.subset_union_right.trans hext.1))),
      fun x hx => (hext.2 x (Finset.mem_union_left _ hx)).trans (hag₀ x hx),
      by finset_card [hW, hbig_ins, hRnmem], fun B hB => by
        rcases Finset.mem_insert.1 (hbig_ins ▸ hB) with rfl | hB
        · exact ⟨l, hlR, by simp, hτl⟩
        · exact (hsatBig B hB).mono
            ⟨Finset.union_subset_union_right (Finset.subset_insert _ _), hext.2⟩⟩
  refine (wideSpace_witness_clause ha₁ hσ (Extends.refl σ d) hsatBig Finset.subset_union_right
    fun ha₁w => by have := card_clauseVars_le_width a₁; omega).elim .inl
    fun ⟨τ₁, e₁, hτ₁, hext₁, l₁, hl₁, hl₁e, hτ₁l⟩ => ?_
  by_cases hl₁v : l₁ = (v, true)
  · subst hl₁v
    have hext_σd₁ : Extends σ d τ₁ (insert v d) := ⟨Finset.subset_insert _ _, hext₁.2⟩
    exact (wideSpace_witness_clause (e := (clauseVars a₂).erase v) ha₂
      (S.restrict hτ₁ (Finset.insert_subset hl₁e hext₁.1)) hext_σd₁ hsatBig
      (fun x hx => by by_cases hxv : x = v <;> simp [hxv, hx]) fun ha₂w => by
        have hv : v ∈ clauseVars a₂ := fst_mem_clauseVars hav₂
        finset_card [card_clauseVars_le_width a₂]).imp_right
      fun ⟨τ₂, e₂, hτ₂, hext₂, l₂, hl₂, hl₂e, hτ₂l⟩ =>
        finish hτ₂ ⟨hext_σd₁.1.trans hext₂.1,
          fun x hx => (hext₂.2 x (hext_σd₁.1 hx)).trans (hext_σd₁.2 x hx)⟩
          (Clause.mem_resolvent.2 (.inr ⟨hl₂, fun h => by
            grind [hext₂.2 v (Finset.mem_insert_self _ _)]⟩)) hl₂e hτ₂l
  · exact .inr (finish hτ₁ hext₁ (Clause.mem_resolvent.2 (.inl ⟨hl₁, hl₁v⟩)) hl₁e hτ₁l)

/-- Advance `WideFwdInv` across a single transition `cs k → cs (k + 1)`. -/
private theorem wideSpace_fwd_step {φ : CNF V} {p m s : ℕ}
    {S : DuplicatorStrategy φ p} {cs : ℕ → Finset (Clause V)}
    {c₀ : Clause V} {σ₀ : V → Bool} (hm : ∀ c ∈ φ, c.width ≤ m)
    (hp : 2 * m + s < p) (hc₀w : c₀.width ≤ m)
    {k : ℕ} (htr : ∃ mv, (wideClauseConfigLTS φ m s).Tr (cs k) mv (cs (k + 1)))
    (hinv : WideFwdInv S cs m c₀ σ₀ k) :
    WideBad S cs m k ∨ WideFwdInv S cs m c₀ σ₀ (k + 1) := by
  by_cases hsub : bigClauses (cs (k + 1)) m ⊆ bigClauses (cs k) m
  · obtain ⟨σ, W, hσ, hag₀, -, hsatBig⟩ := hinv
    choose l hlB hl_in hl_eq using fun B : {B // B ∈ bigClauses (cs (k + 1)) m} =>
      hsatBig B.val (hsub B.property)
    exact .inr ⟨σ, (bigClauses (cs (k + 1)) m).attach.image fun B => (l B).1,
      S.restrict hσ (Finset.union_subset Finset.subset_union_left <|
        Finset.image_subset_iff.2 fun B _ => hl_in B),
      hag₀, Finset.card_image_le.trans_eq Finset.card_attach, fun B hB =>
        ⟨l ⟨B, hB⟩, hlB ⟨B, hB⟩, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨B, hB⟩)), hl_eq ⟨B, hB⟩⟩⟩
  · obtain ⟨_, hstep', hwide'⟩ := htr
    generalize heq' : cs (k + 1) = M' at hstep'
    cases hstep' with
    | download hA => exact absurd (fun c hc => by have := hm _ hA; rw [heq'] at hc; grind) hsub
    | erase _ => exact absurd (fun c hc => by rw [heq'] at hc; grind) hsub
    | @infer a₁ a₂ v ha₁ ha₂ _ hav₂ =>
      exact wideSpace_step_big_infer hp hc₀w hwide' ha₁ ha₂ hav₂ heq'
        (Classical.byContradiction fun hn => hsub fun c hc => by rw [heq'] at hc; grind) hinv

/-- Iterate `wideSpace_fwd_step` from step `0` up to `n ≤ T`: either `WideBad` occurs strictly
before `n`, or `WideFwdInv` holds at `n`. -/
private theorem wideSpace_fwd_run {φ : CNF V} {p m s T : ℕ}
    {S : DuplicatorStrategy φ p} {cs : ℕ → Finset (Clause V)}
    {c₀ : Clause V} {σ₀ : V → Bool} (hm : ∀ c ∈ φ, c.width ≤ m)
    (hp : 2 * m + s < p) (hcs0 : cs 0 = ∅) (hc₀w : c₀.width ≤ m) (hσ₀ : S.Mem σ₀ (clauseVars c₀))
    (htr : ∀ i < T, ∃ mv, (wideClauseConfigLTS φ m s).Tr (cs i) mv (cs (i + 1))) :
    ∀ n ≤ T, (∃ i' < n, WideBad S cs m i') ∨ WideFwdInv S cs m c₀ σ₀ n
  | 0, _ => .inr ⟨σ₀, ∅, by simpa using hσ₀, fun _ _ => rfl, by simp,
      fun _ hB => by simp [hcs0] at hB⟩
  | n + 1, hn =>
    (wideSpace_fwd_run hm hp hcs0 hc₀w hσ₀ htr n (by omega)).elim
      (fun ⟨i', hi', hb⟩ => .inl ⟨i', by omega, hb⟩)
      fun hinv => (wideSpace_fwd_step hm hp hc₀w (htr n (by omega)) hinv).imp_left
        fun hb => ⟨n, Nat.lt_succ_self n, hb⟩

/-- Backward descent step: a falsified narrow clause at step `k + 1` forces one at some `j' ≤ k`. -/
private theorem wideSpace_step_down {φ : CNF V} {p m s T : ℕ}
    {S : DuplicatorStrategy φ p} {cs : ℕ → Finset (Clause V)}
    (hm : ∀ c ∈ φ, c.width ≤ m) (hp : 2 * m + s < p) (hcs0 : cs 0 = ∅)
    (htr : ∀ i < T, ∃ mv, (wideClauseConfigLTS φ m s).Tr (cs i) mv (cs (i + 1)))
    (hwide : ∀ i ≤ T, (bigClauses (cs i) m).card ≤ s)
    {k : ℕ} (hk : k < T) (hbad : WideBad S cs m (k + 1)) :
    ∃ j' ≤ k, WideBad S cs m j' := by
  obtain ⟨c₀, hc₀, σ₀, hσ₀, hfal₀⟩ := hbad
  obtain ⟨hc₀M, hc₀w⟩ := mem_smallClauses.1 hc₀
  by_cases hprev_mem : c₀ ∈ cs k
  · exact ⟨k, le_rfl, c₀, mem_smallClauses.2 ⟨hprev_mem, hc₀w⟩, σ₀, hσ₀, hfal₀⟩
  obtain ⟨_, hstep_last, -⟩ := htr k hk
  generalize heq : cs (k + 1) = M' at hstep_last
  rw [heq] at hc₀M
  cases hstep_last with
  | download hA =>
    exact (Finset.mem_insert.1 hc₀M).elim (fun e => absurd hfal₀ (S.not_falsifies hσ₀ _ (e ▸ hA)))
      (absurd · hprev_mem)
  | erase _ => exact absurd (Finset.mem_of_mem_erase hc₀M) hprev_mem
  | @infer c₁ c₂ pv hp₁ hp₂ _ _ =>
    have hres := (Finset.mem_insert.1 hc₀M).resolve_right hprev_mem
    obtain ⟨i', hi', hbi'⟩ | ⟨σ, W, hσ, hag₀, hW, hsatBig⟩ :=
      wideSpace_fwd_run hm hp hcs0 hc₀w hσ₀ htr k (by omega)
    · exact ⟨i', by omega, hbi'⟩
    obtain ⟨τ, hag, hτ⟩ := S.extend hσ
      (by finset_card [card_clauseVars_le_width c₀, hwide k (by omega), hW]) pv
    have hbranch {a : Clause V} (haM : a ∈ cs k) (b : Bool) (hτb : τ pv = !b)
        (hmem : ∀ l ∈ a, l ≠ (pv, b) → l ∈ c₀) : WideBad S cs m k := by
      have hfalse : ∀ l ∈ a, τ l.1 ≠ l.2 := fun l hl =>
        if hlpv : l = (pv, b) then by subst hlpv; simp [hτb]
        else have hlc₀ := hmem l hl hlpv
          (hag l.1 (Finset.mem_union_left _ (fst_mem_clauseVars hlc₀))).trans
            (hag₀ l.1 (fst_mem_clauseVars hlc₀)) ▸ (hfal₀ l hlc₀).2
      have haw : a.width ≤ m := Classical.byContradiction fun hbig =>
        let ⟨l, hl, hld, hτl⟩ := hsatBig a (mem_bigClauses.2 ⟨haM, not_le.1 hbig⟩)
        hfalse l hl ((hag l.1 hld).trans hτl)
      exact ⟨a, mem_smallClauses.2 ⟨haM, haw⟩, τ, S.restrict hτ fun _ hx => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
        by_cases hlpv : l = (pv, b) <;> grind [List.mem_toFinset, fst_mem_clauseVars, hmem l],
        fun l hl => ⟨fst_mem_clauseVars hl, hfalse l hl⟩⟩
    cases hτpv : τ pv
    · exact ⟨k, le_rfl, hbranch hp₁ true hτpv fun _ hl hne =>
        hres ▸ Clause.mem_resolvent.2 (.inl ⟨hl, hne⟩)⟩
    · exact ⟨k, le_rfl, hbranch hp₂ false hτpv fun _ hl hne =>
        hres ▸ Clause.mem_resolvent.2 (.inr ⟨hl, hne⟩)⟩

/-- **Galesi–Kołodziejczyk–Thapen Theorem 3.4 (Duplicator strategy form)**
[GalesiKolodziejczykThapen2025]: if Duplicator has a winning `p`-pebble strategy on a formula `φ`
whose clauses all have width at most `m`, and `φ` has a configuration-style resolution refutation
holding at most `s` clauses of width strictly greater than `m` at any step, then `p ≤ 2 * m + s`.
-/
theorem DuplicatorStrategy.le_two_mul_add_of_refutableInWideSpace {p m s : ℕ}
    (S : DuplicatorStrategy φ p) (hm : ∀ c ∈ φ, c.width ≤ m)
    (h : φ.RefutableInWideSpace m s) : p ≤ 2 * m + s := by
  by_contra! hp
  obtain ⟨_, M, hM, hnil⟩ := h
  obtain ⟨T, cs, hcs0, hcsLast, htr⟩ := mTr_to_path hM
  have hwide : ∀ i ≤ T, (bigClauses (cs i) m).card ≤ s := fun
    | 0, _ => by simp [hcs0, bigClauses]
    | k + 1, hk => (htr k (by omega)).choose_spec.2
  suffices ∀ j ≤ T, ¬ WideBad S cs m j by
    obtain ⟨σ_init, _, hσ_init⟩ := S.nonempty
    exact this T le_rfl ⟨[], mem_smallClauses.2 ⟨hcsLast ▸ hnil, by simp⟩, σ_init,
      by simpa [clauseVars] using S.restrict hσ_init (Finset.empty_subset _), falsifies_nil _ _⟩
  exact fun j => Nat.strong_induction_on j fun
    | 0, _, _, ⟨_, hc₀, _⟩ => by simp [hcs0] at hc₀
    | k + 1, ih, hk, hbad =>
      let ⟨j', hj', hbad'⟩ := wideSpace_step_down hm hp hcs0 htr hwide (by omega) hbad
      ih j' (by omega) (by omega) hbad'

/-- **Galesi–Kołodziejczyk–Thapen Theorem 3.4** [GalesiKolodziejczykThapen2025]: if `φ` is a
`k`-CNF (`k ≤ m`) that admits a configuration-style resolution refutation keeping at most `s`
clauses of width strictly greater than `m` in memory at any step, then `φ` has a resolution
refutation of width at most `2 * m + s`. -/
theorem RefutableInWideSpace.refutableInWidth {k m s : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (hkm : k ≤ m) (h : φ.RefutableInWideSpace m s) : φ.RefutableInWidth (2 * m + s) := by
  by_contra hw
  have hle := (DuplicatorStrategy.ofNotRefutableInWidth
    (fun c hc => by have := hk c hc; omega) hw).le_two_mul_add_of_refutableInWideSpace
    (fun c hc => (hk c hc).trans hkm) h
  omega

/-- Arithmetic core for Bonacina's quadratic total-space bound: writing `n = 4 * q + r` with
`r < 4` gives `n ^ 2 ≤ 8 * ((q + 1) * (2 * q + r))`. -/
private theorem sq_le_eight_mul_div_four {n : ℕ} :
    n ^ 2 ≤ 8 * ((n / 4 + 1) * (2 * (n / 4) + n % 4)) := by
  have : (n % 4) ^ 2 ≤ 8 * (n % 4) := sq (n % 4) ▸ Nat.mul_le_mul_right _ (by omega)
  have h : (4 * (n / 4) + n % 4) ^ 2 + 16 * (n / 4) + 8 * (n % 4) =
      8 * ((n / 4 + 1) * (2 * (n / 4) + n % 4)) + (n % 4) ^ 2 := by ring
  rw [Nat.div_add_mod] at h
  omega

/-- Shared Markov-counting specialization of GKT Theorem 3.4 at width cutoff `m`. -/
private theorem DuplicatorStrategy.sq_le_eight_mul_of_cutoff {k p t m n : ℕ}
    (S : DuplicatorStrategy φ p) (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : φ.RefutableInTotalSpace t) (hkm : k ≤ m) (hqm : n / 4 ≤ m)
    (hnp : 2 * (n / 4) + n % 4 ≤ p - 2 * m) : n ^ 2 ≤ 8 * t :=
  sq_le_eight_mul_div_four.trans <| Nat.mul_le_mul_left 8 <|
    (Nat.mul_le_mul (by omega : n / 4 + 1 ≤ m + 1) hnp).trans <| by
    have hwide := S.le_two_mul_add_of_refutableInWideSpace
      (fun c hc => (hk c hc).trans hkm) (h.refutableInWideSpace m)
    simpa [mul_comm] using
      (Nat.le_div_iff_mul_le (Nat.succ_pos m)).1 (Nat.sub_le_iff_le_add'.2 hwide)

/-- **Bonacina's quadratic total-space lower bound (Duplicator strategy form)** [Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]:
for every `k`-CNF `φ` with a `p`-pebble Duplicator strategy and every resolution refutation of
`φ` in total space `t`, `(p - 2 * k) ^ 2 ≤ 8 * t`. -/
theorem DuplicatorStrategy.sub_two_mul_sq_le_eight_mul_totalSpace {k p t : ℕ}
    (S : DuplicatorStrategy φ p) (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : φ.RefutableInTotalSpace t) : (p - 2 * k) ^ 2 ≤ 8 * t :=
  S.sq_le_eight_mul_of_cutoff hk h (Nat.le_add_right k _) (Nat.le_add_left _ k) (by omega)

/-- **Bonacina's quadratic total-space lower bound (`p ^ 2 ≤ 8 * t` for `4 * k ≤ p`)**
[Bonacina2016] [Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]. -/
theorem DuplicatorStrategy.sq_le_eight_mul_totalSpace {k p t : ℕ}
    (S : DuplicatorStrategy φ p) (hk : ∀ c ∈ φ, c.width ≤ k) (hpk : 4 * k ≤ p)
    (h : φ.RefutableInTotalSpace t) : p ^ 2 ≤ 8 * t :=
  S.sq_le_eight_mul_of_cutoff hk h (by omega) le_rfl (by omega)

/-- **Total space bounds resolution width (`Ω(w²)` total space)** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]: a `k`-CNF
refutable in total space `t` is refutable in width at most `2 * k + Nat.sqrt (8 * t)`. -/
theorem RefutableInTotalSpace.refutableInWidth {k t : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (h : φ.RefutableInTotalSpace t) : φ.RefutableInWidth (2 * k + Nat.sqrt (8 * t)) := by
  by_contra hw
  have hsq := (DuplicatorStrategy.ofNotRefutableInWidth
    (fun c hc => by have := hk c hc; omega) hw).sub_two_mul_sq_le_eight_mul_totalSpace hk h
  have hlt := Nat.lt_succ_sqrt' (8 * t)
  rw [Nat.succ_eq_add_one] at hlt
  rw [Nat.add_assoc, Nat.add_sub_cancel_left] at hsq
  omega

/-- Contrapositive form of [Galesi, Kołodziejczyk and Thapen, Corollary
3.5][GalesiKolodziejczykThapen2025]: if a `k`-CNF `φ` has no width-`w` refutation and
`4 * k ≤ w + 1`, any total-space-`t` refutation satisfies `(w + 1) ^ 2 ≤ 8 * t`. -/
theorem RefutableInTotalSpace.sq_le_eight_mul_of_not_refutableInWidth {k w t : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (hwk : 4 * k ≤ w + 1) (hw : ¬ φ.RefutableInWidth w)
    (h : φ.RefutableInTotalSpace t) : (w + 1) ^ 2 ≤ 8 * t :=
  (DuplicatorStrategy.ofNotRefutableInWidth
    (fun c hc => by have := hk c hc; omega) hw).sq_le_eight_mul_totalSpace hk hwk h

end TotalSpaceLowerBounds

section PigeonholeAndTseitin

/-- **Extended pigeonhole needs linear variable space**: if `EPHP^m_n` is refutable in variable
space `s`, then `n ≤ s` (and `n + 1 ≤ s` when `1 ≤ n`). -/
theorem le_refutableInVarSpace_pigeonholeExt {m n s : ℕ}
    (h : (pigeonholeExt m n).RefutableInVarSpace s) : n ≤ s := match n with
  | 0 => Nat.zero_le _
  | n + 1 => Nat.le_of_succ_le ((pigeonholeExtStrategy m n).add_one_le_of_refutableInVarSpace h)

/-- **Extended pigeonhole needs `Ω(n²)` total space** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]: unconditionally
`(n - 6) ^ 2 ≤ 8 * t`, and `n ^ 2 ≤ 8 * t` whenever `12 ≤ n`. -/
theorem sub_six_sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt {m n t : ℕ}
    (h : (pigeonholeExt m n).RefutableInTotalSpace t) : (n - 6) ^ 2 ≤ 8 * t := match n with
  | 0 => by simp
  | n + 1 => by
    simpa using (pigeonholeExtStrategy m n).sub_two_mul_sq_le_eight_mul_totalSpace
      (fun _ => width_le_three_of_mem_pigeonholeExt) h

/-- **Extended pigeonhole needs `n ^ 2 / 8` total space for `n ≥ 12`** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]. -/
theorem sq_le_eight_mul_refutableInTotalSpace_pigeonholeExt {m n t : ℕ} (hn : 12 ≤ n)
    (h : (pigeonholeExt m n).RefutableInTotalSpace t) : n ^ 2 ≤ 8 * t := match n with
  | 0 => by omega
  | n + 1 => (pigeonholeExtStrategy m n).sq_le_eight_mul_totalSpace
      (fun _ => width_le_three_of_mem_pigeonholeExt) (by omega) h

end PigeonholeAndTseitin

end CNF

namespace Tseitin

section Multigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {ends : E → Sym2 V} {χ : V → Bool}

/-- **Variable-space lower bound for Tseitin formulas on multigraphs**. -/
theorem minBalancedCut_le_of_refutableInVarSpace (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV : 2 ≤ Fintype.card V) {k s : ℕ} (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (h : (CNF.tseitinFormula ends χ).RefutableInVarSpace s) :
    Multigraph.minBalancedCut ends ≤ ↑(max (s - 1) k) :=
  minBalancedCut_le_of_refutableInWidth hG hV <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hk hc)

/-- **Total-space lower bound for Tseitin formulas on multigraphs**: on a connected multigraph with
at least two vertices and max non-loop vertex incidence `k`,
`minBalancedCut ends ≤ 2 * k + Nat.sqrt (8 * t)`. -/
theorem minBalancedCut_le_of_refutableInTotalSpace (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV : 2 ≤ Fintype.card V) {k t : ℕ} (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    (h : (CNF.tseitinFormula ends χ).RefutableInTotalSpace t) :
    Multigraph.minBalancedCut ends ≤ ↑(2 * k + Nat.sqrt (8 * t)) :=
  minBalancedCut_le_of_refutableInWidth hG hV <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hk hc)

end Multigraph

end Tseitin

namespace CNF

/-- **Expander Tseitin formulas need `Ω(n)` variable space**
[Atserias and Dalmau][AtseriasDalmau2008] [Ben-Sasson and Wigderson][BenSassonWigderson2001]: for
every `n ≥ 4392000`, there is an unsatisfiable `120`-CNF on at most `120 n` variables with at most
`2 ^ 120 · n` clauses whose resolution refutations in variable space `s` all satisfy
`n ≤ 18000 * s`. -/
theorem exists_forall_refutableInVarSpace_le :
    ∀ n ≥ 4392000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ s, φ.RefutableInVarSpace s → n ≤ 18000 * s := fun n hn => by
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hw, hunsat, fun s hs => ?_⟩
  have hle : n ≤ 18000 * max (s - 1) 120 := by
    exact_mod_cast he.trans (mul_le_mul_right (Tseitin.minBalancedCut_le_of_refutableInVarSpace
      hG (by simpa using (by omega : 2 ≤ n)) hdeg hs) 18000)
  omega

/-- **Expander Tseitin formulas need `Ω(n²)` total space** [Bonacina][Bonacina2016]
[Galesi, Kołodziejczyk and Thapen, Corollary 3.5][GalesiKolodziejczykThapen2025]
[Ben-Sasson and Wigderson][BenSassonWigderson2001]: for every `n ≥ 8640000`, there is an
unsatisfiable `120`-CNF on at most `120 n` variables with at most `2 ^ 120 · n` clauses whose
resolution refutations in total space `t` all satisfy `n ^ 2 ≤ 2592000000 * t`. -/
theorem exists_forall_refutableInTotalSpace_le :
    ∀ n ≥ 8640000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ t, φ.RefutableInTotalSpace t → n ^ 2 ≤ 2592000000 * t := fun n hn => by
  obtain ⟨m, hm, ends, χ, -, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hw, hunsat, fun t ht => ?_⟩
  have hV : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
  have he' : n ≤ 18000 * #(Multigraph.edgeCut ends S) := by exact_mod_cast hS ▸ he
  have htsq := ht.sq_le_eight_mul_of_not_refutableInWidth (w := #(Multigraph.edgeCut ends S) - 1)
    hw (by omega) fun hw' => by
    have := ENat.natCast_le_natCast.mp
      (hS.trans_le (Tseitin.minBalancedCut_le_of_refutableInWidth hG hV hw'))
    omega
  rw [show #(Multigraph.edgeCut ends S) - 1 + 1 = #(Multigraph.edgeCut ends S) by omega] at htsq
  exact (Nat.pow_le_pow_left he' 2).trans <|
    (by ring : _ = 18000 ^ 2 * #(Multigraph.edgeCut ends S) ^ 2).trans_le <|
      (Nat.mul_le_mul_left _ htsq).trans_eq (by ring)

end CNF

end Cslib.Logic.PL
