/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Foundations.Data.List.Filter

/-!
# Splitting clauses into clauses of width three

A clause `l₁ ∨ l₂ ∨ ⋯ ∨ lₘ` with `m > 3` is equisatisfiable with the chain of width-three clauses

`(l₁ ∨ l₂ ∨ y₀) ∧ (¬y₀ ∨ l₃ ∨ y₁) ∧ ⋯ ∧ (¬yₘ₋₄ ∨ lₘ₋₁ ∨ lₘ)`

in fresh variables `y₀, …, yₘ₋₄`: in a satisfying assignment `yⱼ` can be taken to say that one of
the literals after `lⱼ₊₂` is true [Arora and Barak, Section 2.3.1][AroraBarak09]. Splitting every
clause of a formula, with the fresh variables of a clause indexed by its position, gives a formula
with clauses of width at most three that is satisfiable exactly when the original one is.

## Main definitions

* `Cslib.Logic.PL.Clause.splitAux`, `Cslib.Logic.PL.Clause.split3`: the chain of width-three
  clauses for one clause.
* `Cslib.Logic.PL.CNF.to3CNF`: every clause split, over the variables `V ⊕ (ℕ × ℕ)`.
* `Cslib.Logic.PL.CNF.to3CNFAssignment`: the explicit extension of an assignment to the auxiliary
  variables.

## Main results

* `Cslib.Logic.PL.CNF.length_le_three_of_mem_to3CNF`: every clause has at most three literals.
* `Cslib.Logic.PL.CNF.eval_to3CNF_to3CNFAssignment`,
  `Cslib.Logic.PL.CNF.eval_comp_inl_of_eval_to3CNF`: satisfying assignments of the formula and of
  its split, mapped explicitly in both directions.
* `Cslib.Logic.PL.CNF.satisfiable_to3CNF`: splitting preserves satisfiability.
* `Cslib.Logic.PL.CNF.inl_mem_vars_to3CNF_iff`: splitting keeps the original variables.
* `Cslib.Logic.PL.CNF.length_to3CNF`, `Cslib.Logic.PL.CNF.length_to3CNF_le`,
  `Cslib.Logic.PL.CNF.countUnsat_comp_inl_le_countUnsat_to3CNF`: splitting replaces a clause of
  width `w ≥ 3` by `w - 2` clauses and keeps every falsified clause falsified.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Logic.PL

variable {V W : Type*}

/-! ### One clause -/

/-- The chain of width-three clauses for the clause `carry :: rest`, with auxiliary variables
`fresh j, fresh (j + 1), …`. -/
def Clause.splitAux (fresh : ℕ → W) : ℕ → Literal W → Clause W → CNF W
  | j, carry, b :: c :: d :: rest =>
    [carry, b, (fresh j, true)] :: Clause.splitAux fresh (j + 1) (fresh j, false) (c :: d :: rest)
  | _, carry, rest => [carry :: rest]

/-- The chain of width-three clauses for a clause, with auxiliary variables `fresh j,
fresh (j + 1), …`. A clause with at most three literals is kept as it is. -/
def Clause.split3 (fresh : ℕ → W) (j : ℕ) : Clause W → CNF W
  | [] => [[]]
  | carry :: rest => Clause.splitAux fresh j carry rest

private theorem Clause.length_le_three_of_mem_splitAux (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) : ∀ d ∈ Clause.splitAux fresh j carry rest, d.length ≤ 3 := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih => -- b :: c :: d :: rest: emit a clause
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · exact ih e he
  | case2 j carry rest hrest => -- at most two literals after carry
    intro e he
    obtain rfl := List.mem_singleton.mp he
    match rest, hrest with
    | [], _ | [_], _ | [_, _], _ => simp
    | _ :: _ :: _ :: _, hrest => exact absurd rfl (hrest _ _ _ _)

/-- Resolving on the auxiliary variables: an assignment satisfying the chain satisfies the
clause. -/
private theorem Clause.eval_of_eval_splitAux (fresh : ℕ → W) (σ : W → Bool) (j : ℕ)
    (carry : Literal W) (rest : Clause W) (h : (Clause.splitAux fresh j carry rest).eval σ = true) :
    Clause.eval σ (carry :: rest) = true := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j _ _ _ _ _ ih => -- b :: c :: d :: rest: emit a clause
    rw [CNF.eval_cons, Bool.and_eq_true] at h
    have h₂ := ih h.2
    have h₁ := h.1
    simp only [Clause.eval_cons, Literal.eval, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at h₁ h₂ ⊢
    cases hf : σ (fresh j)
    · simp only [hf, Bool.false_eq_true, or_false] at h₁
      tauto
    · simp only [hf, Bool.true_eq_false, false_or] at h₂
      tauto
  | case2 => simpa using h -- at most two literals after carry

/-- An assignment satisfying the clause, and giving each auxiliary variable `fresh k` the value of
the literals after its position, satisfies the chain. -/
private theorem Clause.eval_splitAux (fresh : ℕ → W) (σ : W → Bool) (j : ℕ) (carry : Literal W)
    (rest : Clause W) (hfresh : ∀ k, j ≤ k → σ (fresh k) = Clause.eval σ (rest.drop (k - j + 1)))
    (h : Clause.eval σ (carry :: rest) = true) :
    (Clause.splitAux fresh j carry rest).eval σ = true := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih => -- b :: c :: d :: rest: emit a clause
    have hj : σ (fresh j) = Clause.eval σ (c :: d :: rest) := by simpa using hfresh j le_rfl
    rw [CNF.eval_cons, Bool.and_eq_true]
    refine ⟨?_, ih (fun k hk => ?_) ?_⟩
    · simp only [Clause.eval_cons, Literal.eval, Clause.eval_nil, Bool.or_false, beq_true,
        hj] at h ⊢
      simpa [Bool.or_assoc] using h
    · rw [hfresh k (by omega), show k - j + 1 = (k - (j + 1) + 1) + 1 by omega,
        List.drop_succ_cons]
    · rw [Clause.eval_cons]
      cases hc : Clause.eval σ (c :: d :: rest) <;> simp [Literal.eval, hj, hc]
  | case2 => simpa using h -- at most two literals after carry

/-! ### Formulas -/

/-- Split every clause of a formula, renaming its variables into the left summand and naming the
auxiliary variables of clause `i` by `(i, j)`. -/
def CNF.to3CNF (φ : CNF V) : CNF (V ⊕ (ℕ × ℕ)) :=
  φ.zipIdx.flatMap fun x =>
    Clause.split3 (fun j => Sum.inr (x.2, j)) 0 (x.1.relabel Sum.inl)

/-- Every clause in `Clause.split3 fresh j c` has at most three literals. -/
theorem Clause.length_le_three_of_mem_split3 (fresh : ℕ → W) (j : ℕ) (c : Clause W) :
    ∀ d ∈ Clause.split3 fresh j c, d.length ≤ 3 := by
  cases c with
  | nil => simp [Clause.split3]
  | cons carry rest => exact Clause.length_le_three_of_mem_splitAux fresh j carry rest

/-- Every clause of `CNF.to3CNF φ` has at most three literals. -/
theorem CNF.length_le_three_of_mem_to3CNF {φ : CNF V} {c : Clause (V ⊕ (ℕ × ℕ))}
    (hc : c ∈ φ.to3CNF) : c.length ≤ 3 := by
  obtain ⟨x, -, hc⟩ := List.mem_flatMap.1 hc
  exact Clause.length_le_three_of_mem_split3 _ _ _ c hc

/-- Any assignment satisfying `Clause.split3 fresh j c` satisfies `c`. -/
theorem Clause.eval_of_eval_split3 (fresh : ℕ → W) (σ : W → Bool) (j : ℕ) (c : Clause W)
    (h : (Clause.split3 fresh j c).eval σ = true) : c.eval σ = true := by
  cases c with
  | nil => simp [Clause.split3] at h
  | cons carry rest => exact Clause.eval_of_eval_splitAux fresh σ j carry rest h

/-- **Splitting, backward witnesses.** An assignment satisfying the split formula satisfies the
original formula on the original variables. -/
theorem CNF.eval_comp_inl_of_eval_to3CNF {φ : CNF V} {τ : V ⊕ (ℕ × ℕ) → Bool}
    (hτ : φ.to3CNF.eval τ = true) : φ.eval (τ ∘ Sum.inl) = true := by
  refine (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hmem : (φ[i], i) ∈ φ.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp [hi])
  simpa using Clause.eval_of_eval_split3 _ _ _ _ ((CNF.eval_flatMap_eq_true_iff τ _ _).1 hτ _ hmem)

/-- The explicit extension of an assignment `σ` of `φ` to the variables of `φ.to3CNF`: the
auxiliary variable `(i, k)` of clause `i` says that one of the literals of clause `i` after
position `k + 1` holds under `σ` [Arora and Barak, Section 2.3.1][AroraBarak09]. -/
def CNF.to3CNFAssignment (φ : CNF V) (σ : V → Bool) : V ⊕ (ℕ × ℕ) → Bool :=
  Sum.elim σ fun (i, k) => Clause.eval σ ((φ.getD i []).drop (k + 2))

@[simp]
theorem CNF.to3CNFAssignment_inl (φ : CNF V) (σ : V → Bool) (v : V) :
    φ.to3CNFAssignment σ (.inl v) = σ v :=
  rfl

@[simp]
theorem CNF.to3CNFAssignment_inr (φ : CNF V) (σ : V → Bool) (i k : ℕ) :
    φ.to3CNFAssignment σ (.inr (i, k)) = Clause.eval σ ((φ.getD i []).drop (k + 2)) :=
  rfl

/-- **Splitting, forward witnesses.** The explicit extension of an assignment satisfying `φ`
satisfies the split formula. -/
theorem CNF.eval_to3CNF_to3CNFAssignment {φ : CNF V} {σ : V → Bool} (hσ : φ.eval σ = true) :
    φ.to3CNF.eval (φ.to3CNFAssignment σ) = true := by
  refine (CNF.eval_flatMap_eq_true_iff _ _ _).2 fun ⟨c, i⟩ hx => ?_
  rw [List.mem_zipIdx_iff_getElem?] at hx
  have hci : φ.getD i [] = c := by simp [List.getD_eq_getElem?_getD, hx]
  have hc : c.eval σ = true :=
    (CNF.eval_eq_true_iff _ _).1 hσ c (List.mem_of_getElem? (by simpa using hx))
  cases c with
  | nil => simp at hc
  | cons carry rest =>
    refine Clause.eval_splitAux (rest := Clause.relabel Sum.inl rest) _ _ 0 _ (fun k _ => ?_) ?_
    · rw [show (Clause.relabel Sum.inl rest).drop (k - 0 + 1) =
          Clause.relabel Sum.inl (rest.drop (k + 1)) by simp [Clause.relabel, List.map_drop],
        Clause.eval_relabel, CNF.to3CNFAssignment_inr, hci]
      rfl
    · exact (Clause.eval_relabel Sum.inl _ (carry :: rest)).trans hc

/-- Splitting the clauses of a formula preserves satisfiability. -/
theorem CNF.satisfiable_to3CNF (φ : CNF V) : φ.to3CNF.Satisfiable ↔ φ.Satisfiable :=
  ⟨fun ⟨_, hτ⟩ => ⟨_, CNF.eval_comp_inl_of_eval_to3CNF hτ⟩,
    fun ⟨_, hσ⟩ => ⟨_, CNF.eval_to3CNF_to3CNFAssignment hσ⟩⟩

/-- The chain for a clause `carry :: rest` has `rest.length - 1` clauses, and at least one. -/
private theorem Clause.length_splitAux (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) :
    (Clause.splitAux fresh j carry rest).length = max 1 (rest.length - 1) := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 _ _ _ _ _ _ ih => -- b :: c :: d :: rest: emit a clause
    simp only [List.length_cons] at ih ⊢
    omega
  | case2 _ _ rest hrest => -- at most two literals after carry
    match rest, hrest with
    | [], _ | [_], _ | [_, _], _ => simp
    | _ :: _ :: _ :: _, hrest => exact absurd rfl (hrest _ _ _ _)

/-- Splitting a clause of width `w` gives `w - 2` clauses, and at least one. -/
theorem Clause.length_split3 (fresh : ℕ → W) (j : ℕ) (c : Clause W) :
    (Clause.split3 fresh j c).length = max 1 (c.length - 2) := by
  cases c with
  | nil => rfl
  | cons carry rest =>
    rw [Clause.split3, Clause.length_splitAux, List.length_cons]
    rfl

/-- The number of clauses after splitting. -/
theorem CNF.length_to3CNF (φ : CNF V) :
    φ.to3CNF.length = (φ.map fun c => max 1 (c.length - 2)).sum := by
  rw [CNF.to3CNF, List.length_flatMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 φ, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun _ _ => by
    rw [Clause.length_split3, Function.comp_apply, Clause.length_relabel])

/-- Width-three splitting uses at most one clause per input clause and literal occurrence. -/
theorem CNF.length_to3CNF_le (φ : CNF V) : φ.to3CNF.length ≤ φ.length + φ.vars.length := by
  rw [CNF.length_to3CNF, CNF.length_vars]
  induction φ with
  | nil => simp
  | cons c φ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **Splitting keeps falsified clauses falsified**: an assignment of the split formula falsifies
at least as many clauses as its restriction to the original variables falsifies in the original
formula. -/
theorem CNF.countUnsat_comp_inl_le_countUnsat_to3CNF (φ : CNF V) (τ : V ⊕ (ℕ × ℕ) → Bool) :
    φ.countUnsat (τ ∘ Sum.inl) ≤ φ.to3CNF.countUnsat τ := by
  have hφ : φ.countUnsat (τ ∘ Sum.inl) = φ.zipIdx.countP fun x => !x.1.eval (τ ∘ Sum.inl) := by
    conv_lhs => rw [CNF.countUnsat, ← List.zipIdx_map_fst 0 φ, List.countP_map]
    rfl
  rw [hφ, CNF.countUnsat, CNF.to3CNF, List.countP_flatMap]
  refine List.countP_le_sum_map fun x _ hx => Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h := Clause.eval_of_eval_split3 _ τ 0 _
    (CNF.countUnsat_eq_zero_iff.1 (show CNF.countUnsat τ _ = 0 from h0))
  rw [Clause.eval_relabel] at h
  simp [h] at hx

private theorem splitAux_old (fresh : Nat → Nat × Nat) (j : Nat)
    (carry : Literal (V ⊕ (Nat × Nat)))
    (rest : Clause (V ⊕ (Nat × Nat))) (v : V) :
    Sum.inl v ∈ (Clause.splitAux (Sum.inr ∘ fresh) j carry rest).vars →
      ∃ b, (Sum.inl v, b) ∈ carry :: rest := by
  fun_induction Clause.splitAux (Sum.inr ∘ fresh) j carry rest with
  | case1 j carry a b c rest ih =>
    rw [CNF.mem_vars]
    rintro ⟨clause, hc, sign, hm⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e
      · exact ⟨sign, List.mem_cons.mpr (Or.inl e)⟩
      · exact ⟨sign, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e)))⟩
      · cases e
    · obtain ⟨bit, he⟩ := ih (CNF.mem_vars.mpr ⟨clause, hc, sign, hm⟩)
      rcases List.mem_cons.mp he with h | h
      · cases h
      · exact ⟨bit, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩
  | case2 j carry rest hrest =>
    simp [CNF.mem_vars]

/-- An original variable in the width-three expansion was present in the input formula. -/
private theorem CNF.mem_vars_of_inl_mem_vars_to3CNF (φ : CNF V) (v : V)
    (hv : Sum.inl v ∈ φ.to3CNF.vars) : v ∈ φ.vars := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨⟨orig, i⟩, horig, hc⟩ := List.mem_flatMap.mp hc
  have hsrc : orig ∈ φ := by
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp horig)
  have hsplit : ∃ sign, (Sum.inl v, sign) ∈ orig.relabel (Sum.inl (β := Nat × Nat)) := by
    cases h : orig.relabel (Sum.inl (β := Nat × Nat)) with
    | nil =>
      simp only [h, Clause.split3, List.mem_singleton] at hc
      subst c
      simp at hb
    | cons r rs =>
      rw [h, Clause.split3] at hc
      exact splitAux_old (fun j => (i, j)) 0 r rs v (CNF.mem_vars.mpr ⟨c, hc, b, hb⟩)
  obtain ⟨sign, hsign⟩ := hsplit
  obtain ⟨lit, hl, he⟩ := List.mem_map.mp hsign
  have eq : lit.1 = v := Sum.inl.inj (congrArg Prod.fst he)
  exact CNF.mem_vars.mpr ⟨orig, hsrc, lit.2, by rwa [← eq]⟩

/-- Every literal of the clause `carry :: rest` occurs in its chain. -/
private theorem Clause.exists_mem_splitAux (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) : ∀ l ∈ carry :: rest, ∃ d ∈ Clause.splitAux fresh j carry rest, l ∈ d := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih => -- b :: c :: d :: rest: emit a clause
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, List.mem_cons_self .., by simp⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, List.mem_cons_self .., by simp⟩
    obtain ⟨e, he, hle⟩ := ih l (List.mem_cons_of_mem _ hl)
    exact ⟨e, List.mem_cons_of_mem _ he, hle⟩
  | case2 => -- at most two literals after carry
    exact fun l hl => ⟨_, List.mem_singleton_self _, hl⟩

/-- The original variables of the width-three expansion are those of the input formula. -/
theorem CNF.inl_mem_vars_to3CNF_iff (φ : CNF V) (v : V) :
    Sum.inl v ∈ φ.to3CNF.vars ↔ v ∈ φ.vars := by
  refine ⟨CNF.mem_vars_of_inl_mem_vars_to3CNF φ v, fun hv => ?_⟩
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  have hrel : (Sum.inl v, b) ∈ c.relabel (Sum.inl (β := ℕ × ℕ)) := List.mem_map.2 ⟨_, hb, rfl⟩
  cases h : c.relabel (Sum.inl (β := ℕ × ℕ)) with
  | nil => simp [h] at hrel
  | cons carry rest =>
    rw [h] at hrel
    obtain ⟨d, hd, hld⟩ := Clause.exists_mem_splitAux (fun j => Sum.inr (i, j)) 0 carry rest _ hrel
    refine CNF.mem_vars.mpr ⟨d, List.mem_flatMap.mpr ⟨(c, i), ?_, ?_⟩, b, hld⟩
    · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi)
    · simpa [h, Clause.split3] using hd

end Cslib.Logic.PL
