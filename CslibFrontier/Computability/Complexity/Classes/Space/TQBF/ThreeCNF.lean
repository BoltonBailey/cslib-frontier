/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# True quantified formulas with clauses of at most three literals

`TQBFThreeCNF` is the set of formulas of `TQBFCNF` (true closed formulas
`∃ x₁, ∀ y₁, …, ∃ xₙ, ∀ yₙ, ψ` with `ψ` in conjunctive normal form) whose clauses have at most three
literals. It is `PSPACE`-complete: this is QUANTIFIED 3SAT [Garey and Johnson, Section 7.4,
p. 172][GareyJohnson1979], which Garey and Johnson credit to Stockmeyer and Meyer, with the
restriction to three literals per clause by the Lemma of Bauer, Brand, Fischer, Meyer and Paterson
[Bauer et al., Lemma, p. 18][BauerBrandFischerMeyerPaterson1973]. Stockmeyer and Meyer prove that
true quantified Boolean formulas are `PSPACE`-complete [Stockmeyer and Meyer,
Theorem 4.3][StockmeyerMeyer1973] and remark that the matrix can be taken in conjunctive normal form
for an odd number of quantifier blocks [Stockmeyer and Meyer, remark after
Theorem 4.2][StockmeyerMeyer1973], by that construction, without mentioning its width bound.

The proof here does not follow that construction: the width bound is a corollary of the
`PSPACE`-completeness of `TQBFCNF` and the clause splitting of 3SAT (`Cslib.Logic.PL.CNF.to3CNF`),
a variant of Karp's reduction from SAT to 3SAT [Karp1972].

The reduction `toTQBFThreeCNF` from `TQBFCNF` splits the clauses as for 3SAT
(`Cslib.Complexity.toThreeSAT`) and quantifies the auxiliary variables of the splitting
existentially, innermost, each in a round `∃ a, ∀ d` with a vacuous universal variable `d`.
Variables are renamed: a variable `v` of the input becomes `2 * v + 1`, the auxiliary variables
become even numbers at least `2`, and `0` is the vacuous universal variable.

Boundary cases: a formula with a free variable is not in `TQBFCNF`, and neither is its reduction,
which keeps that variable free; an empty clause stays an empty clause.

## Main definitions

* `Cslib.Complexity.TQBFThreeCNF`: the formulas of `TQBFCNF` with at most three literals per clause.
* `Cslib.Complexity.toTQBFThreeCNF`: the reduction from `TQBFCNF`.

## Main results

* `Cslib.Complexity.length_le_three_toTQBFThreeCNF`: every clause of a reduced formula has at most
  three literals, whatever the input.
* `Cslib.Complexity.toTQBFThreeCNF_mem_iff`: the reduction is correct.
* `Cslib.Complexity.computableInPolyTime_toTQBFThreeCNF`: the reduction is polynomial-time.
* `Cslib.Complexity.TQBFThreeCNF_mem_PSPACE`, `Cslib.Complexity.TQBFThreeCNF_pspaceHard`,
  `Cslib.Complexity.TQBFThreeCNF_pspaceComplete`: `TQBFThreeCNF` is `PSPACE`-complete.

## References

* [M. Bauer, D. Brand, M. Fischer, A. Meyer and M. Paterson, *A note on disjunctive form
  tautologies*][BauerBrandFischerMeyerPaterson1973]
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979]
* [L. J. Stockmeyer and A. R. Meyer, *Word problems requiring exponential
  time*][StockmeyerMeyer1973]
* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Logic.PL.QBF Turing.MultiTapeTM

/-- The formulas of `TQBFCNF` whose clauses have at most three literals. -/
def TQBFThreeCNF : Set PrenexCNF := {x | x ∈ TQBFCNF ∧ ∀ c ∈ x.matrix, c.length ≤ 3}

theorem mem_TQBFThreeCNF {x : PrenexCNF} :
    x ∈ TQBFThreeCNF ↔ x ∈ TQBFCNF ∧ ∀ c ∈ x.matrix, c.length ≤ 3 :=
  Iff.rfl

/-- The split matrix, with the variable `v` of `toThreeSAT` renamed to `v + 1`. -/
private def matrix3 (x : PrenexCNF) : CNF ℕ := (toThreeSAT x.matrix).relabel (· + 1)

/-- The auxiliary variables of the split matrix. -/
private def auxVars (x : PrenexCNF) : List ℕ := (matrix3 x).vars.filter fun v => v % 2 == 0

/-- **The reduction** from `TQBFCNF` to `TQBFThreeCNF`: split the clauses into clauses of at most
three literals, and quantify the auxiliary variables existentially, innermost. -/
def toTQBFThreeCNF (x : PrenexCNF) : PrenexCNF :=
  ⟨x.rounds.map (fun p => (2 * p.1 + 1, 2 * p.2 + 1)) ++ (auxVars x).map (·, 0), matrix3 x⟩

private theorem eval_matrix3 (x : PrenexCNF) (τ : ℕ → Bool) :
    (matrix3 x).eval τ = x.matrix.to3CNF.eval (τ ∘ (· + 1) ∘ splitVarToNat) := by
  simp only [matrix3, toThreeSAT, CNF.eval_relabel]
  rfl

/-- The variables of the split matrix: `2 * v + 1` for the variables `v` of the input, and the
auxiliary variables. -/
private theorem mem_vars_matrix3 {x : PrenexCNF} {n : ℕ} :
    n ∈ (matrix3 x).vars ↔ (∃ v ∈ x.matrix.vars, n = 2 * v + 1) ∨ n ∈ auxVars x := by
  simp only [auxVars, List.mem_filter, beq_iff_eq]
  constructor
  · intro h
    by_cases h2 : n % 2 = 0
    · exact .inr ⟨h, h2⟩
    · left
      rw [matrix3, toThreeSAT, CNF.vars_relabel, CNF.vars_relabel] at h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
      rcases s with v | p
      · exact ⟨v, (CNF.inl_mem_vars_to3CNF_iff _ v).1 hs, rfl⟩
      · simp [splitVarToNat, Nat.add_mod] at h2
  · rintro (⟨v, hv, rfl⟩ | ⟨h, -⟩)
    · rw [matrix3, toThreeSAT, CNF.vars_relabel, CNF.vars_relabel]
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, (CNF.inl_mem_vars_to3CNF_iff _ v).2 hv, rfl⟩,
        rfl⟩
    · exact h

private theorem pos_of_mem_vars_matrix3 {x : PrenexCNF} {n : ℕ} (h : n ∈ (matrix3 x).vars) :
    0 < n := by
  rw [matrix3, CNF.vars_relabel] at h
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 h
  omega

/-- Renaming the variables of the rounds by an injective map. -/
private theorem eval_rounds_map {g : ℕ → ℕ} (hg : Function.Injective g) {A B : QBF ℕ}
    (hAB : ∀ σ τ : ℕ → Bool, (∀ v, τ (g v) = σ v) → A.eval τ = B.eval σ) :
    ∀ (ps : List (ℕ × ℕ)) (σ τ : ℕ → Bool), (∀ v, τ (g v) = σ v) →
      (rounds (ps.map fun p => (g p.1, g p.2)) A).eval τ = (rounds ps B).eval σ
  | [], σ, τ, h => hAB σ τ h
  | p :: ps, σ, τ, h => by
    change (ex (g p.1) (all (g p.2) (rounds (ps.map fun p => (g p.1, g p.2)) A))).eval τ =
      (ex p.1 (all p.2 (rounds ps B))).eval σ
    have key : ∀ b c : Bool, ∀ v, Function.update (Function.update τ (g p.1) b) (g p.2) c (g v) =
        Function.update (Function.update σ p.1 b) p.2 c v := by
      intro b c v
      simp only [Function.update_apply, hg.eq_iff, h]
    simp only [eval_ex, eval_all, eval_rounds_map hg hAB ps _ _ (key _ _)]

/-- **The innermost rounds**: existential quantification of the auxiliary variables. -/
private theorem eval_aux (x : PrenexCNF) (σ τ : ℕ → Bool) (h : ∀ v, τ (2 * v + 1) = σ v) :
    (rounds ((auxVars x).map (·, 0)) (ofCNF (matrix3 x))).eval τ = (ofCNF x.matrix).eval σ := by
  have h0 : (0 : ℕ) ∉ (ofCNF (matrix3 x)).freeVars := by
    rw [mem_freeVars_ofCNF]
    exact fun h => (pos_of_mem_vars_matrix3 h).ne' rfl
  rw [eval_rounds_map_pair h0, Bool.eq_iff_iff, eval_exs_eq_true_iff, eval_ofCNF]
  constructor
  · rintro ⟨τ', hτ', he⟩
    rw [eval_ofCNF, eval_matrix3] at he
    convert CNF.eval_comp_inl_of_eval_to3CNF he using 2
    funext v
    simp only [Function.comp_apply, splitVarToNat, Sum.elim_inl]
    rw [hτ' _ (fun hm => by simp only [auxVars, List.mem_filter, beq_iff_eq] at hm; omega), h]
  · intro he
    set A := x.matrix.to3CNFAssignment σ
    let τ'' : ℕ → Bool := fun n => if n % 2 = 1 then τ n else A (.inr (Nat.unpair ((n - 2) / 2)))
    refine ⟨fun n => if n ∈ auxVars x then τ'' n else τ n, fun n hn => by simp [hn], ?_⟩
    rw [eval_ofCNF]
    have hc : (matrix3 x).eval (fun n => if n ∈ auxVars x then τ'' n else τ n) =
        (matrix3 x).eval τ'' := by
      refine CNF.eval_congr fun n hn => ?_
      by_cases hn2 : n % 2 = 0
      · simp [auxVars, hn, hn2, τ'']
      · have : n ∉ auxVars x := by simp [auxVars, hn2]
        simp only [this, ↓reduceIte, τ'', show n % 2 = 1 by omega]
    have hA : τ'' ∘ (· + 1) ∘ splitVarToNat = A := by
      funext s
      rcases s with v | ⟨i, k⟩
      · simp [τ'', splitVarToNat, A, ← h v, Nat.add_mod]
      · simp [τ'', splitVarToNat, A, Nat.add_mod]
    rw [hc, eval_matrix3, hA]
    exact CNF.eval_to3CNF_to3CNFAssignment he

private theorem eval_toTQBFThreeCNF (x : PrenexCNF) (σ τ : ℕ → Bool)
    (h : ∀ v, τ (2 * v + 1) = σ v) :
    (rounds (toTQBFThreeCNF x).rounds (ofCNF (toTQBFThreeCNF x).matrix)).eval τ =
      (rounds x.rounds (ofCNF x.matrix)).eval σ := by
  simp only [toTQBFThreeCNF, rounds_append]
  exact eval_rounds_map (g := fun v => 2 * v + 1) (fun a b h => by simp only at h; omega)
    (fun σ τ h => eval_aux x σ τ h) x.rounds σ τ h

/-- The reduction of a formula is closed exactly when the formula is. -/
private theorem closed_toTQBFThreeCNF_iff (x : PrenexCNF) :
    (rounds (toTQBFThreeCNF x).rounds (ofCNF (toTQBFThreeCNF x).matrix)).Closed ↔
      (rounds x.rounds (ofCNF x.matrix)).Closed := by
  have hvars : ∀ (ps : List (ℕ × ℕ)) (ψ : CNF ℕ), (∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ roundVars ps) ↔
      ∀ v ∈ ψ.vars, v ∈ roundVars ps := fun ps ψ =>
    ⟨fun h v hv => let ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hv; h c hc _ hb,
      fun h c hc l hl => h _ (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)⟩
  rw [closed_rounds_ofCNF_iff, closed_rounds_ofCNF_iff, hvars, hvars]
  have hround : ∀ v, 2 * v + 1 ∈ roundVars (toTQBFThreeCNF x).rounds ↔ v ∈ roundVars x.rounds := by
    intro v
    simp only [toTQBFThreeCNF, roundVars, List.flatMap_append, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨_, ⟨p, hp, rfl⟩, h | h⟩ | ⟨_, ⟨a, ha, rfl⟩, h | h⟩)
      · exact ⟨p, hp, .inl (by omega)⟩
      · exact ⟨p, hp, .inr (by omega)⟩
      · simp only [auxVars, List.mem_filter, beq_iff_eq] at ha
        omega
      · omega
    · rintro ⟨p, hp, rfl | rfl⟩
      · exact .inl ⟨_, ⟨p, hp, rfl⟩, .inl rfl⟩
      · exact .inl ⟨_, ⟨p, hp, rfl⟩, .inr rfl⟩
  refine ⟨fun h v hv => (hround v).1 (h _ (mem_vars_matrix3.2 (.inl ⟨v, hv, rfl⟩))),
    fun h n hn => ?_⟩
  rcases mem_vars_matrix3.1 hn with ⟨v, hv, rfl⟩ | ha
  · exact (hround v).2 (h v hv)
  · simp only [toTQBFThreeCNF, roundVars, List.flatMap_append, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_cons]
    exact .inr ⟨_, ⟨n, ha, rfl⟩, .inl rfl⟩

/-- Every clause of `toTQBFThreeCNF x` has at most three literals, for every input `x`. -/
theorem length_le_three_toTQBFThreeCNF (x : PrenexCNF) :
    ∀ c ∈ (toTQBFThreeCNF x).matrix, c.length ≤ 3 := by
  intro c hc
  simp only [toTQBFThreeCNF, matrix3, toThreeSAT, CNF.relabel, List.mem_map] at hc
  obtain ⟨c', ⟨c'', hc'', rfl⟩, rfl⟩ := hc
  simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF hc''

/-- **Correctness of the reduction**: `toTQBFThreeCNF x` is in `TQBFThreeCNF` exactly when `x` is
in `TQBFCNF`. -/
theorem toTQBFThreeCNF_mem_iff (x : PrenexCNF) :
    toTQBFThreeCNF x ∈ TQBFThreeCNF ↔ x ∈ TQBFCNF := by
  rw [mem_TQBFThreeCNF, mem_TQBFCNF, mem_TQBFCNF, mem_TQBF, mem_TQBF, closed_toTQBFThreeCNF_iff,
    eval_toTQBFThreeCNF x (fun _ => false) (fun _ => false) (fun _ => rfl)]
  exact and_iff_left (length_le_three_toTQBFThreeCNF x)

private theorem computableInPolyTime_matrix3 :
    ComputableInPolyTime matrix3 encPrenexCNF encCNF :=
  (CNF.computableInPolyTime_relabel (by fun_prop : ComputableInPolyTime (· + 1) encNat encNat)).comp
    (computableInPolyTime_toThreeSAT.comp (by fun_prop))

attribute [local fun_prop] ComputableInPolyTime.binary_mod' in
/-- **The reduction is polynomial-time.** -/
@[fun_prop]
theorem computableInPolyTime_toTQBFThreeCNF :
    ComputableInPolyTime toTQBFThreeCNF encPrenexCNF encPrenexCNF := by
  have hm := computableInPolyTime_matrix3
  have hv : ComputableInPolyTime (fun x => (matrix3 x).vars) encPrenexCNF (encList encNat) :=
    (CNF.computableInPolyTime_vars encNat).comp hm
  unfold toTQBFThreeCNF auxVars
  fun_prop

/-- `TQBFCNF` reduces to `TQBFThreeCNF` in polynomial time via `toTQBFThreeCNF`. -/
theorem polyTimeReducible_TQBFCNF_TQBFThreeCNF :
    PolyTimeReducible encPrenexCNF encPrenexCNF TQBFCNF TQBFThreeCNF :=
  ⟨toTQBFThreeCNF, computableInPolyTime_toTQBFThreeCNF, fun x => (toTQBFThreeCNF_mem_iff x).symm⟩

/-- `TQBFThreeCNF` is in `PSPACE`: it is `TQBFCNF` with a polynomial-time check of the clause
widths. -/
theorem TQBFThreeCNF_mem_PSPACE : TQBFThreeCNF ∈ PSPACE encPrenexCNF := by
  refine inter_mem_PSPACE (B := {x : PrenexCNF | ∀ c ∈ x.matrix, c.length ≤ 3}) TQBFCNF_mem_PSPACE
    (P_subset_PSPACE ⟨fun x => x.matrix.all fun c => decide (c.length ≤ 3), by fun_prop,
      fun x => ?_⟩)
  simp

/-- `TQBFThreeCNF` is `PSPACE`-hard. -/
theorem TQBFThreeCNF_pspaceHard : PSPACEHard encPrenexCNF TQBFThreeCNF :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_TQBFThreeCNF

/-- **True quantified formulas in conjunctive normal form with at most three literals per clause
are `PSPACE`-complete**: QUANTIFIED 3SAT [Garey and Johnson, Section 7.4, p. 172][GareyJohnson1979],
credited there to [Stockmeyer and Meyer][StockmeyerMeyer1973]. The width bound is a corollary of
`TQBFCNF_pspaceComplete` via `polyTimeReducible_TQBFCNF_TQBFThreeCNF`. -/
theorem TQBFThreeCNF_pspaceComplete : PSPACEComplete encPrenexCNF TQBFThreeCNF :=
  ⟨TQBFThreeCNF_mem_PSPACE, TQBFThreeCNF_pspaceHard⟩

/-- Boundary: the tautological width-four clause `x₀ ∨ ¬x₀ ∨ x₁ ∨ ¬x₁` with `x₀` and `x₁` free is
split, and the formula with its auxiliary rounds evaluates to true, but it stays open and so is
rejected; under `∃ x₀, ∀ x₁` it is accepted. -/
private example :
    toTQBFThreeCNF ⟨[], [[(0, true), (0, false), (1, true), (1, false)]]⟩ ∉ TQBFThreeCNF ∧
    (rounds (toTQBFThreeCNF ⟨[], [[(0, true), (0, false), (1, true), (1, false)]]⟩).rounds
      (ofCNF (toTQBFThreeCNF ⟨[], [[(0, true), (0, false), (1, true), (1, false)]]⟩).matrix)).eval
      (fun _ => false) = true ∧
    toTQBFThreeCNF ⟨[(0, 1)], [[(0, true), (0, false), (1, true), (1, false)]]⟩ ∈ TQBFThreeCNF :=
  ⟨fun h => absurd (mem_TQBF.1 (mem_TQBFCNF.1 (mem_TQBFThreeCNF.1 h).1)).1 (by decide), by decide,
    mem_TQBFThreeCNF.2 ⟨mem_TQBFCNF.2 (mem_TQBF.2 ⟨by decide, by decide⟩), by decide⟩⟩

end Cslib.Complexity
