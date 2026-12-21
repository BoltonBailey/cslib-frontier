/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Logics.Propositional.CSP
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Forbidden-pattern compilation from Boolean CSPs to CNF

Every Boolean constraint `⟨R, vs⟩ : Constraint Rel V` of scope length `r = vs.length ≤ k` has at
most `2 ^ r ≤ 2 ^ k` forbidden local assignments `w ∈ BitString.enumList r` with `sem R w = false`.
Emitting one width-`r` clause `Constraint.forbidClause vs w` per forbidden assignment translates a
Boolean CSP instance `F : CSP Rel V` into an equivalent `k`-CNF formula `F.toCNF sem` on a subset
of the same variables, with no auxiliary variables and therefore multiplicative factor `1` on
satisfying assignments:
* `(F.toCNF sem).eval σ = F.eval sem σ` for every assignment `σ : V → Bool`;
* `(F.toCNF sem).modelCountOn S = F.modelCountOn sem S` for every declared variable set `S`;
* `(F.toCNF sem).length ≤ 2 ^ k * F.length` and every generated clause has width `≤ k`.

## Main definitions

* `Cslib.Logic.PL.Constraint.forbidClause`: the clause forbidding a local bit pattern on a scope.
* `Cslib.Logic.PL.Constraint.toCNF`, `Cslib.Logic.PL.Constraint.toCNFBounded`: compile a Boolean
  constraint to CNF by forbidding falsifying patterns.
* `Cslib.Logic.PL.CSP.toCNF`, `Cslib.Logic.PL.CSP.toCNFBounded`: compile a Boolean CSP instance to
  CNF.

## Main results

* `Cslib.Logic.PL.Constraint.eval_forbidClause`, `Cslib.Logic.PL.Constraint.eval_toCNF`,
  `Cslib.Logic.PL.CSP.eval_toCNF`: exact evaluation equivalence of the compiled CNF formula.
* `Cslib.Logic.PL.CSP.satisfiable_toCNF`, `Cslib.Logic.PL.CSP.modelCountOn_toCNF`: satisfiability
  and declared-variable model counts are preserved with multiplicity `1`.
* `Cslib.Logic.PL.CSP.length_clause_mem_toCNFBounded`,
  `Cslib.Logic.PL.CSP.validDeclaredInput_toCNFBounded`: clause-width and declared-variable bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix C (p. 52).
-/

@[expose] public section

namespace Cslib.Logic.PL

namespace Constraint

variable {Rel V W : Type*}

/-- The clause on scope `vs` forbidding the local bit pattern `w` by negating each bit of `w`. -/
def forbidClause (vs : List V) (w : List Bool) : Clause V :=
  (vs.zip w).map fun p => (p.1, !p.2)

/-- Consing a variable and a bit prepends the negated literal to `forbidClause`. -/
@[simp]
theorem forbidClause_cons (v : V) (vs : List V) (b : Bool) (w : List Bool) :
    forbidClause (v :: vs) (b :: w) = (v, !b) :: forbidClause vs w :=
  rfl

/-- The length of `forbidClause vs w` is `min vs.length w.length`. -/
@[simp]
theorem length_forbidClause (vs : List V) (w : List Bool) :
    (forbidClause vs w).length = min vs.length w.length := by
  simp [forbidClause]

/-- `forbidClause vs w` has at most `vs.length` literals. -/
theorem length_forbidClause_le (vs : List V) (w : List Bool) :
    (forbidClause vs w).length ≤ vs.length := by
  simp [forbidClause]

/-- Every variable in `forbidClause vs w` belongs to `vs`. -/
theorem mem_vars_forbidClause {vs : List V} {w : List Bool} {l : Literal V}
    (hl : l ∈ forbidClause vs w) : l.1 ∈ vs := by
  rcases List.mem_map.mp hl with ⟨⟨_, _⟩, hmem, rfl⟩
  exact (List.of_mem_zip hmem).1

/-- Relabeling `forbidClause vs w` maps `f` over the scope `vs`. -/
theorem relabel_forbidClause (f : V → W) (vs : List V) (w : List Bool) :
    (forbidClause vs w).relabel f = forbidClause (vs.map f) w := by
  simp [forbidClause, Clause.relabel, List.zip_map_left, Function.comp_def]

/-- `forbidClause vs w` evaluates to `false` under `σ` if and only if `vs.map σ = w` (even when
`vs` contains repeated variables). -/
theorem eval_forbidClause (vs : List V) {w : List Bool} (hw : w.length = vs.length)
    (σ : V → Bool) :
    (forbidClause vs w).eval σ = !(vs.map σ == w) := by
  match vs, w, hw with
  | [], [], _ => rfl
  | v :: vs, b :: w, hw =>
    rw [forbidClause_cons, Clause.eval_cons, eval_forbidClause vs (Nat.succ.inj hw) σ]
    cases σ v <;> cases b <;> simp [Literal.eval]

/-- Compile a Boolean constraint `c = ⟨R, vs⟩` to a CNF formula by emitting `forbidClause vs w` for
every forbidden local assignment `w ∈ BitString.enumList vs.length` with `sem R w = false`. -/
def toCNF (sem : Rel → List Bool → Bool) (c : Constraint Rel V) : CNF V :=
  ((BitString.enumList c.scope.length).filter fun w => !sem c.rel w).map (forbidClause c.scope)

/-- Width-guarded compilation: emits `toCNF sem c` when `c.scope.length ≤ k` and `[]` otherwise. -/
def toCNFBounded (k : ℕ) (sem : Rel → List Bool → Bool) (c : Constraint Rel V) : CNF V :=
  if c.scope.length ≤ k then toCNF sem c else []

/-- When `c.scope.length ≤ k`, `toCNFBounded k sem c` agrees with `toCNF sem c`. -/
theorem toCNFBounded_eq_toCNF {k : ℕ} {sem : Rel → List Bool → Bool} {c : Constraint Rel V}
    (hc : c.scope.length ≤ k) :
    toCNFBounded k sem c = toCNF sem c := by
  simp [toCNFBounded, hc]

/-- Every clause in `c.toCNF sem` has length at most `c.scope.length`. -/
theorem length_clause_mem_toCNF {sem : Rel → List Bool → Bool} {c : Constraint Rel V}
    {cl : Clause V} (hcl : cl ∈ toCNF sem c) :
    cl.length ≤ c.scope.length := by
  rcases List.mem_map.mp hcl with ⟨w, _, rfl⟩
  exact length_forbidClause_le c.scope w

/-- Every clause in `c.toCNFBounded k sem` has length at most `k`. -/
theorem length_clause_mem_toCNFBounded {k : ℕ} {sem : Rel → List Bool → Bool}
    {c : Constraint Rel V} {cl : Clause V} (hcl : cl ∈ toCNFBounded k sem c) :
    cl.length ≤ k := by
  by_cases hc : c.scope.length ≤ k
  · exact (length_clause_mem_toCNF (by simpa [toCNFBounded, hc] using hcl)).trans hc
  · simp [toCNFBounded, hc] at hcl

/-- `c.toCNF sem` contains at most `2 ^ c.scope.length` clauses. -/
theorem length_toCNF_le (sem : Rel → List Bool → Bool) (c : Constraint Rel V) :
    (toCNF sem c).length ≤ 2 ^ c.scope.length := by
  simpa [toCNF] using (List.length_filter_le _ _).trans_eq (BitString.length_enumList _)

/-- Every variable occurring in `c.toCNF sem` belongs to the constraint scope `c.scope`. -/
theorem mem_vars_toCNF {sem : Rel → List Bool → Bool} {c : Constraint Rel V} {v : V}
    (hv : v ∈ (toCNF sem c).vars) : v ∈ c.scope := by
  simp only [CNF.vars, toCNF, List.mem_map, List.mem_flatten] at hv
  rcases hv with ⟨_, ⟨_, ⟨_, _, rfl⟩, hl⟩, rfl⟩
  exact mem_vars_forbidClause hl

/-- Every variable occurring in `c.toCNFBounded k sem` belongs to the constraint scope `c.scope`. -/
theorem mem_vars_toCNFBounded {k : ℕ} {sem : Rel → List Bool → Bool} {c : Constraint Rel V}
    {v : V} (hv : v ∈ (toCNFBounded k sem c).vars) : v ∈ c.scope := by
  grind [toCNFBounded, CNF.vars, mem_vars_toCNF]

/-- Relabeling commutes with `Constraint.toCNF`. -/
theorem relabel_toCNF (sem : Rel → List Bool → Bool) (f : V → W) (c : Constraint Rel V) :
    (toCNF sem c).relabel f = toCNF sem (relabel f c) := by
  simp [toCNF, relabel, CNF.relabel, Function.comp_def, relabel_forbidClause]

/-- Relabeling commutes with `Constraint.toCNFBounded`. -/
theorem relabel_toCNFBounded (k : ℕ) (sem : Rel → List Bool → Bool) (f : V → W)
    (c : Constraint Rel V) :
    (toCNFBounded k sem c).relabel f = toCNFBounded k sem (relabel f c) := by
  grind [toCNFBounded, relabel, CNF.relabel, relabel_toCNF]

/-- The forbidden-assignment CNF compilation of a constraint has the exact same truth value under
every assignment `σ : V → Bool` as the constraint itself. -/
@[simp]
theorem eval_toCNF (sem : Rel → List Bool → Bool) (c : Constraint Rel V) (σ : V → Bool) :
    (toCNF sem c).eval σ = eval sem σ c := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
  simp only [toCNF, List.mem_map, List.mem_filter, BitString.mem_enumList, Bool.not_eq_true']
  refine ⟨fun h => by_contra fun hf => ?_, ?_⟩
  · simpa [eval_forbidClause c.scope (List.length_map σ) σ] using
      h _ ⟨c.scope.map σ, ⟨List.length_map σ, Bool.eq_false_iff.mpr hf⟩, rfl⟩
  · rintro h _ ⟨w, ⟨hw, hsem⟩, rfl⟩
    simp only [eval_forbidClause c.scope hw σ, Bool.not_eq_true', beq_eq_false_iff_ne]
    rintro rfl
    simp [eval, hsem] at h

end Constraint

namespace CSP

variable {Rel V W : Type*}

/-- Compile a Boolean CSP instance `F` to a CNF formula by concatenating the forbidden-assignment
clauses of each constraint. -/
def toCNF (sem : Rel → List Bool → Bool) (F : CSP Rel V) : CNF V :=
  F.flatMap (Constraint.toCNF sem)

/-- Width-guarded compilation of `F` to a `k`-CNF formula. -/
def toCNFBounded (k : ℕ) (sem : Rel → List Bool → Bool) (F : CSP Rel V) : CNF V :=
  F.flatMap (Constraint.toCNFBounded k sem)

/-- When all constraint scopes in `F` have length `≤ k`, `F.toCNFBounded k sem = F.toCNF sem`. -/
theorem toCNFBounded_eq_toCNF {k : ℕ} {sem : Rel → List Bool → Bool} {F : CSP Rel V}
    (hF : ∀ c ∈ F, c.scope.length ≤ k) :
    F.toCNFBounded k sem = F.toCNF sem :=
  List.flatMap_congr fun c hc => Constraint.toCNFBounded_eq_toCNF (hF c hc)

/-- Every clause in `F.toCNFBounded k sem` has length at most `k`. -/
theorem length_clause_mem_toCNFBounded {k : ℕ} {sem : Rel → List Bool → Bool} {F : CSP Rel V}
    {cl : Clause V} (hcl : cl ∈ F.toCNFBounded k sem) :
    cl.length ≤ k := by
  rcases List.mem_flatMap.mp hcl with ⟨_, _, hcl'⟩
  exact Constraint.length_clause_mem_toCNFBounded hcl'

/-- When all constraint scopes in `F` have length `≤ k`, every clause in `F.toCNF sem` has length
at most `k`. -/
theorem length_clause_mem_toCNF {k : ℕ} {sem : Rel → List Bool → Bool} {F : CSP Rel V}
    (hF : ∀ c ∈ F, c.scope.length ≤ k) {cl : Clause V} (hcl : cl ∈ F.toCNF sem) :
    cl.length ≤ k :=
  length_clause_mem_toCNFBounded (toCNFBounded_eq_toCNF hF ▸ hcl)

/-- When all constraint scopes in `F` have length `≤ k`, `F.toCNF sem` has at most
`2 ^ k * F.length` clauses. -/
theorem length_toCNF_le {k : ℕ} (sem : Rel → List Bool → Bool) {F : CSP Rel V}
    (hF : ∀ c ∈ F, c.scope.length ≤ k) :
    (F.toCNF sem).length ≤ 2 ^ k * F.length := by
  simpa only [toCNF, Nat.mul_comm] using List.length_flatMap_le fun c hc =>
    (Constraint.length_toCNF_le sem c).trans (Nat.pow_le_pow_right two_pos (hF c hc))

/-- Every variable occurring in `F.toCNF sem` occurs in `F.vars`. -/
theorem mem_vars_toCNF {sem : Rel → List Bool → Bool} {F : CSP Rel V} {v : V}
    (hv : v ∈ (F.toCNF sem).vars) : v ∈ F.vars := by
  simp only [toCNF, CNF.vars, List.mem_map, List.mem_flatten, List.mem_flatMap] at hv
  rcases hv with ⟨l, ⟨cl, ⟨c, hc, hcl⟩, hl⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨c, hc, Constraint.mem_vars_toCNF (sem := sem)
    (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨cl, hcl, hl⟩, rfl⟩)⟩

/-- Every variable occurring in `F.toCNFBounded k sem` occurs in `F.vars`. -/
theorem mem_vars_toCNFBounded {k : ℕ} {sem : Rel → List Bool → Bool} {F : CSP Rel V} {v : V}
    (hv : v ∈ (F.toCNFBounded k sem).vars) : v ∈ F.vars := by
  simp only [toCNFBounded, CNF.vars, List.mem_map, List.mem_flatten, List.mem_flatMap] at hv
  rcases hv with ⟨l, ⟨cl, ⟨c, hc, hcl⟩, hl⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨c, hc, Constraint.mem_vars_toCNFBounded (k := k) (sem := sem)
    (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨cl, hcl, hl⟩, rfl⟩)⟩

/-- Relabeling commutes with `CSP.toCNF`. -/
theorem relabel_toCNF (sem : Rel → List Bool → Bool) (f : V → W) (F : CSP Rel V) :
    (F.toCNF sem).relabel f = (F.relabel f).toCNF sem := by
  simpa [toCNF, relabel, CNF.relabel, List.map_flatMap, List.flatMap_map] using
    List.flatMap_congr fun c _ => Constraint.relabel_toCNF sem f c

/-- Relabeling commutes with `CSP.toCNFBounded`. -/
theorem relabel_toCNFBounded (k : ℕ) (sem : Rel → List Bool → Bool) (f : V → W) (F : CSP Rel V) :
    (F.toCNFBounded k sem).relabel f = (F.relabel f).toCNFBounded k sem := by
  simpa [toCNFBounded, relabel, CNF.relabel, List.map_flatMap, List.flatMap_map] using
    List.flatMap_congr fun c _ => Constraint.relabel_toCNFBounded k sem f c

/-- The compiled CNF formula `F.toCNF sem` evaluates identically to `F` under every assignment. -/
@[simp]
theorem eval_toCNF (sem : Rel → List Bool → Bool) (F : CSP Rel V) (σ : V → Bool) :
    (F.toCNF sem).eval σ = F.eval sem σ := by
  rw [Bool.eq_iff_iff]
  simp [toCNF, CNF.eval_flatMap_eq_true_iff, eval]

/-- `F.toCNF sem` is satisfiable if and only if `F` is satisfiable under `sem`. -/
@[simp]
theorem satisfiable_toCNF (sem : Rel → List Bool → Bool) (F : CSP Rel V) :
    (F.toCNF sem).Satisfiable ↔ F.Satisfiable sem := by
  simp [CNF.Satisfiable, Satisfiable]

variable [DecidableEq V]

/-- The bounded-width compilation cannot increase the number of occurring variables. -/
theorem numVars_toCNFBounded_le (k : ℕ) (sem : Rel → List Bool → Bool) (F : CSP Rel V) :
    (F.toCNFBounded k sem).numVars ≤ F.numVars :=
  Finset.card_le_card fun _ hv =>
    List.mem_toFinset.mpr (mem_vars_toCNFBounded (List.mem_toFinset.mp hv))

/-- Forbidden-assignment CNF compilation preserves declared-variable model counts on every finite
variable set `declared` with multiplicity `1` (no auxiliary variables). -/
@[simp]
theorem modelCountOn_toCNF (sem : Rel → List Bool → Bool) (F : CSP Rel V) (declared : Finset V) :
    (F.toCNF sem).modelCountOn declared = F.modelCountOn sem declared := by
  simp [CNF.modelCountOn, modelCountOn, show (default : Bool) = false from rfl]

/-- If `F` passes `validDeclaredCSP k N`, then `F.toCNFBounded k sem` passes
`CNF.validDeclaredInput k N`. -/
theorem validDeclaredInput_toCNFBounded {k N : ℕ} (sem : Rel → List Bool → Bool) {F : CSP Rel ℕ}
    (hv : validDeclaredCSP k N F = true) :
    CNF.validDeclaredInput k N (F.toCNFBounded k sem) = true :=
  CNF.validDeclaredInput_eq_true_iff.mpr ⟨fun _ => length_clause_mem_toCNFBounded, fun _ hv' =>
    (validDeclaredCSP_eq_true_iff.mp hv).2
      (List.mem_toFinset.mpr (mem_vars_toCNFBounded (List.mem_toFinset.mp hv')))⟩

end CSP

end Cslib.Logic.PL
