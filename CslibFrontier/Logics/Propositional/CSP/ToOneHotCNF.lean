/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import CslibFrontier.Logics.Propositional.CSP
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# One-hot CNF compilation for fixed-arity finite-domain CSPs

Given a finite-domain CSP instance `F : CSP Rel ℕ` over `Fin q` on declared variables `0, …, N - 1`,
`CSP.toOneHotCNF q N F sem` introduces `q` Boolean variables `v * q + a` (`a < q`) for each source
variable `v < N`:

* `CNF.exactlyOne` constraints enforce a unique value `a < q` for every `v < N`;
* for each constraint `(R, vs) ∈ F` and each disallowed tuple `ts : List (Fin q)` of length
  `vs.length` (`sem R ts = false`), the clause `(vs.zip ts).map (fun (v, a) => (v * q + a, false))`
  forbids that local assignment.

For fixed domain size `q ≥ 1` and arity bound `k`, the compiled formula uses `q * N` variables
(linear in `N`), clauses of width at most `max q (max k 2)`, and preserves exact solution counts
with an explicit assignment bijection (`CSP.toOneHotCNFEquiv`).

## Main definitions

* `Cslib.Logic.PL.CSP.finTuples`: all `Fin q`-valued lists of a given length.
* `Cslib.Logic.PL.Constraint.toOneHotCNF`, `Cslib.Logic.PL.Constraint.toOneHotCNFBounded`:
  per-constraint one-hot forbidden-tuple clauses and their width-guarded variant.
* `Cslib.Logic.PL.CSP.toOneHotCNF`, `Cslib.Logic.PL.CSP.toOneHotCNFBounded`: one-hot CNF
  compilation on `N * q` Boolean variables and its width-guarded variant.
* `Cslib.Logic.PL.CSP.toOneHotCNFEquiv`: explicit bijection between satisfying assignments on
  `Finset.range (N * q)` and solutions of `F` on `Finset.range N`.

## Main results

* `Cslib.Logic.PL.CSP.length_clause_toOneHotCNF_le`,
  `Cslib.Logic.PL.CSP.length_clause_toOneHotCNFBounded_le`,
  `Cslib.Logic.PL.CSP.validDeclaredInput_toOneHotCNFBounded`: clause width at most
  `max q (max k 2)` and declared-variable bounds.
* `Cslib.Logic.PL.CSP.vars_toOneHotCNF_toFinset`: exact occurring variable set `range (N * q)`.
* `Cslib.Logic.PL.CSP.eval_toOneHotCNF`: syntactic evaluation unfolding into one-hot block
  constraints on `range N` and `forbidOneHotClause` constraints.
* `Cslib.Logic.PL.CSP.eval_toOneHotCNF_iff`, `Cslib.Logic.PL.CSP.modelCountOn_toOneHotCNF`,
  `Cslib.Logic.PL.CSP.modelCount_toOneHotCNF`,
  `Cslib.Logic.PL.CSP.modelCountOn_toOneHotCNFBounded`: semantic evaluation equivalence and
  model-count preservation for `0 < q` and variables `< N`.

## References

* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel : Type*}

/-- All lists of length `r` over `Fin q`. -/
@[expose] def finTuples (q : ℕ) : ℕ → List (List (Fin q))
  | 0 => [[]]
  | r + 1 => (finTuples q r).flatMap fun ts => (List.finRange q).map fun a => a :: ts

/-- Membership in `finTuples q r` characterizes lists of length `r`. -/
@[simp]
theorem mem_finTuples {q r : ℕ} {ts : List (Fin q)} :
    ts ∈ finTuples q r ↔ ts.length = r := by
  induction r generalizing ts with
  | zero => simp [finTuples]
  | succ r ih => cases ts <;> simp [finTuples, ih]

/-- `finTuples q r` has length `q ^ r`. -/
theorem length_finTuples (q r : ℕ) : (finTuples q r).length = q ^ r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [finTuples, List.length_flatMap, ih, Nat.pow_succ', mul_comm]

/-- Clause forbidding local tuple `ts` on scope `vs` in the one-hot variable numbering. -/
@[expose] def forbidOneHotClause (q : ℕ) (vs : List ℕ) (ts : List (Fin q)) : Clause ℕ :=
  (vs.zip ts).map fun (v, a) => (v * q + a.val, false)

@[simp]
theorem length_forbidOneHotClause (q : ℕ) (vs : List ℕ) (ts : List (Fin q)) :
    (forbidOneHotClause q vs ts).length = min vs.length ts.length := by
  simp [forbidOneHotClause]

end Cslib.Logic.PL.CSP

namespace Cslib.Logic.PL.Constraint

variable {Rel : Type*}

/-- One-hot forbidden-tuple clauses for a single constraint `c` over `Fin q`. -/
@[expose] def toOneHotCNF (q : ℕ) (sem : Rel → List (Fin q) → Bool) (c : Constraint Rel ℕ) :
    CNF ℕ :=
  ((CSP.finTuples q c.scope.length).filter fun ts => !sem c.rel ts).map
    (CSP.forbidOneHotClause q c.scope)

/-- Width-guarded one-hot forbidden-tuple clauses: emits `toOneHotCNF` when `c.scope.length ≤ k`,
and `[]` otherwise. -/
@[expose] def toOneHotCNFBounded (q k : ℕ) (sem : Rel → List (Fin q) → Bool)
    (c : Constraint Rel ℕ) : CNF ℕ :=
  if c.scope.length ≤ k then toOneHotCNF q sem c else []

theorem toOneHotCNFBounded_eq_toOneHotCNF {q k : ℕ} {sem : Rel → List (Fin q) → Bool}
    {c : Constraint Rel ℕ} (hc : c.scope.length ≤ k) :
    toOneHotCNFBounded q k sem c = toOneHotCNF q sem c := by
  simp [toOneHotCNFBounded, hc]

theorem length_clause_toOneHotCNFBounded_le {q k : ℕ} {sem : Rel → List (Fin q) → Bool}
    {c : Constraint Rel ℕ} {cl : Clause ℕ} (hcl : cl ∈ toOneHotCNFBounded q k sem c) :
    cl.length ≤ k := by
  simp only [toOneHotCNFBounded, toOneHotCNF] at hcl
  split_ifs at hcl with hc
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl
    simpa using (Nat.min_le_left _ _).trans hc
  · cases hcl

end Cslib.Logic.PL.Constraint

namespace Cslib.Logic.PL.CSP

variable {Rel : Type*}

/-- **One-hot CNF compilation** of a finite-domain CSP `F : CSP Rel ℕ` over `Fin q` on
declared variables `0, …, N - 1`. Uses Boolean variables `v * q + a` (`v < N`, `a < q`). -/
@[expose] def toOneHotCNF (q N : ℕ) (F : CSP Rel ℕ) (sem : Rel → List (Fin q) → Bool) : CNF ℕ :=
  ((List.range N).flatMap fun v => CNF.exactlyOne ((List.range q).map fun a => v * q + a)) ++
    F.flatMap (Constraint.toOneHotCNF q sem)

private theorem length_clause_of_mem_exactlyOne_le {q k : ℕ} {f : ℕ → ℕ} {cl : Clause ℕ}
    (hc : cl ∈ CNF.exactlyOne ((List.range q).map f)) :
    cl.length ≤ max q (max k 2) := by
  simp only [CNF.exactlyOne, CNF.atLeastOne, CNF.atMostOne, List.mem_append, List.mem_singleton,
    List.mem_flatMap, List.mem_map] at hc
  grind

/-- When all variables of `F` are `< N`, every variable of `toOneHotCNF q N F sem` is `< N * q`. -/
theorem vars_toOneHotCNF_subset_range {q N : ℕ} {F : CSP Rel ℕ}
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N) {x : ℕ}
    (hx : x ∈ (toOneHotCNF q N F sem).vars) : x < N * q := by
  simp only [toOneHotCNF, Constraint.toOneHotCNF, CNF.vars, List.flatten_append, List.map_append,
    List.mem_append, List.mem_map, List.mem_flatten, List.mem_flatMap, List.mem_filter,
    List.mem_range] at hx
  rcases hx with ⟨⟨x, _⟩, ⟨_, ⟨v, hv, hc⟩, hl⟩, rfl⟩ | ⟨⟨x, _⟩, ⟨_, ⟨d, hd, _, -, rfl⟩, hl⟩, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (CNF.fst_mem_of_mem_exactlyOne hc hl)
    exact (Nat.add_lt_add_left (List.mem_range.mp ha) _).trans_le
      (Nat.succ_mul v q ▸ Nat.mul_le_mul_right q hv)
  · obtain ⟨⟨v, a⟩, hva, h⟩ := List.mem_map.mp hl
    have hv := hvars v (List.mem_flatMap.mpr ⟨d, hd, (List.of_mem_zip hva).1⟩)
    rw [← congrArg Prod.fst h]
    exact (Nat.add_lt_add_left a.isLt _).trans_le (Nat.succ_mul v q ▸ Nat.mul_le_mul_right q hv)

/-- When all variables of `F` are `< N`, the occurring variables of `toOneHotCNF` are
precisely `Finset.range (N * q)`. -/
@[simp]
theorem vars_toOneHotCNF_toFinset {q N : ℕ} {F : CSP Rel ℕ}
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N) :
    (toOneHotCNF q N F sem).vars.toFinset = Finset.range (N * q) := by
  ext x
  rw [List.mem_toFinset, Finset.mem_range]
  refine ⟨vars_toOneHotCNF_subset_range sem hvars, fun hx => ?_⟩
  have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hx)
  rw [← Nat.div_add_mod' x q]
  simp only [toOneHotCNF, CNF.vars, CNF.exactlyOne, CNF.atLeastOne, List.flatten_append,
    List.map_append, List.mem_append, List.mem_map, List.mem_flatten, List.mem_flatMap,
    List.mem_range, List.mem_singleton]
  exact Or.inl ⟨(_, true), ⟨_, ⟨x / q, (Nat.div_lt_iff_lt_mul hq).mpr hx, Or.inl rfl⟩,
    by simp [Nat.mod_lt x hq]⟩, rfl⟩

/-- Evaluation of `forbidOneHotClause`: when `σ` encodes `τ : ℕ → Fin q` via one-hot bits on
`v * q + a`, `forbidOneHotClause q vs ts` fails iff `vs.map τ = ts`. -/
private theorem eval_forbidOneHotClause_eq_false_iff {q : ℕ} :
    ∀ (vs : List ℕ) (ts : List (Fin q)) (_ : ts.length = vs.length) (σ : ℕ → Bool) (τ : ℕ → Fin q),
      (∀ v ∈ vs, ∀ a : Fin q, σ (v * q + a.val) = decide (τ v = a)) →
      ((forbidOneHotClause q vs ts).eval σ = false ↔ vs.map τ = ts)
  | [], [], _, _, _, _ => by simp [forbidOneHotClause]
  | [], _ :: _, hlen, _, _, _ | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | v :: vs, a :: ts, hlen, σ, τ, hrep => by
    simp only [forbidOneHotClause, List.zip_cons_cons, List.map_cons, Clause.eval_cons,
      Bool.or_eq_false_iff, Literal.eval, hrep v List.mem_cons_self a, beq_eq_false_iff_ne,
      ne_eq, Bool.not_eq_false, decide_eq_true_eq, List.cons.injEq]
    exact and_congr_right fun _ =>
      eval_forbidOneHotClause_eq_false_iff vs ts (Nat.succ.inj hlen) σ τ
        fun u hu => hrep u (List.mem_cons_of_mem _ hu)

/-- **Syntactic evaluation unfolding of `toOneHotCNF`**: `σ` satisfies `toOneHotCNF q N F sem` iff
every `v < N` has a unique true one-hot bit `a < q` and, for every `c ∈ F` and tuple
`ts : List (Fin q)` with `ts.length = c.scope.length` and `sem c.rel ts = false`, `σ` satisfies
`forbidOneHotClause q c.scope ts`. See `eval_toOneHotCNF_iff` and `toOneHotCNFEquiv` for the
semantic equivalence with `F.eval` under `0 < q` and `∀ v ∈ F.vars, v < N`. -/
theorem eval_toOneHotCNF {q N : ℕ} {F : CSP Rel ℕ} (sem : Rel → List (Fin q) → Bool)
    (σ : ℕ → Bool) :
    (toOneHotCNF q N F sem).eval σ = true ↔
      (∀ v < N, (∃ a < q, σ (v * q + a) = true) ∧
        ∀ a₁ < q, ∀ a₂ < q, σ (v * q + a₁) = true → σ (v * q + a₂) = true → a₁ = a₂) ∧
      (∀ c ∈ F, ∀ ts : List (Fin q), ts.length = c.scope.length → sem c.rel ts = false →
        (forbidOneHotClause q c.scope ts).eval σ = true) := by
  rw [toOneHotCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_flatMap_eq_true_iff]
  refine and_congr ?_ (by simp [Constraint.toOneHotCNF, CNF.eval_map_eq_true_iff, and_imp])
  simp only [List.mem_range, CNF.eval_exactlyOne, List.mem_map]
  refine forall₂_congr fun v _ => ⟨?_, ?_⟩
  · rintro ⟨⟨_, ⟨a, ha, rfl⟩, hsa⟩, huniq⟩
    exact ⟨⟨a, ha, hsa⟩, fun a₁ ha₁ a₂ ha₂ h1 h2 =>
      (Nat.mul_add_inj_right ha₁ ha₂ (huniq _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ h1 h2)).2⟩
  · rintro ⟨⟨a, ha, hsa⟩, huniq⟩
    exact ⟨⟨_, ⟨a, ha, rfl⟩, hsa⟩, by grind⟩

/-- **Semantic evaluation equivalence of `toOneHotCNF`**: when `0 < q` and all variables of `F`
are `< N`, `σ` satisfies `toOneHotCNF q N F sem` iff there is a `Fin q`-valued assignment `τ`
satisfying `F` such that on `v < N`, `σ (v * q + a.val)` holds iff `τ v = a`. -/
theorem eval_toOneHotCNF_iff {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N) (σ : ℕ → Bool) :
    (toOneHotCNF q N F sem).eval σ = true ↔
      ∃ τ : ℕ → Fin q, F.eval sem τ = true ∧
        ∀ v < N, ∀ a : Fin q, σ (v * q + a.val) = decide (τ v = a) := by
  rw [eval_toOneHotCNF]
  constructor
  · rintro ⟨hblk, hcls⟩
    let τ : ℕ → Fin q := fun v =>
      if hv : v < N then ⟨(hblk v hv).1.choose, (hblk v hv).1.choose_spec.1⟩ else ⟨0, hq⟩
    have hrep : ∀ v < N, ∀ a : Fin q, σ (v * q + a.val) = decide (τ v = a) := fun v hv a => by
      have hspec := (hblk v hv).1.choose_spec
      simp only [τ, hv, ↓reduceDIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Fin.ext_iff]
      exact ⟨fun ha => ((hblk v hv).2 a.val a.isLt _ hspec.1 ha hspec.2).symm,
        fun heq => heq ▸ hspec.2⟩
    refine ⟨τ, List.all_eq_true.mpr fun c hc => by_contra fun hcs => ?_, hrep⟩
    have hcl := hcls c hc (c.scope.map τ) (List.length_map _) (Bool.eq_false_iff.mpr hcs)
    simpa [hcl] using (eval_forbidOneHotClause_eq_false_iff c.scope (c.scope.map τ)
      (List.length_map _) σ τ fun v hv =>
        hrep v (hvars v (List.mem_flatMap.mpr ⟨c, hc, hv⟩))).mpr rfl
  · rintro ⟨τ, hτ, hrep⟩
    refine ⟨fun v hv => ⟨⟨(τ v).val, (τ v).isLt, by simpa using hrep v hv (τ v)⟩,
        fun a₁ ha₁ a₂ ha₂ h1 h2 => by
          grind [hrep v hv ⟨a₁, ha₁⟩, hrep v hv ⟨a₂, ha₂⟩, Fin.ext_iff]⟩,
      fun c hc ts hlen hfalse => by_contra fun hcs => ?_⟩
    have hf := (eval_forbidOneHotClause_eq_false_iff c.scope ts hlen σ τ fun v hv =>
      hrep v (hvars v (List.mem_flatMap.mpr ⟨c, hc, hv⟩))).mp (Bool.eq_false_iff.mpr hcs)
    simpa [Constraint.eval, hf, hfalse] using List.all_eq_true.mp hτ c hc

private theorem oneHotEncode_rep {q N : ℕ} (hq : 0 < q) (τExt : ℕ → Fin q)
    {v : ℕ} (hv : v < N) (a : Fin q) :
    (if _ : v * q + a.val ∈ Finset.range (N * q) then
      decide ((v * q + a.val) % q = (τExt ((v * q + a.val) / q)).val) else false) =
      decide (τExt v = a) := by
  have hlt : v * q + a.val < N * q :=
    (Nat.div_lt_iff_lt_mul hq).mp ((Nat.mul_add_div_fin v a).trans_lt hv)
  simp [Finset.mem_range.mpr hlt, Nat.mul_add_div_fin v a, Nat.mul_add_mod_of_lt a.isLt,
    Fin.ext_iff, eq_comm]

private theorem eval_toOneHotEncode {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N)
    (τ : Finset.range N → Fin q)
    (hτ : F.eval sem (fun v => if hv : v ∈ Finset.range N then τ ⟨v, hv⟩ else ⟨0, hq⟩) = true) :
    let τExt (v : ℕ) : Fin q := if hv : v ∈ Finset.range N then τ ⟨v, hv⟩ else ⟨0, hq⟩
    (toOneHotCNF q N F sem).eval
      (fun x => if _ : x ∈ Finset.range (N * q) then
        decide (x % q = (τExt (x / q)).val) else false) = true :=
  (eval_toOneHotCNF_iff hq F sem hvars _).mpr
    ⟨_, hτ, fun _ hv a =>
      oneHotEncode_rep hq (fun v => if hv : v ∈ Finset.range N then τ ⟨v, hv⟩ else ⟨0, hq⟩) hv a⟩

private noncomputable abbrev toOneHotCNFInvFun {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N)
    (σ : {σ : Finset.range (N * q) → Bool //
      (toOneHotCNF q N F sem).eval
        (fun x => if hx : x ∈ Finset.range (N * q) then σ ⟨x, hx⟩ else false) = true})
    (v : Finset.range N) : Fin q :=
  ((eval_toOneHotCNF_iff hq F sem hvars _).mp σ.property).choose v.val

private theorem toOneHotCNFEquiv_invFun_prop {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N)
    (σ : {σ : Finset.range (N * q) → Bool //
      (toOneHotCNF q N F sem).eval
        (fun x => if hx : x ∈ Finset.range (N * q) then σ ⟨x, hx⟩ else false) = true}) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    F.eval sem (fun v => if hv : v ∈ Finset.range N then toOneHotCNFInvFun hq F sem hvars σ ⟨v, hv⟩
      else default) = true :=
  (eval_congr fun v hv => by simp [Finset.mem_range.mpr (hvars v hv), toOneHotCNFInvFun]).trans
    ((eval_toOneHotCNF_iff hq F sem hvars _).mp σ.property).choose_spec.1

private theorem toOneHotCNFEquiv_left_inv {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N)
    (τ : letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
      {τ : Finset.range N → Fin q //
        F.eval sem (fun v => if hv : v ∈ Finset.range N then τ ⟨v, hv⟩ else default) = true}) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    let τExt (v : ℕ) : Fin q := if hv : v ∈ Finset.range N then τ.val ⟨v, hv⟩ else default
    toOneHotCNFInvFun hq F sem hvars
        ⟨fun x => decide (x.val % q = (τExt (x.val / q)).val),
          eval_toOneHotEncode hq F sem hvars τ.val τ.property⟩ = τ.val := by
  let : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  funext v
  simpa [v.property, toOneHotCNFInvFun] using
    (((eval_toOneHotCNF_iff hq F sem hvars _).mp
      (eval_toOneHotEncode hq F sem hvars τ.val τ.property)).choose_spec.2
      v.val (Finset.mem_range.mp v.property) (τ.val v)).symm.trans
      (oneHotEncode_rep hq (fun u => if hu : u ∈ Finset.range N then τ.val ⟨u, hu⟩ else ⟨0, hq⟩)
        (Finset.mem_range.mp v.property) (τ.val v))

private theorem toOneHotCNFEquiv_right_inv {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N)
    (σ : {σ : Finset.range (N * q) → Bool //
      (toOneHotCNF q N F sem).eval
        (fun x => if hx : x ∈ Finset.range (N * q) then σ ⟨x, hx⟩ else false) = true}) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    let τExt (v : ℕ) : Fin q :=
      if hv : v ∈ Finset.range N then toOneHotCNFInvFun hq F sem hvars σ ⟨v, hv⟩ else default
    (fun x : Finset.range (N * q) => decide (x.val % q = (τExt (x.val / q)).val)) = σ.val := by
  let : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  funext x
  have hvN : x.val / q < N := (Nat.div_lt_iff_lt_mul hq).mpr (Finset.mem_range.mp x.property)
  have hrep := ((eval_toOneHotCNF_iff hq F sem hvars _).mp σ.property).choose_spec.2
    (x.val / q) hvN ⟨x.val % q, Nat.mod_lt x.val hq⟩
  simpa [Nat.div_add_mod' x.val q, x.property, Finset.mem_range.mpr hvN,
    toOneHotCNFInvFun, Fin.ext_iff, eq_comm] using hrep.symm

/-- **Explicit assignment bijection for `toOneHotCNF`**: when `0 < q` and all variables of `F`
are `< N`, declared solutions of `F` on `Finset.range N` biject with satisfying assignments of
`toOneHotCNF q N F sem` on `Finset.range (N * q)`. -/
noncomputable def toOneHotCNFEquiv {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    {τ : Finset.range N → Fin q //
      F.eval sem (fun v => if hv : v ∈ Finset.range N then τ ⟨v, hv⟩ else default) = true} ≃
      {σ : Finset.range (N * q) → Bool //
        (toOneHotCNF q N F sem).eval
          (fun x => if hx : x ∈ Finset.range (N * q) then σ ⟨x, hx⟩ else false) = true} where
  toFun τ :=
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    let τExt (v : ℕ) : Fin q := if hv : v ∈ Finset.range N then τ.val ⟨v, hv⟩ else default
    ⟨fun x => decide (x.val % q = (τExt (x.val / q)).val),
      eval_toOneHotEncode hq F sem hvars τ.val τ.property⟩
  invFun σ := ⟨toOneHotCNFInvFun hq F sem hvars σ, toOneHotCNFEquiv_invFun_prop hq F sem hvars σ⟩
  left_inv τ := Subtype.ext (toOneHotCNFEquiv_left_inv hq F sem hvars τ)
  right_inv σ := Subtype.ext (toOneHotCNFEquiv_right_inv hq F sem hvars σ)

/-- **`toOneHotCNF` preserves exact declared-variable model counts.** -/
theorem modelCountOn_toOneHotCNF {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    (toOneHotCNF q N F sem).modelCountOn (Finset.range (N * q)) =
      F.modelCountOn sem (Finset.range N) := by
  classical
  let : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  simpa [CNF.modelCountOn, modelCountOn, Fintype.card_subtype] using
    (Fintype.card_congr (toOneHotCNFEquiv hq F sem hvars)).symm

/-- **`toOneHotCNF` preserves exact occurring-variable model counts when all `v < N` appear**. -/
theorem modelCount_toOneHotCNF {q N : ℕ} (hq : 0 < q) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) (hvars : ∀ v ∈ F.vars, v < N) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    (toOneHotCNF q N F sem).modelCount = F.modelCountOn sem (Finset.range N) := by
  let : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  rw [← CNF.modelCountOn_vars, vars_toOneHotCNF_toFinset sem hvars,
    modelCountOn_toOneHotCNF hq F sem hvars]

/-! ### Width-guarded and declared-variable one-hot CNF compilation -/

/-- Width-guarded one-hot CNF compilation of a finite-domain CSP `F : CSP Rel ℕ` over `Fin q` on
declared variables `0, …, N - 1`. -/
@[expose] def toOneHotCNFBounded (q k N : ℕ) (F : CSP Rel ℕ)
    (sem : Rel → List (Fin q) → Bool) : CNF ℕ :=
  ((List.range N).flatMap fun v => CNF.exactlyOne ((List.range q).map fun a => v * q + a)) ++
    F.flatMap (Constraint.toOneHotCNFBounded q k sem)

theorem toOneHotCNFBounded_eq_toOneHotCNF {q k N : ℕ} {F : CSP Rel ℕ}
    (sem : Rel → List (Fin q) → Bool) (hF : ∀ c ∈ F, c.scope.length ≤ k) :
    toOneHotCNFBounded q k N F sem = toOneHotCNF q N F sem :=
  congrArg _ (List.flatMap_congr fun c hc => Constraint.toOneHotCNFBounded_eq_toOneHotCNF (hF c hc))

theorem length_clause_toOneHotCNFBounded_le {q k N : ℕ} {F : CSP Rel ℕ}
    {sem : Rel → List (Fin q) → Bool} {cl : Clause ℕ}
    (hcl : cl ∈ toOneHotCNFBounded q k N F sem) :
    cl.length ≤ max q (max k 2) := by
  simp only [toOneHotCNFBounded, List.mem_append, List.mem_flatMap] at hcl
  rcases hcl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩
  · exact length_clause_of_mem_exactlyOne_le hc
  · have := Constraint.length_clause_toOneHotCNFBounded_le hc
    omega

/-- If every constraint scope has length at most `k`, every clause of `toOneHotCNF q N F sem`
has width at most `max q (max k 2)`. -/
theorem length_clause_toOneHotCNF_le {q N k : ℕ} {F : CSP Rel ℕ}
    (sem : Rel → List (Fin q) → Bool) (hF : ∀ c ∈ F, c.scope.length ≤ k)
    {cl : Clause ℕ} (hcl : cl ∈ toOneHotCNF q N F sem) :
    cl.length ≤ max q (max k 2) :=
  length_clause_toOneHotCNFBounded_le (toOneHotCNFBounded_eq_toOneHotCNF sem hF ▸ hcl)

theorem validDeclaredInput_toOneHotCNFBounded {q k N : ℕ} {F : CSP Rel ℕ}
    (sem : Rel → List (Fin q) → Bool) (hv : validDeclaredCSP k N F = true) :
    CNF.validDeclaredInput (max q (max k 2)) (N * q) (toOneHotCNFBounded q k N F sem) = true := by
  obtain ⟨hw, hsub⟩ := validDeclaredCSP_eq_true_iff.mp hv
  rw [toOneHotCNFBounded_eq_toOneHotCNF sem hw, CNF.validDeclaredInput_eq_true_iff,
    vars_toOneHotCNF_toFinset sem fun _ h => Finset.mem_range.mp (hsub (List.mem_toFinset.mpr h))]
  exact ⟨fun _ => length_clause_toOneHotCNF_le sem hw, Finset.Subset.rfl⟩

theorem modelCountOn_toOneHotCNFBounded {q k N : ℕ} (hq : 0 < q) {F : CSP Rel ℕ}
    (sem : Rel → List (Fin q) → Bool) (hv : validDeclaredCSP k N F = true) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    (toOneHotCNFBounded q k N F sem).modelCountOn (Finset.range (N * q)) =
      F.modelCountOn sem (Finset.range N) := by
  let : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨hw, hsub⟩ := validDeclaredCSP_eq_true_iff.mp hv
  rw [toOneHotCNFBounded_eq_toOneHotCNF sem hw]
  exact modelCountOn_toOneHotCNF hq F sem fun _ h =>
    Finset.mem_range.mp (hsub (List.mem_toFinset.mpr h))

end Cslib.Logic.PL.CSP
