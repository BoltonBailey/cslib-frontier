/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Knapsack
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
import Mathlib.Algebra.BigOperators.Fin

/-!
# The certified knapsack's proof is accepted

The proof that `Cslib.Logic.PL.VeriPB.Knapsack.certify` writes is accepted by the checker on
every instance (`Cslib.Logic.PL.VeriPB.Knapsack.checkRed_certify`), so its answer is always the
optimum (`Cslib.Logic.PL.VeriPB.Knapsack.isGreatest_certify`), with no per-run check left.

The proof logs the selection of `Cslib.Algorithms.Lean.Knapsack.profitDP`, which fits
(`Cslib.Algorithms.Lean.Knapsack.sum_map_profitDP_le`), with `soli`; the shared state-graph
emitter of `CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackDP`, with dominance merging
and pruning, then runs from the state after the solution (`Cslib.Logic.PL.VeriPB.Knapsack.Inst.
forward_spec`). Every state of the last layer is reached by a selection that fits, so its profit
is at most that of `profitDP`'s selection (`Cslib.Algorithms.Lean.Knapsack.sum_map_le_profitDP`):
the forward half of its `P` plus the improving constraint refutes it, and the at-least-one
constraint of the last layer is refuted by RUP.

## Main results

* `Cslib.Logic.PL.VeriPB.Knapsack.checkRed_certify`: the checker accepts every proof of the
  dynamic program.
* `Cslib.Logic.PL.VeriPB.Knapsack.isGreatest_certify`: its answer is the optimum.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
-/


namespace Cslib.Logic.PL.VeriPB.Knapsack

open PBConstr Inst

variable {n : ℕ}

/-! ### Sums over `Fin n` -/

private theorem sum_filter_map {α : Type*} (l : List α) (q : α → Bool) (a : α → ℕ) :
    ((l.filter q).map a).sum = (l.map fun i => if q i then a i else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : q x <;> simp [h, ih]

/-- The weight of the items an assignment takes, as a list sum. -/
private theorem sum_filter_finRange (σ : ℕ → Bool) (a : Fin n → ℕ) :
    (((List.finRange n).filter fun i => σ i.val).map a).sum = ∑ i ∈ chosen n σ, a i := by
  rw [sum_filter_map, chosen, Finset.sum_filter, Fin.sum_univ_def]

/-! ### The logged solution -/

section

variable (w p : Fin n → ℕ) (B : ℕ)

/-- The selection of `profitDP`. -/
private def sel : List (Fin n) := Cslib.Algorithms.Lean.Knapsack.profitDP w p B (List.finRange n)

/-- The assignment of the selection. -/
private def σsel (v : ℕ) : Bool := if h : v < n then decide (⟨v, h⟩ ∈ sel w p B) else false

private theorem nodup_sel : (sel w p B).Nodup :=
  (Cslib.Algorithms.Lean.Knapsack.profitDP_sublist B _).nodup (List.nodup_finRange n)

private theorem rho_eq : ((List.finRange n).map fun i => (i.val, decide (i ∈ sel w p B))) =
    (List.range n).map fun v => (v, σsel w p B v) := by
  rw [← map_finRange (fun v => (v, σsel w p B v))]
  refine List.map_congr_left fun i _ => ?_
  simp [σsel, i.isLt]

private theorem chosen_σsel : chosen n (σsel w p B) = (sel w p B).toFinset := by
  ext i
  simp [σsel, i.isLt]

private theorem assignOf_rho :
    assignOf ((List.finRange n).map fun i => (i.val, decide (i ∈ sel w p B))) = σsel w p B := by
  funext v
  rw [rho_eq, assignOf, Bool.eq_iff_iff, List.contains_iff_mem]
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  by_cases hv : v < n
  · cases h : σsel w p B v <;> simp [h, hv]
  · simp [σsel, hv]

private theorem eval_σsel : (negProfit p).eval (σsel w p B) = -((sel w p B).map p).sum := by
  rw [eval_negProfit, chosen_σsel, List.sum_toFinset _ (nodup_sel w p B)]
  simp only [Nat.cast_list_sum, List.map_map]
  rfl

end

/-! ### The constraint numbered `2` and the last layer -/

section

variable (w p : Fin n → ℕ) (B : ℕ)

/-- The improving constraint of the logged solution. -/
private def impr : PBConstr := (negProfit p).improving (-((sel w p B).map p).sum)

private theorem impr_eq : impr w p B =
    fromLinear ((List.finRange n).map fun i => (i.val, (p i : ℤ)))
      (((sel w p B).map p).sum + 1) := by
  simp only [impr, Objective.improving, negProfit, List.map_map]
  congr 1
  · exact List.map_congr_left fun _ _ => by simp
  · omega

private theorem vars_impr {x : ℕ} (h : x ∈ (impr w p B).normalize.vars) : x < n := by
  have := mem_vars_fromLinear (impr_eq w p B ▸ mem_vars_of_mem_vars_normalize h)
  simp only [List.map_map, List.mem_map, List.mem_finRange, true_and] at this
  obtain ⟨i, rfl⟩ := this
  exact i.isLt

/-- **The slack of the improving constraint**: `∑ pᵢ xᵢ - (k + 1)`. -/
private theorem slack_impr (σ : ℕ → Bool) :
    (lhs σ (impr w p B).normalize.terms : ℤ) - (impr w p B).normalize.degree =
      Inst.part σ (optInst w p B).p true n - (((sel w p B).map p).sum + 1) := by
  have hnd : ((impr w p B).terms.map termVar).Nodup := by
    rw [impr_eq]
    refine nodup_termVar_fromLinear ?_ _
    simpa [List.map_map, Function.comp_def] using (List.nodup_finRange n).map Fin.val_injective
  rw [slack_normalize hnd, impr_eq, lhs_fromLinear]
  have hneg : negMass ((List.finRange n).map fun i => (i.val, (p i : ℤ))) = 0 := by
    simp only [negMass, List.map_map]
    exact List.sum_eq_zero (List.forall_mem_map.2 fun _ _ => by simp)
  have hlin : linVal σ ((List.finRange n).map fun i => (i.val, (p i : ℤ))) =
      Inst.part σ (optInst w p B).p true n := by
    rw [linVal, List.map_map, Inst.part_def, Nat.cast_list_sum, List.map_map, ← map_finRange
      (Nat.cast ∘ fun j => Inst.bit (σ j) true ((optInst w p B).p j))]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    cases h : σ i.val <;> simp [optInst, Inst.ofFin, i.isLt, Inst.bit, h]
  simp only [fromLinear, hneg, hlin, Nat.cast_zero, add_zero]
  rw [Int.toNat_of_nonneg (by omega)]

/-- **A state of the last layer has profit at most the optimum**, so the forward half of its `P`
and the improving constraint refute it. -/
private theorem refute_last {u : Node} (hu : u.st ∈ (optInst w p B).layM optMode n)
    (hP : n ≤ u.P) {σ : ℕ → Bool}
    (hA : ((impl [(u.P, true)] ((optInst w p B).cP n u.st)).normalize.add
      (impr w p B).normalize).Holds σ) (hσ : σ u.P = true) : False := by
  obtain ⟨τ, hτ, hfit⟩ := (optInst w p B).exists_of_mem_layM hu
  have h1 := slack_fwd (c := (optInst w p B).cP n u.st) (z := u.P)
    (fun h => Nat.not_lt_of_ge hP (vars_sumTerms h)) (nodup_sumTerms _ _ _) σ
  have h2 := slack_impr w p B σ
  have h3 := Inst.part_add_part σ (optInst w p B).p false n
  have h4 := Inst.part_add_part τ (optInst w p B).p false n
  rw [holds_add_iff] at hA
  simp only [Inst.cP, dimC, lhs_sumTerms, hσ, ite_true] at h1 hA
  simp only [Bool.not_false] at h3 h4
  have hw : (((List.finRange n).filter fun i => τ i.val).map w).sum ≤ B := by
    rw [sum_filter_finRange, ← Inst.part_ofFin]
    simpa [← hτ, Inst.stOf_def, optInst, Inst.ofFin] using hfit rfl
  have hle := Cslib.Algorithms.Lean.Knapsack.sum_map_le_profitDP (w := w) (p := p)
    List.filter_sublist hw
  rw [sum_filter_finRange, ← Inst.part_ofFin] at hle
  have hq : Inst.part τ (optInst w p B).p false n = u.st.2 := by rw [← hτ, Inst.stOf_def]
  simp only [optInst, Inst.ofFin] at h1 h2 h3 h4 hq hA hle ⊢
  change _ ≤ ((sel w p B).map p).sum at hle
  omega

end

/-! ### The additions of the last layer -/

namespace Inst

variable (I : Inst) {X : Ctx}

/-- **The additions of the last layer run**: for each node, its forward half of `P` plus the
constraint `2`, numbered from `e.next` on. -/
private theorem run_pols : ∀ (L : List Node) (e : ProofLog) (db : List (ℕ × PBConstr)),
    I.Run X e db → (∀ u ∈ L, lookup db u.pf = some (impl [(u.P, true)] (I.cP I.n u.st)).normalize) →
    ∃ db', I.Run X (e.push (L.map fun u => .step (.pol [.id u.pf, .id 2, .add])) L.length 0) db' ∧
      Sub db db' ∧ ∀ x ∈ L.zip ((List.range L.length).map (e.next + ·)),
        lookup db' x.2 = some ((impl [(x.1.P, true)] (I.cP I.n x.1.st)).normalize.add
          X.c₂.normalize)
  | [], e, db, h, _ => ⟨db, by simpa [ProofLog.push] using h, Sub.refl _, by simp⟩
  | u :: L, e, db, h, hL => by
    obtain ⟨h₁, s₁⟩ := Run.add I h (hL u List.mem_cons_self) h.c2
    obtain ⟨db', h', s', hall⟩ := run_pols L _ _ h₁
      (fun v hv => s₁.apply (hL v (List.mem_cons_of_mem _ hv)))
    refine ⟨db', by simpa [push_push, Nat.add_comm] using h', s₁.trans s', ?_⟩
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
      List.zip_cons_cons, List.mem_cons, List.map_map]
    rintro x (rfl | hx)
    · exact s'.apply lookup_cons_self
    · refine hall x ?_
      convert hx using 3
      funext j
      simp [Nat.add_assoc, Nat.add_comm 1]

end Inst

/-! ### The whole proof -/

section

variable (w p : Fin n → ℕ) (B : ℕ)

private theorem capacity_eq : capacity w B = (optInst w p B).capC := by
  rw [optInst, Inst.capC_ofFin]
  rfl

private theorem fixedLits_opt : (optInst w p B).fixedLits = [] := by
  simp [Inst.fixedLits, optInst, Inst.ofFin]

private theorem vars_capacity {x : ℕ} (h : x ∈ (capacity w B).normalize.vars) : x < n := by
  have := mem_vars_of_mem_vars_normalize h
  simp only [PBConstr.vars, capacity, List.map_map, List.mem_map, List.mem_finRange,
    true_and] at this
  obtain ⟨i, rfl⟩ := this
  exact i.isLt

/-- The state after the logged solution. -/
private def s₀ : State :=
  ((State.init (formula w B) (some (negProfit p)) none).log (formula w B) (some (negProfit p))
    ((List.finRange n).map fun i => (i.val, decide (i ∈ sel w p B)))).improve (negProfit p)
    (-((sel w p B).map p).sum)

/-- Where the dynamic program of the optimization starts. -/
private def X₁ : Ctx := ⟨formula w B, some (negProfit p), s₀ w p B, impr w p B⟩

private theorem soli_step : stepTop (formula w B) (some (negProfit p))
    (State.init (formula w B) (some (negProfit p)) none)
    (.soli ((List.finRange n).map fun i => (i.val, decide (i ∈ sel w p B)))) =
      some (s₀ w p B) := by
  have hfit : (capacity w B).Holds (σsel w p B) := by
    rw [holds_capacity_iff, chosen_σsel, List.sum_toFinset _ (nodup_sel w p B)]
    exact Cslib.Algorithms.Lean.Knapsack.sum_map_profitDP_le B _
  have hsol : solves ((List.finRange n).map fun i => (i.val, decide (i ∈ sel w p B)))
      ((initDb (formula w B)).map (·.2)) = true := by
    rw [rho_eq]
    refine solves_range (m := n) (fun c hc => ?_) (fun c hc v hv => ?_) <;>
      simp only [formula, initDb, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.mem_singleton] at hc <;>
      subst hc
    · exact (holds_normalize _ _).2 hfit
    · exact vars_capacity w B hv
  have hasg : assigns ((List.finRange n).map fun i => (i.val, decide (i ∈ sel w p B)))
      (negProfit p) = true := by
    rw [rho_eq]
    simp only [assigns, assignsAll, List.all_eq_true, Bool.or_eq_true, negProfit, List.map_map,
      List.mem_map, List.mem_finRange, true_and, Function.comp_apply, forall_exists_index]
    rintro _ i rfl
    have hmem : ((i.val, σsel w p B i.val) : Literal ℕ) ∈
        (List.range n).map fun v => (v, σsel w p B v) :=
      List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩
    cases h : σsel w p B i.val <;> rw [h] at hmem <;> simp [hmem]
  simp only [stepTop, State.init, hsol, hasg, Bool.and_self, ↓reduceIte, assignOf_rho, eval_σsel]
  rfl

private theorem ctxOk_opt : (optInst w p B).CtxOk (X₁ w p B) where
  tcb := rfl
  order := rfl
  core := fun x hx v hv => by
    simp only [X₁, s₀, State.improve, State.addCore, State.log, State.init, formula, initDb,
      List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact vars_impr w p B hv
    · exact vars_capacity w B hv
  avoid := fun v hv => by
    simp only [optInst, Inst.ofFin] at hv
    simpa [State.avoidsVar, X₁, s₀, State.improve, State.addCore, State.log, State.init,
      negProfit, List.contains_iff_mem] using fun (i : Fin n) => Nat.ne_of_lt (by omega)

/-- **The final refutation**: the additions refute the `P` of every node of the last layer, its
`S` follows, and the at-least-one constraint is violated. -/
private theorem final_rup {db : List (ℕ × PBConstr)} {V : ℕ} {rn : LayerRec}
    (hrn : (optInst w p B).LayOk optMode n db V rn) {ks : List ℕ}
    (hlen : ks.length = rn.nodes.length)
    (hpols : ∀ x ∈ rn.nodes.zip ks, lookup db x.2 = some ((impl [(x.1.P, true)]
      ((optInst w p B).cP n x.1.st)).normalize.add (impr w p B).normalize)) :
    rup db ⟨[], 1⟩ (ks.map .id ++ rn.nodes.map (.id ·.sf) ++ [.id rn.alo]) = true := by
  refine rup_of_rupOk ?_
  rw [List.append_assoc]
  have e₁ : ks.map Hint.id = (rn.nodes.zip ks).map (fun x => Hint.id x.2) := by
    conv_lhs => rw [← List.map_snd_zip (l₁ := rn.nodes) (l₂ := ks) (by omega), List.map_map]
    rfl
  have e₂ : ((rn.nodes.zip ks).map fun x => (x.1.P, false)) = rn.nodes.map (·.P, false) := by
    conv_rhs => rw [← List.map_fst_zip (l₁ := rn.nodes) (l₂ := ks) (by omega), List.map_map]
    rfl
  rw [e₁]
  refine RupOk.id_imps (K₀ := []) (rn.nodes.zip ks) (·.2) (fun x => (x.1.P, false))
    (fun _ hl => by simp at hl) (fun y hy => ⟨⟨_, _⟩, hpols y hy, fun σ _ hc => by
      simp only [Literal.eval_mk, beq_iff_eq]
      by_contra hP
      exact refute_last w p B (hrn.lay ▸ List.mem_map_of_mem (List.of_mem_zip hy).1)
        (hrn.nodes y.1 (List.of_mem_zip hy).1).nP hc (by simpa using hP)⟩) ?_
  rw [e₂, List.append_nil]
  refine RupOk.id_imps (K₀ := rn.nodes.map (·.P, false)) rn.nodes (·.sf) (·.S, false)
    (fun _ hl => hl) (fun u hu => ⟨_, (hrn.nodes u hu).sf, fun σ hσ hc => by
      rw [holds_normalize, holds_impl] at hc
      have hP := lit_of hσ (v := u.P) (b := false) (List.mem_map_of_mem hu)
      cases hS : σ u.S
      · simp [hS]
      · have := ((holds_cS σ _ _).1 (hc (by simpa using hS))).2
        simp [hP] at this⟩) ?_
  exact (optInst w p B).rupOk_alo hrn.alo (by simp [fixedLits_opt]) fun u hu =>
    List.mem_append_left _ (List.mem_map_of_mem hu)

/-- **The checker accepts the proof of the certified knapsack**, on every instance. -/
public theorem checkRed_certify :
    checkRed (formula w B) (some (negProfit p)) (certify w p B).proof = true := by
  set I := optInst w p B with hI
  have h₀ : I.Run (X₁ w p B) ⟨[], 3, I.n⟩ (s₀ w p B).db := by
    refine I.run_start (X := X₁ w p B) rfl (fun x hx => ?_) (ctxOk_opt w p B).core ?_ ?_
    · simp only [X₁, s₀, State.improve, State.addCore, State.log, State.init, formula, initDb,
        List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp
    · simp [X₁, s₀, State.improve, State.addCore, State.log, State.init, formula, initDb,
        lookup, capacity_eq w p B, hI]
    · simp [X₁, s₀, State.improve, State.addCore, State.log, State.init, formula, initDb,
        lookup, impr]
  obtain ⟨db₂, h₂, -, rn, rs, hf, hrn, -, -⟩ := I.forward_spec optMode (ctxOk_opt w p B) h₀
  obtain ⟨db₃, h₃, s₃, hpols⟩ := I.run_pols rn.nodes _ db₂ h₂ (fun u hu => (hrn.nodes u hu).pf)
  have hr := final_rup w p B (Inst.LayOk.mono I hrn s₃ le_rfl)
    (ks := (List.range rn.nodes.length).map ((I.forward optMode).1.next + ·)) (by simp) hpols
  obtain ⟨h₄, -⟩ := Run.rup I h₃ hr (fun _ hv => by simp [PBConstr.vars] at hv)
  set e₂ := (I.forward optMode).1.push
    (rn.nodes.map fun u => .step (.pol [.id u.pf, .id 2, .add])) rn.nodes.length 0
  set e₃ := e₂.push [.step (.rup ⟨[], 1⟩
    (((List.range rn.nodes.length).map ((I.forward optMode).1.next + ·)).map .id ++
      rn.nodes.map (.id ·.sf) ++ [.id rn.alo]))] 1 0
  have hopt : optSteps I = (e₃, e₂.next) := by simp only [optSteps, hf, List.headD_cons, e₂, e₃]
  have hev : (negProfit p).eval (assignOf
      ((List.finRange n).map fun i => (i.val, decide (i ∈ sel w p B)))) =
      -((sel w p B).map p).sum := by
    rw [assignOf_rho, eval_σsel]
  have htot : runTop (formula w B) (some (negProfit p))
      (State.init (formula w B) (some (negProfit p)) none) (certify w p B).proof.steps =
      some { s₀ w p B with
        db := (e₂.next, (⟨[], 1⟩ : PBConstr).normalize) :: db₃,
        next := e₃.next } := by
    simp only [certify, ← hI, hopt, runTop_cons, Option.bind_eq_some_iff]
    exact ⟨s₀ w p B, soli_step w p B, h₄.base.run⟩
  have hnc : namesContra (((I.forward optMode).1.next + rn.nodes.length,
      (⟨[], 1⟩ : PBConstr).normalize) :: db₃)
      ((I.forward optMode).1.next + rn.nodes.length) = true := by
    simp only [namesContra, lookup_cons, ↓reduceIte, Option.any_some]
    decide
  simp only [sel, Nat.cast_list_sum, List.map_map] at hev
  rw [checkRed, htot]
  simp [certify, ← hI, hopt, e₂, checkConclusion, boundsOk, s₀, State.improve, State.addCore,
    State.log, State.init, lowerTo, objValue, hnc, sel, hev]

/-- **The answer of the certified knapsack is the optimum**: the largest profit of a set of items
that fits, on every instance. -/
public theorem isGreatest_certify :
    IsGreatest ((fun S : Finset (Fin n) => ∑ i ∈ S, p i) '' {S | ∑ i ∈ S, w i ≤ B})
      (certify w p B).optimum :=
  isGreatest_of_checkRed_certify (checkRed_certify w p B)

end

end Cslib.Logic.PL.VeriPB.Knapsack
