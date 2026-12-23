/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance.Checker
import Mathlib.Data.Fintype.Vector

/-!
# Soundness of VeriPB redundance, dominance, order, and objective rules

This module proves the per-rule soundness theorems for the VeriPB kernel checker defined in
`CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance.Checker`: well-foundedness of good
loaded orders, soundness of `red`, `obju`, logged solutions, preserved-set changes, `def_order`,
and `dom`, the dominance induction `SatObjPo.dom`, and numbering monotonicity for subproof checks.

## Main results

* `Cslib.Logic.PL.VeriPB.LoadedOrder.wellFounded`: strict part of a good loaded order is well
  founded.
* `Cslib.Logic.PL.VeriPB.redCheckOn_sound`, `Cslib.Logic.PL.VeriPB.redCheck_sound`: soundness of
  redundance checks.
* `Cslib.Logic.PL.VeriPB.objuCheck_sound`: soundness of objective updates.
* `Cslib.Logic.PL.VeriPB.holds_of_solves_of_eval`, `Cslib.Logic.PL.VeriPB.holds_of_solves`:
  soundness of logged solutions.
* `Cslib.Logic.PL.VeriPB.presChangeCheck_sound`,
  `Cslib.Logic.PL.VeriPB.proj_eq_iff_of_presChangeCheck`: soundness of preserved-set changes.
* `Cslib.Logic.PL.VeriPB.Order.good_of_defCheck`: soundness of `def_order`.
* `Cslib.Logic.PL.VeriPB.domCheck_sound`, `Cslib.Logic.PL.VeriPB.SatObjPo.dom`: soundness of
  dominance-based strengthening.
-/

public section

namespace Cslib.Logic.PL

open PBConstr

namespace VeriPB

/-- **The strict part of a good loaded order is well founded**: the order depends only on the
values of the finitely many literals `z`. -/
theorem LoadedOrder.wellFounded {L : LoadedOrder} (hL : L.Good) :
    WellFounded fun σ τ : ℕ → Bool => L.Le σ τ ∧ ¬ L.Le τ σ := by
  let r : List.Vector Bool L.order.left.length → List.Vector Bool L.order.left.length → Prop :=
    fun a b => L.order.Le a.val b.val ∧ ¬ L.order.Le b.val a.val
  have : IsTrans _ r := ⟨fun a b c hab hbc =>
    ⟨hL.order.trans _ _ _ a.property b.property c.property hab.1 hbc.1,
      fun hca => hab.2 (hL.order.trans _ _ _ b.property c.property a.property hbc.1 hca)⟩⟩
  have : Std.Irrefl r := ⟨fun _ h => h.2 h.1⟩
  convert InvImage.wf (fun σ => (⟨L.vals σ, by simp [LoadedOrder.vals_eq, hL.length]⟩ :
      List.Vector Bool L.order.left.length)) (Finite.wellFounded_of_trans_of_irrefl r) using 1
  funext σ τ
  simp [InvImage, r, LoadedOrder.le_iff]

/-! ### Soundness of `red` -/

theorem linVal_subLinear (σ : ℕ → Bool) (L L' : List (ℕ × ℤ)) :
    linVal σ (subLinear L L') = linVal σ L - linVal σ L' := by
  induction L' with
  | nil => simp [subLinear]
  | cons e L' ih =>
    simp only [subLinear, List.foldr_cons, linVal_insertCoeff, linVal_cons, Int.neg_mul] at ih ⊢
    omega

/-- **The objective goal**: `σ` satisfies `f|ω ≤ f` exactly when `σ ∘ ω` has objective value at
most that of `σ`. -/
theorem holds_objGoal (σ : ℕ → Bool) (f : Objective) (ω : Witness) :
    (objGoal f ω).Holds σ ↔ f.eval (Witness.apply σ ω) ≤ f.eval σ := by
  rw [objGoal, holds_fromLinear_iff, linVal_subLinear, Objective.eval, Objective.eval,
    Witness.linVal_apply]
  omega

theorem linVal_le_posMass (σ : ℕ → Bool) (L : List (ℕ × ℤ)) : linVal σ L ≤ posMass L := by
  induction L with
  | nil => simp [posMass]
  | cons e L ih =>
    simp only [posMass, List.map_cons, List.sum_cons, linVal_cons] at ih ⊢
    cases σ e.1 <;> simp <;> omega

/-- **Weak syntactic implication is sound.** -/
theorem Holds.of_weakImplies {σ : ℕ → Bool} {D C : PBConstr} (hD : D.Holds σ)
    (h : weakImplies D C = true) : C.Holds σ := by
  rw [holds_iff_linVal] at hD ⊢
  have := linVal_subLinear σ (toLinear D.terms) (toLinear C.terms)
  have := linVal_le_posMass σ (subLinear (toLinear D.terms) (toLinear C.terms))
  have := of_decide_eq_true h
  omega

theorem Holds.of_sameUpToOrder {σ : ℕ → Bool} {C D : PBConstr} (hC : C.Holds σ)
    (h : sameUpToOrder C D = true) : D.Holds σ := by
  simp only [sameUpToOrder, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff] at h
  simpa [Holds, lhs, ← h.1, (h.2.map _).sum_nat] using hC

/-- The premise lists that `σ` refutes: those with a constraint false at `σ`. -/
private def Refuted (σ : ℕ → Bool) (proved : List (List PBConstr)) : Prop :=
  ∀ ps ∈ proved, ¬ ∀ p ∈ ps, p.Holds σ

/-- A refuted negation gives the goal. -/
private theorem Refuted.holds {σ : ℕ → Bool} {proved : List (List PBConstr)} (hp : Refuted σ proved)
    {G : PBConstr} (h : proved.contains (negGoal G) = true) : G.Holds σ := by
  simpa [negGoal, holds_negate] using hp _ (List.contains_iff_mem.1 h)

/-- A constraint of degree `0` after normalization is trivially true. -/
theorem holds_of_normalize_degree_eq_zero {σ : ℕ → Bool} {c : PBConstr}
    (h : c.normalize.degree = 0) : c.Holds σ :=
  (holds_normalize σ c).1 (by simp [Holds, h])

private theorem objuCovered_holds {σ : ℕ → Bool} {core : List (ℕ × PBConstr)}
    {proved : List (List PBConstr)} {G : PBConstr} (hdb : AllHold σ core)
    (hp : Refuted σ proved) (h : objuCovered core proved G = true) : G.Holds σ := by
  simp only [objuCovered, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (h | ⟨e, he, heq⟩) | h
  · exact holds_of_normalize_degree_eq_zero h
  · exact (holds_normalize σ G).1 (Holds.of_sameUpToOrder (hdb e he) heq)
  · exact hp.holds h

private theorem goalCovered_holds {σ : ℕ → Bool} {db₀ : List (ℕ × PBConstr)}
    {proved : List (List PBConstr)} {negC G : PBConstr} (hdb : AllHold σ db₀)
    (hp : Refuted σ proved) (hneg : negC.Holds σ) (h : goalCovered db₀ proved negC G = true) :
    G.Holds σ :=
  (Bool.or_eq_true _ _ ▸ h).elim (objuCovered_holds hdb hp) (Holds.of_weakImplies hneg)

/-- The head constraint of a satisfied database holds. -/
theorem AllHold.head {σ : ℕ → Bool} {e : ℕ × PBConstr} {db : List (ℕ × PBConstr)}
    (h : AllHold σ (e :: db)) : e.2.Holds σ := h e List.mem_cons_self

/-- The tail of a satisfied database is satisfied. -/
theorem AllHold.tail {σ : ℕ → Bool} {e : ℕ × PBConstr} {db : List (ℕ × PBConstr)}
    (h : AllHold σ (e :: db)) : AllHold σ db := fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Prepending a satisfied constraint keeps `AllHold`. -/
theorem AllHold.cons {σ : ℕ → Bool} {n : ℕ} {c : PBConstr} {db : List (ℕ × PBConstr)}
    (he : c.Holds σ) (hdb : AllHold σ db) : AllHold σ ((n, c) :: db) :=
  List.forall_mem_cons.2 ⟨he, hdb⟩

private theorem holds_map_normalize {σ : ℕ → Bool} {gs : List PBConstr}
    (h : ∀ G ∈ gs, G.Holds σ) : ∀ p ∈ gs.map normalize, p.Holds σ :=
  List.forall_mem_map.2 fun G hG => (holds_normalize σ G).2 (h G hG)

private theorem allHold_pushAll {σ : ℕ → Bool} :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (ps : List PBConstr), AllHold σ db →
      (∀ p ∈ ps, p.Holds σ) → AllHold σ (pushAll db n ps).1
  | _, _, [], hdb, _ => hdb
  | _, n, p :: ps, hdb, hps =>
    allHold_pushAll _ (n + 1) ps (AllHold.cons (hps p List.mem_cons_self) hdb)
      fun q hq => hps q (List.mem_cons_of_mem _ hq)

/-- The premises of the scope `sc` hold at `σ`: always outside the scopes, and in the scope `b`
when `scope b` gives premises that hold. -/
private def ScopeHolds (scope : Bool → Option (List PBConstr)) (σ : ℕ → Bool) :
    Option Bool → Prop
  | none => True
  | some b => ∀ S, scope b = some S → ∀ p ∈ S, p.Holds σ

/-- The tagged premise lists that `σ` refutes wherever the premises of their scope hold. -/
private def RefutedIn (scope : Bool → Option (List PBConstr)) (σ : ℕ → Bool)
    (proved : List Tagged) : Prop :=
  ∀ e ∈ proved, ScopeHolds scope σ e.1 → ¬ ∀ p ∈ e.2, p.Holds σ

/-- Inductive step conditions for a relation preserved across `runItem` and `runGoals`. -/
private structure RunGoalsRel (scope : Bool → Option (List PBConstr))
    (R : Option Bool → List (ℕ × PBConstr) → ℕ → List Tagged →
      List (ℕ × PBConstr) → ℕ → List Tagged → Prop) : Prop where
  refl : ∀ cur db n p, R cur db n p db n p
  trans : ∀ {cur db₁ n₁ p₁ db₂ n₂ p₂ db₃ n₃ p₃},
    R cur db₁ n₁ p₁ db₂ n₂ p₂ → R cur db₂ n₂ p₂ db₃ n₃ p₃ → R cur db₁ n₁ p₁ db₃ n₃ p₃
  step : ∀ {cur db n p s db' n'}, runStep db n s = some (db', n') → R cur db n p db' n' p
  goal : ∀ {cur db n p sub q ps db₂ n'},
    runSteps (pushAll db n ps).1 (pushAll db n ps).2 sub = some (db₂, n') →
    namesContra db₂ q = true → R cur db n p db n' ((cur, ps) :: p)
  scope : ∀ {db n p b S db₂ n' p'}, scope b = some S →
    R (some b) (pushAll db n S).1 (pushAll db n S).2 p db₂ n' p' → R none db n p db n' p'

mutual

private theorem runItem_induct {goal : GoalId → Option (List PBConstr)}
    {scope : Bool → Option (List PBConstr)} {R} (hR : RunGoalsRel scope R) :
    ∀ (cur : Option Bool) (db : List (ℕ × PBConstr)) (n : ℕ) (it : RedItem) (proved : List Tagged)
      (db' : List (ℕ × PBConstr)) (n' : ℕ) (proved' : List Tagged),
      runItem goal scope cur db n it proved = some (db', n', proved') →
      R cur db n proved db' n' proved'
  | _, _, _, .step _, _, _, _, _, h => by
    obtain ⟨⟨_, _⟩, h₁, rfl, rfl, rfl⟩ := by
      simpa only [runItem, Option.map_eq_some_iff, Prod.mk.injEq] using h
    exact hR.step h₁
  | _, _, _, .goal _ _ _, _, _, _, _, h => by
    simp only [runItem] at h
    split at h <;> try cases h
    split at h <;> try cases h
    obtain ⟨hq, rfl, rfl, rfl⟩ := by
      simpa only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] using h
    exact hR.goal ‹_› hq
  | some _, _, _, .scope _ _, _, _, _, _, h => by simp [runItem] at h
  | none, _, _, .scope _ inner, _, _, _, _, h => by
    simp only [runItem, Option.isNone_none, ↓reduceIte] at h
    split at h <;> try cases h
    split at h <;> cases h
    exact hR.scope ‹_› (runGoals_induct hR _ _ _ inner _ _ _ _ ‹_›)

private theorem runGoals_induct {goal : GoalId → Option (List PBConstr)}
    {scope : Bool → Option (List PBConstr)} {R} (hR : RunGoalsRel scope R) :
    ∀ (cur : Option Bool) (db : List (ℕ × PBConstr)) (n : ℕ) (items : List RedItem)
      (proved : List Tagged) (db' : List (ℕ × PBConstr)) (n' : ℕ) (proved' : List Tagged),
      runGoals goal scope cur db n items proved = some (db', n', proved') →
      R cur db n proved db' n' proved'
  | cur, db, n, [], proved, _, _, _, h => by
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [runGoals, Option.some.injEq, Prod.mk.injEq] using h
    exact hR.refl cur db n proved
  | _, _, _, it :: items, _, _, _, _, h => by
    simp only [runGoals] at h
    split at h <;> try cases h
    exact hR.trans (runItem_induct hR _ _ _ it _ _ _ _ ‹_›)
      (runGoals_induct hR _ _ _ items _ _ _ _ h)

end

private theorem runGoals_match_eq_some {o : Option (List (ℕ × PBConstr) × ℕ × List Tagged)}
    {p : List (ℕ × PBConstr) × ℕ × List Tagged → Bool} {n' : ℕ}
    (h : (o.bind fun a => if p a then some a.2.1 else none) = some n') :
    ∃ db' proved, o = some (db', n', proved) ∧ p (db', n', proved) = true := by
  obtain ⟨⟨db', n₁, proved⟩, ho, hif⟩ := Option.bind_eq_some_iff.1 h
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hif
  exact ⟨db', proved, hif.2 ▸ ho, hif.2 ▸ hif.1⟩

/-- **A top-level run is sound**: an assignment of the premises refutes, wherever the premises of
their scope hold, the lists the subproof refuted, and satisfies its final database. -/
private theorem runGoals_top {σ : ℕ → Bool} {goal : GoalId → Option (List PBConstr)}
    {scope : Bool → Option (List PBConstr)} {db db' : List (ℕ × PBConstr)} {n n' : ℕ}
    {items : List RedItem} {proved : List Tagged} (hdb : AllHold σ db)
    (h : runGoals goal scope none db n items [] = some (db', n', proved)) :
    AllHold σ db' ∧ RefutedIn scope σ proved := by
  have hsound := runGoals_induct
    (R := fun cur db _ p db' _ p' =>
      (ScopeHolds scope σ cur → AllHold σ db) ∧ RefutedIn scope σ p →
      (ScopeHolds scope σ cur → AllHold σ db') ∧ RefutedIn scope σ p')
    ⟨fun _ _ _ _ => id, fun h₁ h₂ => h₂ ∘ h₁,
      fun h₁ h => ⟨fun hsc => runStep_sound _ _ _ _ _ (h.1 hsc) h₁, h.2⟩,
      fun h₂ hq h => ⟨h.1, List.forall_mem_cons.2 ⟨fun hsc hall => by
        simp [(runSteps_sound _ _ _ _ _ (allHold_pushAll _ _ _ (h.1 hsc) hall)
          h₂).not_namesContra] at hq, h.2⟩⟩,
      fun hS ih h => ⟨h.1, (ih ⟨fun hsc => allHold_pushAll _ _ _ (h.1 trivial) (hsc _ hS),
        h.2⟩).2⟩⟩
    none db n items [] db' n' proved h
  obtain ⟨h₁, h₂⟩ := hsound ⟨fun _ => hdb, by simp [RefutedIn]⟩
  exact ⟨h₁ trivial, h₂⟩

/-- Where the premises of the scope `b` hold, the lists visible in it are refuted. -/
private theorem RefutedIn.visible {scope : Bool → Option (List PBConstr)} {σ : ℕ → Bool}
    {proved : List Tagged} (hp : RefutedIn scope σ proved) {b : Bool}
    (hb : ScopeHolds scope σ (some b)) : Refuted σ (visible b proved) := by
  intro ps hps
  obtain ⟨⟨_ | b', _⟩, he, rfl⟩ := List.mem_map.1 hps
  · exact hp _ (List.mem_filter.1 he).1 trivial
  · obtain ⟨he, hb'⟩ := List.mem_filter.1 he
    exact hp _ he (by grind)

/-- Without scopes, every list is refuted. -/
private theorem scopeHolds_noScope (σ : ℕ → Bool) (b : Bool) :
    ScopeHolds noScope σ (some b) := fun _ h => by simp [noScope] at h

/-- The goals shared by `red` and `dom` hold at `σ ∘ ω`. -/
private theorem substCovered_sound {σ : ℕ → Bool} {obj : Option Objective}
    {db₀ gs : List (ℕ × PBConstr)} {ω : Witness} {c : PBConstr} {proved : List (List PBConstr)}
    (hdb : AllHold σ db₀) (hgs : AllHold σ gs) (hp : Refuted σ proved)
    (hnegC : c.negate.Holds σ) (h : substCovered obj db₀ gs ω c proved = true) :
    AllHold (Witness.apply σ ω) gs ∧ objValue obj (Witness.apply σ ω) ≤ objValue obj σ := by
  simp only [substCovered, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨fun e he => ?_, ?_⟩
  · rcases h.2 e he with (ht | hw) | hg
    · exact Witness.Holds.apply_of_touchedTrue ht (hgs e he)
    · exact (Witness.holds_substC _ _ _).1 (Holds.of_weakImplies (hgs e he) hw)
    · exact (Witness.holds_substC _ _ _).1 (goalCovered_holds hdb hp hnegC hg)
  · cases obj with
    | none => simp [objValue]
    | some f =>
      simpa only [objValue] using (holds_objGoal σ f ω).1 (goalCovered_holds hdb hp hnegC h.1)

/-- The facts that freshness gives about an assignment `σ'` agreeing with `σ` off the auxiliary
variables. -/
private theorem LoadedOrder.fresh_agree {L : LoadedOrder} {db : List (ℕ × PBConstr)}
    {obj : Option Objective} {c : PBConstr} {ω : Witness} (h : L.fresh db obj c ω = true)
    {σ σ' : ℕ → Bool} (hag : ∀ v ∉ L.order.aux, σ' v = σ v) :
    (∀ e ∈ db, (e.2.Holds σ' ↔ e.2.Holds σ)) ∧ (c.Holds σ' ↔ c.Holds σ) ∧
      objValue obj σ' = objValue obj σ ∧ L.imageAvoids ω = true := by
  simp only [fresh, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hdb, hc⟩, hobj⟩, hω⟩ := h
  refine ⟨fun e he => Order.holds_iff_of_avoids (hdb e he) hag,
    Order.holds_iff_of_avoids hc hag, ?_, hω⟩
  cases obj with
  | none => rfl
  | some f =>
    simp only [objValue, Objective.eval]
    simp only [Option.all_some, List.all_eq_true] at hobj
    rw [linVal_congr fun e he => hag _ (by simpa using hobj e he)]

private theorem LoadedOrder.fresh_imageAvoids {L : LoadedOrder} {db : List (ℕ × PBConstr)}
    {obj : Option Objective} {c : PBConstr} {ω : Witness} (h : L.fresh db obj c ω = true) :
    L.imageAvoids ω = true :=
  (Bool.and_eq_true _ _ ▸ h).2

private theorem LoadedOrder.le_apply_of_untouched {L : LoadedOrder} (hL : L.Good) {ω : Witness}
    (hu : L.untouched ω = true) (σ : ℕ → Bool) : L.Le (Witness.apply σ ω) σ := by
  rw [LoadedOrder.le_iff, LoadedOrder.vals_apply_of_untouched hu]
  exact (LoadedOrder.le_iff _ _ _).1 (hL.le_refl σ)

/-- Under freshness, reassigning the auxiliary variables of `L` preserves satisfaction of `db`,
`gs` and `¬c`, and transports the repaired constraint, goals, objective bound and order back to
`σ`. Shared by `redCheckOn_sound` and `domCheck_sound`. -/
private theorem LoadedOrder.fresh_assignOn {L : LoadedOrder} {db gs : List (ℕ × PBConstr)}
    {obj : Option Objective} {c : PBConstr} {ω : Witness} {σ : ℕ → Bool}
    (hL : L.Good) (hfresh : L.fresh (db ++ gs) obj c ω = true)
    (hdb : AllHold σ db) (hgs : AllHold σ gs) (hc : ¬ c.Holds σ) (ρ : List Bool) :
    let σ' := assignOn L.order.aux ρ σ
    AllHold σ' db ∧ AllHold σ' gs ∧ c.negate.Holds σ' ∧
      (c.Holds (Witness.apply σ' ω) → c.Holds (Witness.apply σ ω)) ∧
      (AllHold (Witness.apply σ' ω) gs → AllHold (Witness.apply σ ω) gs) ∧
      (objValue obj (Witness.apply σ' ω) ≤ objValue obj σ' →
        objValue obj (Witness.apply σ ω) ≤ objValue obj σ) ∧
      (L.Le (Witness.apply σ' ω) σ' → L.Le (Witness.apply σ ω) σ) := by
  have hag : ∀ v ∉ L.order.aux, assignOn L.order.aux ρ σ v = σ v := fun _ hv =>
    assignOn_of_not_mem hv ρ σ
  obtain ⟨hdb', hc', hobj', hω⟩ := LoadedOrder.fresh_agree hfresh hag
  obtain ⟨hdbω, hcω, hobjω, -⟩ := LoadedOrder.fresh_agree hfresh (LoadedOrder.apply_agree hω hag)
  refine ⟨fun e he => (hdb' e (List.mem_append_left _ he)).2 (hdb e he),
    fun e he => (hdb' e (List.mem_append_right _ he)).2 (hgs e he),
    by grind [holds_negate], hcω.1,
    fun h e he => (hdbω e (List.mem_append_right _ he)).1 (h e he), by grind, fun h => by
      rw [LoadedOrder.le_iff] at h ⊢
      rwa [LoadedOrder.vals_apply_agree hL hω hag, LoadedOrder.vals_agree hL hag] at h⟩

/-- **The goals of a `red` subproof hold**: an assignment `σ` of the premises, of the goal
constraints, of `¬C` and, if a scope is used, of `S⪯(z↾ω, z, a)` is mapped by the witness to one
of `C` and the goal constraints, with no larger objective value; and the order goals hold at `σ`
unless the witness leaves the order alone. -/
private theorem redOk_sound {σ : ℕ → Bool} {obj : Option Objective} {ord : Option LoadedOrder}
    {db₀ gs : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr} {ω : Witness}
    {items : List RedItem} {db' : List (ℕ × PBConstr)} {proved : List Tagged}
    (hdb : AllHold σ db₀) (hgs : AllHold σ gs) (hnegC : c.negate.Holds σ)
    (hS : items.any RedItem.isScope = true →
      ∀ p ∈ ((ord.map (·.leSpec ω)).getD []).map normalize, p.Holds σ)
    (hrun : runGoals (goalOf obj ord db₀ ω c)
      (if items.any RedItem.isScope then redScope ord ω else noScope) none
      ((n, c.negate) :: db₀) (n + 1) items [] = some (db', n', proved))
    (hok : redOk obj ord db₀ gs ω c (items.any RedItem.isScope) db' proved none = true) :
    c.Holds (Witness.apply σ ω) ∧ AllHold (Witness.apply σ ω) gs ∧
      objValue obj (Witness.apply σ ω) ≤ objValue obj σ ∧
      ∀ L ∈ ord, L.untouched ω = true ∨ ∀ G ∈ L.leGoals ω, G.Holds σ := by
  have hp' : Refuted σ (visible false proved) :=
    (runGoals_top (AllHold.cons hnegC hdb) hrun).2.visible (by
      split_ifs with hs
      · exact fun _ hS' => Option.some.inj hS' ▸ hS hs
      · exact scopeHolds_noScope σ false)
  simp only [redOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨-, hself⟩, hord⟩, hsub⟩ := hok
  obtain ⟨hgs', hobj⟩ := substCovered_sound hdb hgs hp' hnegC hsub
  refine ⟨(Witness.holds_substC _ _ _).1 (goalCovered_holds hdb hp' hnegC hself), hgs', hobj, ?_⟩
  rintro L rfl
  simp only [Option.all_some, Bool.or_eq_true, List.all_eq_true] at hord
  exact hord.imp id fun hg G hG => goalCovered_holds hdb hp' hnegC (hg G hG)

/-- **The redundance check is sound**, with separate goals: an assignment `σ` satisfying the
premises `db₀` and the goal constraints `gs` either satisfies `C` too, or `σ ∘ ω` satisfies `gs`
and `C`. Either way, the objective does not increase, and the result is below `σ` in the loaded
order, if it is good. Goals proved in the scope `scope leq` hold because the auxiliary variables
are fresh: `σ` can be given values of them satisfying `S⪯(z↾ω, z, a)` (CakePB's
`substitution_redundancy_obj_po_spec`). -/
theorem redCheckOn_sound {σ : ℕ → Bool} {obj : Option Objective} {ord : Option LoadedOrder}
    {db₀ gs : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr} {ω : Witness}
    {items : List RedItem} {qed : Option ℕ} (hL : ∀ L ∈ ord, L.Good) (hdb : AllHold σ db₀)
    (hgs : AllHold σ gs) (h : redCheckOn obj ord db₀ gs n c ω items qed = some n') :
    ∃ τ, (τ = σ ∨ τ = Witness.apply σ ω) ∧ AllHold τ ((n', c.normalize) :: gs) ∧
      objValue obj τ ≤ objValue obj σ ∧ ∀ L ∈ ord, L.Le τ σ := by
  by_cases hc : c.Holds σ
  · exact ⟨σ, .inl rfl, AllHold.cons ((holds_normalize σ c).2 hc) hgs, le_rfl,
      fun L hL' => (hL L hL').le_refl σ⟩
  obtain ⟨db', proved, hrun, hok⟩ := runGoals_match_eq_some h
  have hnegC : c.negate.Holds σ := (holds_negate σ c).2 hc
  refine ⟨Witness.apply σ ω, .inr rfl, ?_⟩
  cases qed with
  | some q => simp [redOk, (runGoals_top (AllHold.cons hnegC hdb) hrun).1.not_namesContra] at hok
  | none =>
  cases ord with
  | none =>
    obtain ⟨hc', hgs', hobj, -⟩ := redOk_sound hdb hgs hnegC (by simp) hrun hok
    exact ⟨AllHold.cons ((holds_normalize _ c).2 hc') hgs', hobj, by simp⟩
  | some L =>
  have hLg := hL L rfl
  by_cases hneed : (items.any RedItem.isScope || !L.untouched ω) = true
  · have hfresh : L.fresh (db₀ ++ gs) obj c ω = true := by
      simp only [redOk, Bool.and_eq_true, Option.all_some, hneed] at hok
      grind
    obtain ⟨ρ, -, hspec⟩ := L.exists_leSpec hLg (LoadedOrder.fresh_imageAvoids hfresh) σ
    obtain ⟨hdb', hgs', hneg', hcback, hgsback, hobjback, hleback⟩ :=
      LoadedOrder.fresh_assignOn hLg hfresh hdb hgs hc ρ
    obtain ⟨hcτ, hgsτ, hobjτ, hordτ⟩ := redOk_sound (ord := some L) hdb' hgs' hneg'
      (fun _ => holds_map_normalize hspec) hrun hok
    refine ⟨AllHold.cons ((holds_normalize _ c).2 (hcback hcτ)) (hgsback hgsτ), hobjback hobjτ, ?_⟩
    simpa using (hordτ L rfl).elim (fun hu => LoadedOrder.le_apply_of_untouched hLg hu σ)
      fun hg => hleback (LoadedOrder.le_apply_of_holds hLg hspec hg)
  · obtain ⟨hc', hgs', hobj, -⟩ := redOk_sound hdb hgs hnegC (by grind) hrun hok
    exact ⟨AllHold.cons ((holds_normalize _ c).2 hc') hgs', hobj,
      by simpa using LoadedOrder.le_apply_of_untouched hLg (by grind) σ⟩

/-- **The redundance check is sound**: an assignment `σ` satisfying the database is either one
satisfying `C` too, or `σ ∘ ω` satisfies the database and `C`; either way, the objective does not
increase. -/
theorem redCheck_sound {σ : ℕ → Bool} {obj : Option Objective} {db₀ : List (ℕ × PBConstr)}
    {n n' : ℕ} {c : PBConstr} {ω : Witness} {items : List RedItem} {qed : Option ℕ}
    (hdb : AllHold σ db₀) (h : redCheck obj db₀ n c ω items qed = some n') :
    ∃ τ, AllHold τ ((n', c.normalize) :: db₀) ∧ objValue obj τ ≤ objValue obj σ := by
  obtain ⟨τ, -, hτ, hle, -⟩ := redCheckOn_sound (by simp) hdb hdb h
  exact ⟨τ, hτ, hle⟩

/-! ### Soundness of solutions -/

private theorem coeffSum_filter_le {ts : List (ℕ × Literal ℕ)} {p q : ℕ × Literal ℕ → Bool}
    (h : ∀ t ∈ ts, p t = true → q t = true) :
    coeffSum (ts.filter p) ≤ coeffSum (ts.filter q) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := ih fun t' ht' => h t' (by simp [ht'])
    have := h t List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p t <;> cases hq : q t <;> grind [coeffSum_cons]

/-- The assignment of a logged solution `ρ` makes each of its literals true: `ρ` lists no literal
with its negation. -/
theorem eval_assignOf_of_solves {ρ : List (Literal ℕ)} {cs : List PBConstr}
    (h : solves ρ cs = true) : ∀ l ∈ ρ, Literal.eval (assignOf ρ) l = true := by
  simp only [solves, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  rintro ⟨v, _ | _⟩ hl
  · have := h.1 _ hl
    grind [Literal.eval, assignOf, Std.Internal.Sat.Literal.negate, List.contains_iff_mem]
  · simp [Literal.eval, assignOf, hl]

/-- **Every extension of a logged solution is a solution**: if `ρ` solves the constraints `cs`,
every assignment that makes the literals of `ρ` true satisfies them, whatever its values on the
variables `ρ` leaves unassigned. -/
theorem holds_of_solves_of_eval {ρ : List (Literal ℕ)} {cs : List PBConstr}
    (h : solves ρ cs = true) {τ : ℕ → Bool} (hτ : ∀ l ∈ ρ, Literal.eval τ l = true)
    {c : PBConstr} (hc : c ∈ cs) : c.Holds τ := by
  simp only [solves, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [Holds, lhs_eq_coeffSum_filter]
  exact (h.2 c hc).trans (coeffSum_filter_le fun t _ ht => hτ t.2 (by simpa using ht))

/-- **A logged solution is a solution**: if `ρ` solves the constraints `cs`, the assignment of
`ρ` satisfies them. -/
theorem holds_of_solves {ρ : List (Literal ℕ)} {cs : List PBConstr} (h : solves ρ cs = true)
    {c : PBConstr} (hc : c ∈ cs) : c.Holds (assignOf ρ) :=
  holds_of_solves_of_eval h (eval_assignOf_of_solves h) hc

/-! ### Soundness of `obju` -/

theorem Objective.holds_geGoal (σ : ℕ → Bool) (g h : Objective) :
    (g.geGoal h).Holds σ ↔ h.eval σ ≤ g.eval σ := by
  rw [Objective.geGoal, holds_fromLinear_iff, linVal_subLinear, Objective.eval, Objective.eval]
  omega

/-- **The objective update is sound**: on every solution of the core set, the new objective
equals the old one. -/
theorem objuCheck_sound {σ : ℕ → Bool} {core : List (ℕ × PBConstr)} {n n' : ℕ}
    {f f' : Objective} {items : List RedItem} (hcore : AllHold σ core)
    (h : objuCheck core n f f' items = some n') : f'.eval σ = f.eval σ := by
  obtain ⟨db', proved, hrun, hok⟩ := runGoals_match_eq_some h
  have hp := (runGoals_top hcore hrun).2.visible (scopeHolds_noScope σ false)
  simp only [Bool.and_eq_true] at hok
  have h1 := (Objective.holds_geGoal σ f' f).1 (objuCovered_holds hcore hp hok.1)
  have h2 := (Objective.holds_geGoal σ f f').1 (objuCovered_holds hcore hp hok.2)
  omega

/-! ### Preserved sets: soundness -/

/-- Two assignments have the same projection to `P` exactly when they agree on `P`. -/
theorem proj_eq_iff {P : List ℕ} {σ τ : ℕ → Bool} : proj P σ = proj P τ ↔ ∀ v ∈ P, σ v = τ v :=
  List.map_inj_left

/-- A witness that sets none of the variable `v` leaves its value alone. -/
private theorem Witness.apply_of_forall_ne {ω : Witness} {v : ℕ} (h : ∀ e ∈ ω, e.1 ≠ v)
    (σ : ℕ → Bool) : Witness.apply σ ω v = σ v := by
  have hfind : ω.find? (·.1 == v) = none := List.find?_eq_none.2 (by simpa using h)
  simp [Witness.apply, Witness.find, hfind]

/-- A witness that leaves the preserved variables alone keeps every projection to them. -/
theorem proj_apply_of_presFree {pres : Option (List ℕ)} {ω : Witness}
    (h : presFree pres ω = true) (σ : ℕ → Bool) :
    ∀ P ∈ pres, proj P (Witness.apply σ ω) = proj P σ := fun P hP =>
  proj_eq_iff.2 fun _ hx => Witness.apply_of_forall_ne (fun e he hex => by
    simp only [presFree, Option.all_eq_true, List.all_eq_true] at h
    simpa [hex, hx] using h P hP e he) σ

/-- **The preserved-aware redundance check is sound**: like `redCheckOn_sound`, and the repaired
assignment keeps the projection to the preserved set. -/
theorem redCheckP_sound {σ : ℕ → Bool} {pres : Option (List ℕ)} {obj : Option Objective}
    {ord : Option LoadedOrder} {db₀ gs : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr}
    {ω : Witness} {items : List RedItem} {qed : Option ℕ} (hL : ∀ L ∈ ord, L.Good)
    (hdb : AllHold σ db₀) (hgs : AllHold σ gs)
    (h : redCheckP pres obj ord db₀ gs n c ω items qed = some n') :
    ∃ τ, (τ = σ ∨ τ = Witness.apply σ ω) ∧ c.Holds τ ∧ AllHold τ gs ∧
      objValue obj τ ≤ objValue obj σ ∧ (∀ L ∈ ord, L.Le τ σ) ∧
      ∀ P ∈ pres, proj P τ = proj P σ := by
  simp only [redCheckP, Option.ite_none_right_eq_some] at h
  obtain ⟨τ, hτ, hall, hobj, hle⟩ := redCheckOn_sound hL hdb hgs h.2
  refine ⟨τ, hτ, (holds_normalize _ _).1 hall.head, hall.tail, hobj, hle, fun P hP => ?_⟩
  rcases hτ with rfl | rfl
  · rfl
  · exact proj_apply_of_presFree h.1 σ P hP

/-- **The solution-excluding constraint** holds exactly where the projection differs from that of
`ρ`. -/
theorem holds_exclusion (σ : ℕ → Bool) (P : List ℕ) (ρ : List (Literal ℕ)) :
    (exclusion P ρ).Holds σ ↔ proj P σ ≠ proj P (assignOf ρ) := by
  have key (Q : List ℕ) : 1 ≤ lhs σ (Q.map fun x => (1, (x, !assignOf ρ x))) ↔
      ∃ x ∈ Q, σ x ≠ assignOf ρ x := by
    induction Q with
    | nil => simp
    | cons x Q ih =>
      cases h1 : σ x <;> cases h2 : assignOf ρ x <;>
        simp [termVal, Literal.eval, h1, h2, ih]
  rw [Holds, exclusion, key]
  simp [proj, List.map_inj_left, List.mem_dedup]

/-- Agreement on `P` gives agreement on the preserved variables outside a shrunk set. -/
theorem proj_unshrunk_eq {P : List ℕ} (S : List ℕ) {σ τ : ℕ → Bool}
    (h : proj P σ = proj P τ) : proj (unshrunk P S) σ = proj (unshrunk P S) τ :=
  proj_eq_iff.2 fun v hv => proj_eq_iff.1 h v (List.mem_filter.1 hv).1

/-- Every shrunk variable of an admissible `shrunkOk` list is preserved and unassigned by `ρ`. -/
theorem shrunkOk_mem {ρ : List (Literal ℕ)} {P S : List ℕ} (h : shrunkOk ρ P S = true)
    {x : ℕ} (hx : x ∈ S) : x ∈ P ∧ (x, true) ∉ ρ ∧ (x, false) ∉ ρ := by
  simpa [shrunkOk, Bool.and_eq_true, List.contains_iff_mem, and_assoc] using
    List.all_eq_true.1 h x hx

/-- **The size of a logged subcube** is `2 ^ k` for the number `k` of distinct shrunk variables,
when they are preserved: VeriPB's `1 << shrunk.len()`, with the shrunk variables as a set. -/
theorem cubeSize_cube {ρ : List (Literal ℕ)} {P S : List ℕ} (h : ∀ x ∈ S, x ∈ P) :
    cubeSize (cube P S ρ) = 2 ^ S.dedup.length := by
  rw [cubeSize, cube, List.countP_map, List.countP_eq_length_filter]
  congr 1
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((List.nodup_dedup P).filter _)
    (List.nodup_dedup S)).2 fun x => ?_)
  by_cases hx : x ∈ S
  · simp [hx, h x hx]
  · simp [hx]

/-! ### Soundness of order definitions -/

/-- **The check of `#` goals is sound**: every goal holds under every solution of the
premises. -/
private theorem hashGoalsCheck_sound {σ : ℕ → Bool} {db : List (ℕ × PBConstr)} {n n' : ℕ}
    {gs : List PBConstr} {p : OrderProof} (hdb : AllHold σ db)
    (h : hashGoalsCheck db n gs p = some n') : ∀ G ∈ gs, G.Holds σ := by
  obtain ⟨db', proved, hrun, hok⟩ := runGoals_match_eq_some h
  obtain ⟨hall, hp⟩ := runGoals_top hdb hrun
  replace hp := hp.visible (scopeHolds_noScope σ false)
  cases hq : p.qed with
  | some q => simp [hq, hashGoalsOk, hall.not_namesContra] at hok
  | none =>
    simp only [hq, hashGoalsOk, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    exact fun G hG => (hok G hG).elim holds_of_normalize_degree_eq_zero hp.holds

private theorem holds_orLit (σ : ℕ → Bool) (l : Literal ℕ) (c : PBConstr) :
    (orLit l c).Holds σ ↔ Literal.eval σ l = true ∨ c.Holds σ := by
  cases h : Literal.eval σ l <;> simp [orLit, Holds, termVal, h]

/-- **The goals of a change of the preserved set are sound**: the variables of `C` (normalized)
are preserved and are not `x`, and on every solution of the core set, `x` holds exactly when `C`
does. -/
theorem presChangeCheck_sound {core : List (ℕ × PBConstr)} {n n' : ℕ} {P : List ℕ} {x : ℕ}
    {c : PBConstr} {items : List RedItem} (h : presChangeCheck core n P x c items = some n') :
    (∀ t ∈ c.normalize.terms, termVar t ∈ P ∧ termVar t ≠ x) ∧
      ∀ τ, AllHold τ core → (τ x = true ↔ c.Holds τ) := by
  simp only [presChangeCheck, Option.ite_none_right_eq_some] at h
  refine ⟨fun t ht => by simpa using List.all_eq_true.1 h.1 t ht, fun τ hτ => ?_⟩
  have hg := hashGoalsCheck_sound hτ h.2
  have h1 := (holds_orLit τ _ _).1 (hg (orLit (x, false) c.normalize) (by simp [presGoals]))
  have h2 := (holds_orLit τ _ _).1 (hg (orLit (x, true) c.negate) (by simp [presGoals]))
  grind [Literal.eval, holds_normalize, holds_negate]

/-- **A change of the preserved set keeps the projections in correspondence**: if
`preserved_add x : C` or `preserved_rm x : C` checks against the core set, then on the solutions
of the core set the projections to the old and to the new preserved set determine each other,
since `x ⇔ C` there and `C` mentions only variables of both. -/
theorem proj_eq_iff_of_presChangeCheck {core : List (ℕ × PBConstr)} {n n' : ℕ} {P : List ℕ}
    {x : ℕ} {c : PBConstr} {items : List RedItem}
    (hchk : presChangeCheck core n P x c items = some n')
    (add : Bool) {a b : ℕ → Bool} (ha : AllHold a core) (hb : AllHold b core) :
    proj P a = proj P b ↔
      proj (if add then P.insert x else P.filter (· != x)) a =
        proj (if add then P.insert x else P.filter (· != x)) b := by
  obtain ⟨hvars, hiff⟩ := presChangeCheck_sound hchk
  have hx (hag : ∀ v ∈ P, v ≠ x → a v = b v) : a x = b x := by
    have hC : c.Holds a ↔ c.Holds b := by
      rw [← holds_normalize, ← holds_normalize b]
      exact holds_congr fun t ht => hag _ (hvars t ht).1 (hvars t ht).2
    exact Bool.eq_iff_iff.2 ((hiff a ha).trans (hC.trans (hiff b hb).symm))
  cases add <;> simp only [proj_eq_iff, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
    bne_iff_ne, List.mem_insert_iff] <;> grind

/-- Assigning `ks₁ ++ ks₂` the values `bs₁ ++ bs₂` assigns `ks₁` the values `bs₁` first. -/
private theorem assignOn_append {ks₁ bs₁ : List _} (h : ks₁.length = bs₁.length)
    (ks₂ : List ℕ) (bs₂ : List Bool) (d : ℕ → Bool) :
    assignOn (ks₁ ++ ks₂) (bs₁ ++ bs₂) d = assignOn ks₁ bs₁ (assignOn ks₂ bs₂ d) := by
  funext j
  induction ks₁ generalizing bs₁ with
  | nil => cases bs₁ <;> grind [assignOn]
  | cons k ks ih => cases bs₁ <;> grind [assignOn]

/-- At a variable where two default assignments agree, so do their assignments of `ks`. -/
private theorem assignOn_congr_at {ks : List ℕ} {bs : List Bool} {d d' : ℕ → Bool} {j : ℕ}
    (h : d j = d' j) : assignOn ks bs d j = assignOn ks bs d' j := by
  fun_induction assignOn ks bs d j <;> grind [assignOn]

/-- The values of the variables of an order at `O.inst x y ρ`. -/
private theorem Order.map_inst {O : Order} (hnd : O.vars.Nodup) {x y ρ : List Bool}
    (hx : x.length = O.left.length) (hy : y.length = O.right.length)
    (hρ : ρ.length = O.aux.length) :
    O.left.map (O.inst x y ρ) = x ∧ O.right.map (O.inst x y ρ) = y ∧
      O.aux.map (O.inst x y ρ) = ρ := by
  have hm := map_assignOn hnd (bs := x ++ y ++ ρ) (by simp [Order.vars, hx, hy, hρ]) fun _ => false
  rw [Order.vars, assignOn_append (by simp [hx, hy]), assignOn_append hx.symm,
    List.map_append, List.map_append] at hm
  obtain ⟨h₁, h₃⟩ := List.append_inj hm (by simp [hx, hy])
  obtain ⟨h₁, h₂⟩ := List.append_inj h₁ (by simp [hx])
  exact ⟨h₁, h₂, h₃⟩

/-- Off the auxiliary variables, `O.inst x y ρ` does not depend on `ρ`. -/
private theorem Order.inst_agree (O : Order) (x y ρ ρ' : List Bool) {v : ℕ} (hv : v ∉ O.aux) :
    O.inst x y ρ v = O.inst x y ρ' v :=
  assignOn_congr_at (assignOn_congr_at (by rw [assignOn_of_not_mem hv, assignOn_of_not_mem hv]))

/-- **A checked specification derivation is sound**: if every assignment agrees, off the
auxiliary variables, with a solution of the database `db`, then every assignment agrees, off them,
with a solution of `db` and of the derived constraints `cs`. Each `red` step repairs a solution by
a witness that sets only auxiliary variables (CakePB's `check_spec_is_spec`). -/
private theorem Order.specCheckFrom_sound {O : Order} :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (cs : List PBConstr) (ps : List SpecStep),
      O.specCheckFrom db n cs ps = true →
      (∀ σ : ℕ → Bool, ∃ σ' : ℕ → Bool, (∀ v ∉ O.aux, σ' v = σ v) ∧ AllHold σ' db) →
      ∀ σ : ℕ → Bool, ∃ σ' : ℕ → Bool, (∀ v ∉ O.aux, σ' v = σ v) ∧ AllHold σ' db ∧
        ∀ c ∈ cs, c.Holds σ'
  | _, _, [], [], _, h, σ => (h σ).imp fun _ ⟨h₁, h₂⟩ => ⟨h₁, h₂, by simp⟩
  | db, n, c :: cs, p :: ps, hchk, h, σ => by
    simp only [Order.specCheckFrom, Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨hsupp, hchk⟩ := hchk
    split at hchk <;> try cases hchk
    rename_i n' hred
    have hstep (σ : ℕ → Bool) : ∃ σ' : ℕ → Bool, (∀ v ∉ O.aux, σ' v = σ v) ∧
        AllHold σ' ((if p.sub.isSome then n' else n, c.normalize) :: db) := by
      obtain ⟨σ₁, hag₁, h₁⟩ := h σ
      obtain ⟨τ, hτ, hall, -⟩ := redCheckOn_sound (by simp) h₁ h₁ hred
      refine ⟨τ, ?_, AllHold.cons hall.head hall.tail⟩
      rcases hτ with rfl | rfl
      · exact hag₁
      · exact fun v hv => (Witness.apply_of_forall_ne (by grind) σ₁).trans (hag₁ v hv)
    obtain ⟨σ', hag, hall, hcs⟩ := Order.specCheckFrom_sound _ _ cs ps hchk hstep σ
    exact ⟨σ', hag, hall.tail, List.forall_mem_cons.2 ⟨(holds_normalize _ c).1 hall.head, hcs⟩⟩
  | _, _, [], _ :: _, h, _, _ => by simp [Order.specCheckFrom] at h
  | _, _, _ :: _, [], h, _, _ => by simp [Order.specCheckFrom] at h

private theorem Order.holds_specC_posVals {O : Order} (hwf : O.wellFormed = true)
    {u v a : List ℕ} {x y ρ : List Bool} {σ : ℕ → Bool}
    (hu : u.map σ = x) (hv : v.map σ = y) (ha : a.map σ = ρ)
    (hx : x.length = O.left.length) (hy : y.length = O.left.length)
    (hρ : ρ.length = O.aux.length) :
    (∀ G ∈ O.specC (posVals u) (posVals v) (posVals a), G.Holds σ) ↔
      ∀ S ∈ O.spec, S.Holds (O.inst x y ρ) := by
  rw [Order.holds_specC hwf (by simpa [posVals, ← hu] using hx)
    (by simpa [posVals, ← hv, (Order.wellFormed_iff.1 hwf).1] using hy)
    (by simpa [posVals, ← ha] using hρ),
    map_eval_posVals, map_eval_posVals, map_eval_posVals, hu, hv, ha]

private theorem Order.holds_instC_posVals {O : Order} (hwf : O.wellFormed = true)
    {u v a : List ℕ} {x y ρ : List Bool} {σ : ℕ → Bool}
    (hu : u.map σ = x) (hv : v.map σ = y) (ha : a.map σ = ρ)
    (hx : x.length = O.left.length) (hy : y.length = O.left.length)
    (hρ : ρ.length = O.aux.length) :
    (∀ G ∈ O.instC (posVals u) (posVals v) (posVals a), G.Holds σ) ↔
      ∀ D ∈ O.defn, D.Holds (O.inst x y ρ) := by
  rw [Order.holds_instC hwf (by simpa [posVals, ← hu] using hx)
    (by simpa [posVals, ← hv, (Order.wellFormed_iff.1 hwf).1] using hy)
    (by simpa [posVals, ← ha] using hρ),
    map_eval_posVals, map_eval_posVals, map_eval_posVals, hu, hv, ha]

/-- **A passing `def_order` check gives a good order**: a specification, and a preorder on the
vectors as long as its left variables (and so, loaded over as many literals, a preorder on
assignments, `Cslib.Logic.PL.VeriPB.LoadedOrder.isPreorder`). -/
theorem Order.good_of_defCheck {O : Order} {sp : List SpecStep} {w : TransVars}
    {trans refl : OrderProof} (h : O.defCheck sp w trans refl = true) : O.Good := by
  obtain ⟨⟨hwf, hsp⟩, h⟩ := by simpa only [Order.defCheck, Bool.and_eq_true] using h
  split at h <;> try cases h
  rename_i n htr
  obtain ⟨hlr, hnd, -⟩ := Order.wellFormed_iff.1 hwf
  have hspec (x y : List Bool) : ∃ ρ : List Bool, ρ.length = O.aux.length ∧
      ∀ S ∈ O.spec, S.Holds (O.inst x y ρ) := by
    obtain ⟨σ', hag, -, hS⟩ := Order.specCheckFrom_sound [] 1 O.spec sp hsp
      (fun σ => ⟨σ, fun _ _ => rfl, by simp [AllHold]⟩) (O.inst x y [])
    refine ⟨O.aux.map σ', by simp, fun S hS' => (holds_congr fun t _ => ?_).1 (hS S hS')⟩
    by_cases ha : termVar t ∈ O.aux
    · have hd := (List.nodup_append.1 hnd).2.2
      rw [Order.inst, assignOn_of_not_mem (by grind), assignOn_of_not_mem (by grind),
        assignOn_map_self ha]
    · rw [O.inst_agree x y (O.aux.map σ') [] ha, hag _ ha]
  refine ⟨hwf, hspec, fun x hx => ?_, fun x y z hx hy hz hxy hyz => ?_⟩
  · obtain ⟨ρ, hρ, hS⟩ := hspec x x
    obtain ⟨hu, -, ha⟩ := Order.map_inst hnd hx (by rw [hx, hlr]) hρ
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 h
    have hg := hashGoalsCheck_sound (σ := O.inst x x ρ)
      (allHold_pushAll [] n _ (by simp [AllHold])
        (holds_map_normalize ((O.holds_specC_posVals hwf hu hu ha hx hx hρ).2 hS))) hn'
    exact (O.le_iff _ _).2 ⟨ρ, hρ, List.forall_mem_append.2
      ⟨hS, (O.holds_instC_posVals hwf hu hu ha hx hx hρ).1 hg⟩⟩
  · obtain ⟨ρ₁, hρ₁, h₁⟩ := (O.le_iff _ _).1 hxy
    obtain ⟨ρ₂, hρ₂, h₂⟩ := (O.le_iff _ _).1 hyz
    obtain ⟨ρ₃, hρ₃, h₃⟩ := hspec x z
    obtain ⟨h₁s, h₁d⟩ := List.forall_mem_append.1 h₁
    obtain ⟨h₂s, h₂d⟩ := List.forall_mem_append.1 h₂
    simp only [Order.transCheck, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at htr
    obtain ⟨⟨⟨⟨hwl, hb⟩, hc⟩, hK⟩, htr⟩ := htr
    have hm := map_assignOn hK (bs := x ++ y ++ ρ₁ ++ z ++ ρ₂ ++ ρ₃) (by grind [Order.vars])
      fun _ => false
    generalize assignOn _ _ _ = γ at hm
    simp only [Order.vars, List.map_append] at hm
    obtain ⟨hm, hcm⟩ := List.append_inj hm (by grind)
    obtain ⟨hm, hbm⟩ := List.append_inj hm (by grind)
    obtain ⟨hm, hwm⟩ := List.append_inj hm (by grind)
    obtain ⟨hm, ham⟩ := List.append_inj hm (by grind)
    obtain ⟨hum, hvm⟩ := List.append_inj hm (by grind)
    have hg := hashGoalsCheck_sound (allHold_initDb (σ := γ) (by
      simp only [List.forall_mem_append]
      exact ⟨⟨⟨⟨(O.holds_specC_posVals hwf hum hvm ham hx hy hρ₁).2 h₁s,
        (O.holds_specC_posVals hwf hvm hwm hbm hy hz hρ₂).2 h₂s⟩,
        (O.holds_specC_posVals hwf hum hwm hcm hx hz hρ₃).2 h₃⟩,
        (O.holds_instC_posVals hwf hum hvm ham hx hy hρ₁).2 h₁d⟩,
        (O.holds_instC_posVals hwf hvm hwm hbm hy hz hρ₂).2 h₂d⟩)) htr
    exact (O.le_iff _ _).2 ⟨ρ₃, hρ₃, List.forall_mem_append.2
      ⟨h₃, (O.holds_instC_posVals hwf hum hwm hcm hx hz hρ₃).1 hg⟩⟩

/-! ### Soundness of `dom` -/

/-- A passing dominance check verifies that its witness leaves preserved variables alone. -/
theorem presFree_of_domCheck {pres : Option (List ℕ)} {obj : Option Objective}
    {L : LoadedOrder} {db core : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr} {ω : Witness}
    {items : List RedItem} {qed : Option ℕ}
    (h : domCheck pres obj L db core n c ω items qed = some n') : presFree pres ω = true := by
  simp only [domCheck, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
  exact h.1.1

/-- **The dominance check is sound**: an assignment `σ` satisfying the database and its core set
but not `C` is mapped by the witness to an assignment satisfying the core set, strictly below `σ`
in the loaded order, and with no larger objective value. The goals proved in a scope hold because
the auxiliary variables are fresh: `σ` can be given values of them satisfying `S⪯(z↾ω, z, a)`,
and, were `σ ⪯ σ ∘ ω`, values satisfying `S⪯(z, z↾ω, a)` and `O⪯(z, z↾ω, a)` (CakePB's
`good_aspo_dominance`). -/
theorem domCheck_sound {σ : ℕ → Bool} {pres : Option (List ℕ)} {obj : Option Objective}
    {L : LoadedOrder} {db core : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr} {ω : Witness}
    {items : List RedItem} {qed : Option ℕ} (hL : L.Good) (hdb : AllHold σ db)
    (hcore : AllHold σ core) (hc : ¬ c.Holds σ)
    (h : domCheck pres obj L db core n c ω items qed = some n') :
    AllHold (Witness.apply σ ω) core ∧ L.Le (Witness.apply σ ω) σ ∧
      ¬ L.Le σ (Witness.apply σ ω) ∧ objValue obj (Witness.apply σ ω) ≤ objValue obj σ := by
  simp only [domCheck, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
  obtain ⟨⟨-, hfresh⟩, h⟩ := h
  obtain ⟨db', proved, hrun, hok⟩ := runGoals_match_eq_some h
  cases qed with
  | some q =>
    simp [domOk,
      (runGoals_top (AllHold.cons ((holds_negate σ c).2 hc) hdb) hrun).1.not_namesContra] at hok
  | none =>
  simp only [domOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hgeq, hle⟩, hsub⟩ := hok
  have hω := LoadedOrder.fresh_imageAvoids hfresh
  obtain ⟨ρ, -, hspec⟩ := L.exists_leSpec hL hω σ
  obtain ⟨hdb', hcore', hneg', -, hcoreback, hobjback, hleback⟩ :=
    LoadedOrder.fresh_assignOn hL hfresh hdb hcore hc ρ
  have hp' := (runGoals_top (AllHold.cons hneg' hdb') hrun).2.visible (b := false)
    fun _ hS => Option.some.inj hS ▸ holds_map_normalize hspec
  obtain ⟨hcoreτ, hobjτ⟩ := substCovered_sound hdb' hcore' hp' hneg' hsub
  refine ⟨hcoreback hcoreτ,
    hleback (LoadedOrder.le_apply_of_holds hL hspec fun G hG =>
      goalCovered_holds hdb' hp' hneg' (hle G hG)),
    fun hge => ?_, hobjback hobjτ⟩
  obtain ⟨ρ', -, hG⟩ := LoadedOrder.exists_ge_of_le hL hω hge
  obtain ⟨hdb'', -, hneg'', -⟩ := LoadedOrder.fresh_assignOn hL hfresh hdb hcore hc ρ'
  have hp₁ := (runGoals_top (AllHold.cons hneg'' hdb'') hrun).2.visible (b := true)
    fun _ hS => Option.some.inj hS ▸
      holds_map_normalize fun G hGm => hG G (List.mem_append_left _ hGm)
  exact hp₁ _ (List.contains_iff_mem.1 hgeq)
    (holds_map_normalize fun G hGm => hG G (List.mem_append_right _ hGm))

/-- **CakePB's `sat_obj_po`** for the preserved set `pres`, the loaded order `L` and the
objective `obj`: every solution `τ` of `C` gives a solution of `D` below `τ` in the order, of no
larger objective value, and with the same projection to the preserved set. -/
def SatObjPo (pres : Option (List ℕ)) (L : LoadedOrder) (obj : Option Objective)
    (C D : List (ℕ × PBConstr)) : Prop :=
  ∀ τ, AllHold τ C → ∃ τ', AllHold τ' D ∧ L.Le τ' τ ∧ objValue obj τ' ≤ objValue obj τ ∧
    ∀ P ∈ pres, proj P τ' = proj P τ

theorem satObjPo_iff {pres : Option (List ℕ)} {L : LoadedOrder} {obj : Option Objective}
    {C D : List (ℕ × PBConstr)} :
    SatObjPo pres L obj C D ↔
      ∀ τ, AllHold τ C → ∃ τ', AllHold τ' D ∧ L.Le τ' τ ∧ objValue obj τ' ≤ objValue obj τ ∧
        ∀ P ∈ pres, proj P τ' = proj P τ := by rfl

/-- `C` gives back itself, by reflexivity. -/
theorem SatObjPo.refl {pres : Option (List ℕ)} {L : LoadedOrder} {obj : Option Objective}
    {C D : List (ℕ × PBConstr)} (hL : L.Good) (h : ∀ τ, AllHold τ C → AllHold τ D) :
    SatObjPo pres L obj C D := fun τ hτ => ⟨τ, h τ hτ, hL.le_refl τ, le_rfl, fun _ _ => rfl⟩

/-- **Dominance-based strengthening is sound** (§5.4.2; CakePB's `dominance_conf_valid`): if every
solution of the core set `C` gives a solution of the database `D` below it, and the witness maps
every solution of `D` violating `c` to a solution of `C` strictly below it in the loaded order,
with no larger objective value, then every solution of `C` gives a solution of `D` and `c` below
it. The witness is applied repeatedly; this terminates because the strict part of the order is
well founded (`Cslib.Logic.PL.VeriPB.LoadedOrder.wellFounded`). -/
theorem SatObjPo.dom {pres : Option (List ℕ)} {L : LoadedOrder} {obj : Option Objective}
    {C D : List (ℕ × PBConstr)} {c : PBConstr} {ω : Witness} (m : ℕ) (hL : L.Good)
    (h : SatObjPo pres L obj C D) (hfree : presFree pres ω = true)
    (hdom : ∀ σ, AllHold σ D → ¬ c.Holds σ → AllHold (Witness.apply σ ω) C ∧
      L.Le (Witness.apply σ ω) σ ∧ ¬ L.Le σ (Witness.apply σ ω) ∧
      objValue obj (Witness.apply σ ω) ≤ objValue obj σ) :
    SatObjPo pres L obj C ((m, c.normalize) :: D) := fun τ => by
  induction τ using (L.wellFounded hL).induction with
  | _ τ ih =>
  intro hτ
  obtain ⟨τ₁, h₁, hle₁, hobj₁, hp₁⟩ := h τ hτ
  by_cases hc : c.Holds τ₁
  · exact ⟨τ₁, AllHold.cons ((holds_normalize _ _).2 hc) h₁, hle₁, hobj₁, hp₁⟩
  obtain ⟨h₂, hle₂, hnle₂, hobj₂⟩ := hdom τ₁ h₁ hc
  have hlt : L.Le (Witness.apply τ₁ ω) τ ∧ ¬ L.Le τ (Witness.apply τ₁ ω) :=
    ⟨hL.le_trans hle₂ hle₁, fun h' => hnle₂ (hL.le_trans hle₁ h')⟩
  obtain ⟨τ₃, h₃, hle₃, hobj₃, hp₃⟩ := ih _ hlt h₂
  exact ⟨τ₃, h₃, hL.le_trans hle₃ hlt.1, hobj₃.trans (hobj₂.trans hobj₁), fun P hP =>
    (hp₃ P hP).trans ((proj_apply_of_presFree hfree τ₁ P hP).trans (hp₁ P hP))⟩

/-! ### The numbering only advances -/

private theorem le_pushAll :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (ps : List PBConstr), n ≤ (pushAll db n ps).2
  | _, _, [] => le_rfl
  | _, n, _ :: ps => (Nat.le_succ n).trans (le_pushAll _ (n + 1) ps)

private theorem runGoals_le {goal : GoalId → Option (List PBConstr)}
    {scope : Bool → Option (List PBConstr)} {cur : Option Bool}
    {db db' : List (ℕ × PBConstr)} {n n' : ℕ} {items : List RedItem} {proved proved' : List Tagged}
    (h : runGoals goal scope cur db n items proved = some (db', n', proved')) : n ≤ n' :=
  runGoals_induct (R := fun _ _ n _ _ n' _ => n ≤ n')
    ⟨fun _ _ _ _ => Nat.le_refl _, Nat.le_trans, fun h => runStep_le _ _ _ _ _ h,
      fun h₂ _ => (le_pushAll _ _ _).trans (runSteps_le _ _ _ _ _ h₂),
      fun _ ih => (le_pushAll _ _ _).trans ih⟩
    cur db n items proved db' n' proved' h

private theorem runGoals_match_le {goal : GoalId → Option (List PBConstr)}
    {scope : Bool → Option (List PBConstr)} {db : List (ℕ × PBConstr)} {n n' : ℕ}
    {items : List RedItem} {p : List (ℕ × PBConstr) × ℕ × List Tagged → Bool}
    (h : ((runGoals goal scope none db n items []).bind fun a =>
      if p a then some a.2.1 else none) = some n') : n ≤ n' :=
  let ⟨_, _, hrun, _⟩ := runGoals_match_eq_some h
  runGoals_le hrun

/-- The numbering advances across `redCheckP`. -/
theorem redCheckP_le {pres : Option (List ℕ)} {obj : Option Objective}
    {ord : Option LoadedOrder} {db₀ gs : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr}
    {ω : Witness} {items : List RedItem} {q : Option ℕ}
    (h : redCheckP pres obj ord db₀ gs n c ω items q = some n') : n ≤ n' := by
  simp only [redCheckP, redCheckOn, Option.ite_none_right_eq_some] at h
  exact (Nat.le_succ n).trans (runGoals_match_le h.2)

/-- The numbering advances across `domCheck`. -/
theorem domCheck_le {pres : Option (List ℕ)} {obj : Option Objective} {L : LoadedOrder}
    {db core : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr} {ω : Witness}
    {items : List RedItem} {q : Option ℕ}
    (h : domCheck pres obj L db core n c ω items q = some n') : n ≤ n' := by
  simp only [domCheck, Option.ite_none_right_eq_some] at h
  exact (Nat.le_succ n).trans (runGoals_match_le h.2)

/-- The numbering advances across `objuCheck`. -/
theorem objuCheck_le {core : List (ℕ × PBConstr)} {n n' : ℕ} {f f' : Objective}
    {items : List RedItem} (h : objuCheck core n f f' items = some n') : n ≤ n' :=
  runGoals_match_le h

/-- The numbering advances across `presChangeCheck`. -/
theorem presChangeCheck_le {core : List (ℕ × PBConstr)} {n n' : ℕ} {P : List ℕ}
    {x : ℕ} {c : PBConstr} {items : List RedItem}
    (h : presChangeCheck core n P x c items = some n') : n ≤ n' := by
  simp only [presChangeCheck, hashGoalsCheck, Option.ite_none_right_eq_some] at h
  exact runGoals_match_le h.2

end VeriPB

end Cslib.Logic.PL

end
