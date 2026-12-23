/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.DynamicProgramming
public import CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm

/-!
# Shared dynamic-program proof-logging primitives

Generic infrastructure shared by the Boolean knapsack dynamic program (`KnapsackDP`), the knapsack
propagator (`KnapsackPropagator`), and the two-equality knapsack propagator (`KnapsackTrick`,
`KnapsackTrickProof`):

* clauses (`clause`), association-list lookup (`lookupId`, `dlook`), and partial-sum constraints
  (`Inst.bit`, `Inst.tot`, `Inst.part`, `Inst.sumTerms`, `Inst.dimC`);
* slack identities for reification halves and transition/final-layer additions (`Inst.slack_fwd`,
  `Inst.trans_gen`, `Inst.final_dim`);
* database monotonicity (`Inst.Sub`), step/reification execution (`Inst.RunBase`,
  `Inst.runTop_push_step`, `Inst.runTop_push_reify`, `Inst.holds_of_runTop`), and RUP clause
  helpers (`Inst.rup_clause`, `Inst.rup_alo_clause`, `Inst.rup_dead_clause`,
  `Inst.rup_dead_succ_clause`, `Inst.rup_rem_clause`);
* computable backward/removal emitters (`emitDeadLayer`, `emitBackAll`, `emitRemLayer`) and generic
  specifications for list, forward-pass, backward-pass, dead-layer, and removal-layer emitters
  (`Inst.DPLayOk`, `Inst.DPChain`, `Inst.DPBackAt`, `Inst.emitFwd_spec`, `Inst.emitBackAll_spec`,
  `Inst.emitDeadLayer_spec`, `Inst.emitRemLayer_spec`).
-/

public section

namespace Cslib.Logic.PL.VeriPB.Knapsack

open PBConstr

/-- The clause of a list of literals. -/
@[expose] def clause (ls : List (Literal ℕ)) : PBConstr := ⟨ls.map ((1, ·)), 1⟩

/-- The number recorded for `x` in a list of pairs, `0` if none. -/
@[expose] def lookupId {α : Type} [BEq α] (l : List (α × ℕ)) (x : α) : ℕ :=
  ((l.find? (·.1 == x)).map (·.2)).getD 0

/-- The entry for `S` of a list of pairs. -/
abbrev dlook (dl : List (ℕ × ℕ)) (S : ℕ) : ℕ := lookupId dl S

/-- Refutes each node in `os` whose outgoing choices all leave `A`, deriving `D ⇒ ¬S` by RUP
from the target refutations `dl` and the node's successor clause. -/
@[expose] def emitDeadLayer {Out Tr Choice St : Type*} [DecidableEq St]
    (negD : List (Literal ℕ)) (choices : List Choice) (outU : Out → ℕ) (outSt : Out → St)
    (outTr : Out → List Tr) (trTgtS : Tr → ℕ) (outSucc : Out → ℕ) (step : St → Choice → St)
    (A : List St) (dl : List (ℕ × ℕ)) : ProofLog → List Out → ProofLog × List (ℕ × ℕ)
  | e, [] => (e, [])
  | e, o :: os =>
    if choices.any (fun b => step (outSt o) b ∈ A) then
      emitDeadLayer negD choices outU outSt outTr trTgtS outSucc step A dl e os
    else
      let r := emitDeadLayer negD choices outU outSt outTr trTgtS outSucc step A dl
        (e.push [.step (.rup (clause (negD ++ [(outU o, false)]))
          (.neg :: (outTr o).map (fun x => .id (lookupId dl (trTgtS x))) ++
            [.id (outSucc o)]))] 1 0) os
      (r.1, (outU o, e.next) :: r.2)

/-- Runs the backward pass over the layers `rs`, latest first, propagating alive states and
dead-state refutations backwards. -/
@[expose] def emitBackAll {Choice Layer Node Out Back St : Type*} [DecidableEq St]
    (layerIdx : Layer → ℕ) (layerNodes : Layer → List Node) (layerOuts : Layer → List Out)
    (nodeSt : Node → St) (choices : ℕ → List Choice) (step : ℕ → St → Choice → St)
    (deadLayer : ℕ → List St → List (ℕ × ℕ) → ProofLog → List Out → ProofLog × List (ℕ × ℕ))
    (mkBack : Layer → List St → List (ℕ × ℕ) → Back) :
    ProofLog → List St → List (ℕ × ℕ) → List Layer → ProofLog × List Back
  | e, _, _, [] => (e, [])
  | e, A, dl, r :: rs =>
    let d := deadLayer (layerIdx r) A dl e (layerOuts r)
    let A' := ((layerNodes r).map nodeSt).filter fun st =>
      (choices (layerIdx r)).any fun b => step (layerIdx r) st b ∈ A
    let q := emitBackAll layerIdx layerNodes layerOuts nodeSt choices step deadLayer mkBack
      d.1 A' d.2 rs
    (q.1, mkBack r A dl :: q.2)

/-- Emits value-removal clauses `D ⇒ lit b` for each value `b` whose transitions from every node
of the layer leave `A`. -/
@[expose] def emitRemLayer {Out Val OutRec St : Type*} [DecidableEq St]
    (negD : List (Literal ℕ)) (outs : List Out) (alo : ℕ) (A : List St) (dl : List (ℕ × ℕ))
    (outSt : Out → St) (tgtS : Out → Val → ℕ) (tauOf : Out → Val → ℕ)
    (step : St → Val → St) (lit : Val → Literal ℕ) (mkOut : Val → ℕ → OutRec) :
    ProofLog → List Val → ProofLog × List OutRec
  | e, [] => (e, [])
  | e, b :: bs =>
    if outs.all (fun o => step (outSt o) b ∉ A) then
      let hs := .neg :: outs.map (fun o => .id (lookupId dl (tgtS o b))) ++
        outs.map (fun o => .id (tauOf o b)) ++ [.id alo]
      let q := emitRemLayer negD outs alo A dl outSt tgtS tauOf step lit mkOut
        (e.push [.step (.rup (clause (negD ++ [lit b])) hs)] 1 0) bs
      (q.1, mkOut b e.next :: q.2)
    else
      emitRemLayer negD outs alo A dl outSt tgtS tauOf step lit mkOut e bs

namespace Inst

/-! ### Partial sums and states -/

/-- `a` if `b = pol`, and `0` otherwise. -/
@[expose] def bit (b pol : Bool) (a : ℕ) : ℕ := if b = pol then a else 0

/-- `∑_{j<i} aⱼ`. -/
@[expose] def tot (a : ℕ → ℕ) (i : ℕ) : ℕ := ((List.range i).map a).sum

/-- `∑_{j<i} aⱼ [σ j = pol]`. -/
def part (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) (i : ℕ) : ℕ :=
  ((List.range i).map fun j => bit (σ j) pol (a j)).sum

theorem part_def (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) (i : ℕ) :
    part σ a pol i = ((List.range i).map fun j => bit (σ j) pol (a j)).sum := by rfl

/-- The terms `aⱼ ℓⱼ` for `j < i` with `aⱼ > 0`, `ℓⱼ` the literal `(j, pol)`. -/
@[expose] def sumTerms (a : ℕ → ℕ) (pol : Bool) (i : ℕ) : List (ℕ × Literal ℕ) :=
  (List.range i).filterMap fun j => if a j = 0 then none else some (a j, (j, pol))

/-- The partial sum constraint `∑_{j<i} aⱼ ℓⱼ ≥ d`. -/
@[expose] def dimC (a : ℕ → ℕ) (pol : Bool) (i d : ℕ) : PBConstr := ⟨sumTerms a pol i, d⟩

/-- A state: the weight taken so far and the profit left out so far. -/
abbrev St := ℕ × ℕ

@[scoped grind =]
theorem part_succ (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) (i : ℕ) :
    part σ a pol (i + 1) = part σ a pol i + bit (σ i) pol (a i) := by
  simp [part, List.range_succ]

theorem tot_succ (a : ℕ → ℕ) (i : ℕ) : tot a (i + 1) = tot a i + a i := by
  simp [tot, List.range_succ]

theorem part_add_part (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) (i : ℕ) :
    part σ a pol i + part σ a (!pol) i = tot a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [part_succ, part_succ, tot_succ, ← ih]
    cases σ i <;> cases pol <;> simp [bit] <;> omega

theorem part_const (a : ℕ → ℕ) (pol : Bool) (i : ℕ) :
    part (fun _ => pol) a pol i = tot a i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [part_succ, tot_succ, bit, ih]

theorem part_congr {σ τ : ℕ → Bool} {i : ℕ} (h : ∀ j < i, σ j = τ j) (a : ℕ → ℕ)
    (pol : Bool) : part σ a pol i = part τ a pol i :=
  congrArg List.sum (List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj)])

theorem part_mono (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) {i m : ℕ} (h : i ≤ m) :
    part σ a pol i ≤ part σ a pol m := by
  induction m with
  | zero => rw [Nat.le_zero.1 h]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · have := ih (Nat.lt_succ_iff.1 h')
      grind
    · rfl

theorem lhs_sumTerms (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) (i : ℕ) :
    lhs σ (sumTerms a pol i) = part σ a pol i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [part_succ, ← ih, sumTerms, List.range_succ, List.filterMap_append,
      List.filterMap_cons, List.filterMap_nil, lhs_append]
    split_ifs with h
    · simp [bit, h]
    · cases hσ : σ i <;> cases pol <;> simp [termVal, bit, hσ]

theorem vars_sumTerms {a : ℕ → ℕ} {pol : Bool} {i x : ℕ}
    (h : x ∈ (sumTerms a pol i).map termVar) : x < i := by
  simp only [sumTerms, List.mem_map, List.mem_filterMap, List.mem_range] at h
  obtain ⟨_, ⟨j, hj, ht⟩, rfl⟩ := h
  split_ifs at ht
  cases ht
  simpa using hj

scoped grind_pattern vars_sumTerms => x ∈ (sumTerms a pol i).map termVar

theorem nodup_sumTerms (a : ℕ → ℕ) (pol : Bool) (i : ℕ) :
    ((sumTerms a pol i).map termVar).Nodup := by
  induction i with
  | zero => simp [sumTerms]
  | succ i ih =>
    have hstep : sumTerms a pol (i + 1) = sumTerms a pol i ++
        (if a i = 0 then [] else [(a i, (i, pol))]) := by
      simp only [sumTerms, List.range_succ, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil]
      split_ifs <;> rfl
    rw [hstep, List.map_append, List.nodup_append]
    refine ⟨ih, by split_ifs <;> simp, fun x hx y hy => ?_⟩
    split_ifs at hy <;> simp at hy
    grind

theorem vars_dimC {a : ℕ → ℕ} {pol : Bool} {i d x : ℕ} (h : x ∈ (dimC a pol i d).vars) :
    x < i := vars_sumTerms h

scoped grind_pattern vars_dimC => x ∈ (dimC a pol i d).vars

theorem holds_dimC (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) (i d : ℕ) :
    (dimC a pol i d).Holds σ ↔ d ≤ part σ a pol i := by
  simp [Holds, dimC, lhs_sumTerms]

theorem holds_clause (σ : ℕ → Bool) (ls : List (Literal ℕ)) :
    (clause ls).Holds σ ↔ ∃ l ∈ ls, Literal.eval σ l = true := by
  simp only [clause, Holds, lhs, List.map_map]
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.mem_cons,
      exists_eq_or_imp, ← ih]
    cases h : Literal.eval σ l <;> simp [termVal, h]

/-- The negation of a clause holds when its literals are all false. -/
private theorem holds_negate_clause (σ : ℕ → Bool) (ls : List (Literal ℕ)) :
    (clause ls).negate.Holds σ → Consistent σ (ls.map Std.Internal.Sat.Literal.negate) := by
  simp only [holds_negate, holds_clause, Consistent, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  intro h m hm
  by_contra h'
  exact h ⟨m, hm, by simpa using h'⟩

theorem consistent_append {σ : ℕ → Bool} {A B : List (Literal ℕ)} :
    Consistent σ (A ++ B) ↔ Consistent σ A ∧ Consistent σ B := by
  simp only [Consistent, List.mem_append]
  grind

/-- The capacity constraint holds at `σ` exactly as computed. -/
theorem lhs_range (σ : ℕ → Bool) (a : ℕ → ℕ) (pol : Bool) (m : ℕ) :
    lhs σ ((List.range m).map fun j => (a j, (j, pol))) = part σ a pol m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [part_succ, ← ih, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      lhs_append, lhs_cons, lhs_nil, termVal, Literal.eval_mk, bit]
    cases σ m <;> cases pol <;> simp

theorem nodup_range (a : ℕ → ℕ) (pol : Bool) (m : ℕ) :
    (((List.range m).map fun j => (a j, (j, pol))).map termVar).Nodup := by
  simpa [List.map_map, Function.comp_def] using List.nodup_range

/-! ### The slacks of the reification halves -/

private theorem lhs_map_negate (σ : ℕ → Bool) (ts : List (ℕ × Literal ℕ)) :
    lhs σ (ts.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2)) + lhs σ ts =
      coeffSum ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, l⟩ := t
    have := termVal_add_negate σ a l
    simp only [List.map_cons, lhs_cons, coeffSum_cons]
    omega

private theorem nodup_impl_single {l : Literal ℕ} {c : PBConstr} (hz : l.1 ∉ c.vars)
    (hd : (c.terms.map termVar).Nodup) : ((impl [l] c).terms.map termVar).Nodup := by
  obtain ⟨v, b⟩ := l
  simp only [impl, List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons]
  exact ⟨by simpa [Std.Internal.Sat.Literal.negate, PBConstr.vars] using hz, hd⟩

/-- The slack of `z ⇒ C`, as `reifyFwd` stores it. -/
theorem slack_fwd {z : ℕ} {c : PBConstr} (hz : z ∉ c.vars)
    (hd : (c.terms.map termVar).Nodup) (σ : ℕ → Bool) :
    (lhs σ (impl [(z, true)] c).normalize.terms : ℤ) - (impl [(z, true)] c).normalize.degree =
      (if σ z = true then 0 else (c.degree : ℤ)) + lhs σ c.terms - c.degree := by
  rw [slack_normalize (nodup_impl_single hz hd)]
  cases h : σ z <;> simp [impl, termVal, Std.Internal.Sat.Literal.negate, h]

/-- The slack of `C ⇒ z`, as `reifyBwd` stores it, for a satisfiable `C`. -/
private theorem slack_bwd {z : ℕ} {c : PBConstr} (hz : z ∉ c.vars)
    (hd : (c.terms.map termVar).Nodup) (hsat : ∃ τ, c.Holds τ) (σ : ℕ → Bool) :
    (lhs σ (impl [(z, false)] c.negate).normalize.terms : ℤ) -
        (impl [(z, false)] c.negate).normalize.degree =
      (if σ z = true then (c.negate.degree : ℤ) else 0) - ((lhs σ c.terms : ℤ) - c.degree) - 1 := by
  rw [slack_normalize (nodup_impl_single (not_mem_vars_negate hz) (nodup_vars_negate c))]
  obtain ⟨τ, hτ⟩ := hsat
  have hle : c.normalize.degree ≤ coeffSum c.normalize.terms :=
    le_trans ((holds_normalize τ c).2 hτ) (lhs_le_coeffSum τ _)
  have hneg := lhs_map_negate σ c.normalize.terms
  have hsl := slack_normalize hd σ
  simp only [impl, List.map_cons, List.map_nil, List.singleton_append, lhs_cons, termVal,
    Std.Internal.Sat.Literal.negate, Literal.eval_mk, negate] at hneg ⊢
  cases σ z <;> simp <;> omega

/-- **The transition by addition** over a block of variables: the forward half of
`Z ⇔ ∑_{x<m} A x ℓₓ ≥ d` plus the backward half of `Z' ⇔ ∑_{x<m'} A x ℓₓ ≥ d'` gives `Z ⇒ Z'` at
every assignment adding at least `d' - d` on `[m, m')`. -/
theorem trans_gen {A : ℕ → ℕ} {pol : Bool} {m m' d dt zu zt δ : ℕ} (hzu : m ≤ zu)
    (hzt : m' ≤ zt) {σ : ℕ → Bool} (hδ : part σ A pol m' = part σ A pol m + δ)
    (hdt : dt ≤ d + δ) (hd' : dt ≤ tot A m')
    (hA : ((impl [(zu, true)] (dimC A pol m d)).normalize.add
      (impl [(zt, false)] (dimC A pol m' dt).negate).normalize).Holds σ)
    (hu : σ zu = true) : σ zt = true := by
  have h1 := slack_fwd (c := dimC A pol m d) (z := zu)
    (fun h => by grind) (nodup_sumTerms A pol m) σ
  have h2 := slack_bwd (c := dimC A pol m' dt) (z := zt) (fun h => by grind)
    (nodup_sumTerms A pol m') ⟨fun _ => pol, by simp [holds_dimC, part_const, hd']⟩ σ
  simp only [holds_add_iff, dimC, lhs_sumTerms, hδ, hu, ite_true] at h1 h2 hA
  cases hz : σ zt <;> simp_all
  omega

/-- **The refutation of a last-layer state by addition**, as in equations (14)–(15) of the
paper: the forward half of `Z ⇔ ∑_{j<n} aⱼ ℓⱼ ≥ d` plus a constraint `∑ aⱼ ¬ℓⱼ ≥ B` of the
formula gives `Z ⇒ d + B ≤ ∑ aⱼ`. -/
theorem final_dim {a : ℕ → ℕ} {pol : Bool} {m d z : ℕ} (hz : m ≤ z) {G : PBConstr}
    (hG : (G.terms.map termVar).Nodup) (hGl : ∀ σ, lhs σ G.terms = part σ a (!pol) m)
    {σ : ℕ → Bool} (hA : ((impl [(z, true)] (dimC a pol m d)).normalize.add G.normalize).Holds σ)
    (hu : σ z = true) : d + G.degree ≤ tot a m := by
  have h1 := slack_fwd (c := dimC a pol m d) (z := z) (fun h => by grind) (nodup_sumTerms a pol m) σ
  have h2 := slack_normalize hG σ
  have h3 := part_add_part σ a pol m
  simp only [holds_add_iff, dimC, lhs_sumTerms, hu, ite_true, hGl] at h1 h2 hA
  omega

/-! ### Database monotonicity and running proofs -/

/-- `db'` extends `db`. -/
def Sub (db db' : List (ℕ × PBConstr)) : Prop :=
  ∀ k c, lookup db k = some c → lookup db' k = some c

/-- Characterizing equivalence for database extension `Sub`. -/
theorem sub_iff {db db' : List (ℕ × PBConstr)} :
    Sub db db' ↔ ∀ k c, lookup db k = some c → lookup db' k = some c :=
  Iff.rfl

theorem Sub.apply {db db' : List (ℕ × PBConstr)} (h : Sub db db') {k : ℕ} {c : PBConstr}
    (hk : lookup db k = some c) : lookup db' k = some c := h k c hk

theorem Sub.refl (db : List (ℕ × PBConstr)) : Sub db db := fun _ _ h => h

theorem Sub.trans {a b c : List (ℕ × PBConstr)} (h₁ : Sub a b) (h₂ : Sub b c) : Sub a c :=
  fun k x h => h₂ k x (h₁ k x h)

private theorem push_steps (e : ProofLog) (ss : List TopStep) (dn dv : ℕ) :
    (e.push ss dn dv).steps.reverse = e.steps.reverse ++ ss := by
  simp [ProofLog.push]

theorem push_push (e : ProofLog) (a b : List TopStep) (m k m' k' : ℕ) :
    (e.push a m k).push b m' k' = e.push (a ++ b) (m + m') (k + k') := by
  simp [ProofLog.push, Nat.add_assoc]

theorem mem_of_lookup {db : List (ℕ × PBConstr)} {k : ℕ} {c : PBConstr}
    (h : lookup db k = some c) : (k, c) ∈ db := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨k', c'⟩, hx, rfl⟩ := h
  have hk : k' = k := by simpa using List.find?_some hx
  exact hk ▸ List.mem_of_find?_eq_some hx

theorem sub_cons {db : List (ℕ × PBConstr)} {m : ℕ} (hm : ∀ x ∈ db, x.1 < m)
    (c : PBConstr) : Sub db ((m, c) :: db) := fun k d h => by
  have hk : m ≠ k := fun he => by
    have := hm _ (mem_of_lookup h)
    omega
  simpa [lookup_cons, hk] using h

theorem vars_add {c d : PBConstr} {x : ℕ} (h : x ∈ (c.add d).vars) :
    x ∈ c.vars ∨ x ∈ d.vars := by
  simpa [PBConstr.vars] using mem_vars_of_mem_vars_normalize h

theorem polEval_add {db : List (ℕ × PBConstr)} {a b : ℕ} {c d : PBConstr}
    (ha : lookup db a = some c) (hb : lookup db b = some d) :
    polEval db [.id a, .id b, .add] [] = some [c.add d] := by
  simp [polEval, ha, hb]

private theorem vars_impl {l : Literal ℕ} {c : PBConstr} {x : ℕ} (h : x ∈ (impl [l] c).vars) :
    x = l.1 ∨ x ∈ c.vars := by
  obtain ⟨v, b⟩ := l
  simpa [PBConstr.vars, impl, Std.Internal.Sat.Literal.negate] using h

/-- The database after a reification by the next free variable extends the one before. -/
theorem sub_reify {e : ProofLog} {db : List (ℕ × PBConstr)} (hid : ∀ x ∈ db, x.1 < e.next)
    (c : PBConstr) :
    Sub db ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
      (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) :=
  (sub_cons (m := e.next + 1) (fun x hx => by grind) _).trans
    (sub_cons (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx <;> grind) _)

/-- **A step that is not a deletion runs from any start state** `s₀`, adding the constraint `c`
at the next number: the numbers stay below the next one and the variables below the next free
one. -/
theorem runTop_push_step {F : List PBConstr} {obj : Option Objective} {s₀ : State}
    {e : ProofLog} {db : List (ℕ × PBConstr)}
    (hrun : runTop F obj s₀ e.steps.reverse = some { s₀ with db := db, next := e.next })
    (hid : ∀ x ∈ db, x.1 < e.next) (hvar : ∀ x ∈ db, ∀ v ∈ x.2.vars, v < e.var) {st : Step}
    (hst : ∀ ids, st ≠ .del ids) {c : PBConstr}
    (hr : runStep db e.next st = some ((e.next, c) :: db, e.next + 1))
    (hv : ∀ v ∈ c.vars, v < e.var) :
    runTop F obj s₀ (e.push [.step st] 1 0).steps.reverse =
        some { s₀ with db := (e.next, c) :: db, next := (e.push [.step st] 1 0).next } ∧
      (∀ x ∈ (e.next, c) :: db, x.1 < (e.push [.step st] 1 0).next) ∧
      ∀ x ∈ (e.next, c) :: db, ∀ v ∈ x.2.vars, v < (e.push [.step st] 1 0).var := by
  refine ⟨?_, fun x hx => ?_, fun x hx v hv' => ?_⟩
  · simp [push_steps, runTop_append, hrun, runTop_cons, stepTop_step_of_ne_del _ _ _ hst, hr,
      runTop_nil]
  · rcases List.mem_cons.1 hx with rfl | hx <;> grind [ProofLog.push_next]
  · rcases List.mem_cons.1 hx with rfl | hx
    · simpa using hv _ hv'
    · simpa using hvar x hx v hv'

/-- **A reification by the next free variable runs from any start state** `s₀` without
strengthening-to-core mode, for a satisfiable constraint over older variables and a variable fresh
in the state. -/
theorem runTop_push_reify {F : List PBConstr} {obj : Option Objective} {s₀ : State}
    (htcb : s₀.tcb = false) {e : ProofLog} {db : List (ℕ × PBConstr)}
    (hrun : runTop F obj s₀ e.steps.reverse = some { s₀ with db := db, next := e.next })
    (hid : ∀ x ∈ db, x.1 < e.next) (hvar : ∀ x ∈ db, ∀ v ∈ x.2.vars, v < e.var) {c : PBConstr}
    (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ)
    (hfresh : ({ s₀ with db := db, next := e.next } : State).fresh e.var = true) :
    runTop F obj s₀ (e.push (reify e.var c) 4 1).steps.reverse =
        some { s₀ with
          db := ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
            (e.next + 1, (impl [(e.var, true)] c).normalize) :: db)
          next := (e.push (reify e.var c) 4 1).next } ∧
      (∀ x ∈ (e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db,
        x.1 < (e.push (reify e.var c) 4 1).next) ∧
      ∀ x ∈ (e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db,
        ∀ v ∈ x.2.vars, v < (e.push (reify e.var c) 4 1).var := by
  have hz : e.var ∉ c.vars := fun h' => by grind
  have hnc : ¬ c.normalize.IsContradiction := fun hc => by
    obtain ⟨σ, hσ⟩ := hsat
    exact hc.not_holds σ ((holds_normalize σ c).2 hσ)
  refine ⟨?_, fun x hx => ?_, fun x hx v hv' => ?_⟩
  · rw [push_steps, runTop_append, hrun, Option.bind_some, runTop_reify hfresh hz hnc]
    simp [State.addStrengthened, htcb]
  · rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · rcases List.mem_cons.1 hx with rfl | hx <;> grind [ProofLog.push_next]
  · rcases List.mem_cons.1 hx with rfl | hx
    · rcases vars_impl (mem_vars_of_mem_vars_normalize hv') with h' | h'
      · grind [ProofLog.push_var]
      · have := hv _ (by_contra fun hx => not_mem_vars_negate hx h')
        grind [ProofLog.push_var]
    · rcases List.mem_cons.1 hx with rfl | hx
      · rcases vars_impl (mem_vars_of_mem_vars_normalize hv') with h' | h' <;>
          grind [ProofLog.push_var]
      · have := hvar x hx v hv'
        grind [ProofLog.push_var]

/-- Common proof-run invariant shared by knapsack dynamic-program emitters: the proof runs from
`s₀` to `{ s₀ with db, next := e.next }`, constraint numbers stay below `e.next`, variables stay
below `e.var`, and the base variable count `baseVar` is at most `e.var`. -/
structure RunBase (F : List PBConstr) (obj : Option Objective) (s₀ : State) (baseVar : ℕ)
    (e : ProofLog) (db : List (ℕ × PBConstr)) : Prop where
  /-- The proof steps run to `db` at `e.next`. -/
  run : runTop F obj s₀ e.steps.reverse = some { s₀ with db := db, next := e.next }
  /-- All database ids are below `e.next`. -/
  id_lt : ∀ x ∈ db, x.1 < e.next
  /-- All database variables are below `e.var`. -/
  var_lt : ∀ x ∈ db, ∀ v ∈ x.2.vars, v < e.var
  /-- The next free variable is at least `baseVar`. -/
  base_le : baseVar ≤ e.var

theorem RunBase.step {F : List PBConstr} {obj : Option Objective} {s₀ : State} {baseVar : ℕ}
    {e : ProofLog} {db : List (ℕ × PBConstr)} (h : RunBase F obj s₀ baseVar e db) {st : Step}
    (hst : ∀ ids, st ≠ .del ids) {c : PBConstr}
    (hr : runStep db e.next st = some ((e.next, c) :: db, e.next + 1))
    (hv : ∀ v ∈ c.vars, v < e.var) :
    RunBase F obj s₀ baseVar (e.push [.step st] 1 0) ((e.next, c) :: db) ∧
      Sub db ((e.next, c) :: db) := by
  have hs := sub_cons h.id_lt c
  obtain ⟨h1, h2, h3⟩ := runTop_push_step h.run h.id_lt h.var_lt hst hr hv
  exact ⟨⟨h1, h2, h3, by simpa [ProofLog.push] using h.base_le⟩, hs⟩

theorem RunBase.pol {F : List PBConstr} {obj : Option Objective} {s₀ : State} {baseVar : ℕ}
    {e : ProofLog} {db : List (ℕ × PBConstr)} (h : RunBase F obj s₀ baseVar e db)
    {ops : List PolOp} {c : PBConstr} (hp : polEval db ops [] = some [c])
    (hv : ∀ v ∈ c.vars, v < e.var) :
    RunBase F obj s₀ baseVar (e.push [.step (.pol ops)] 1 0) ((e.next, c) :: db) ∧
      Sub db ((e.next, c) :: db) :=
  h.step (fun _ hc => by cases hc) (by simp [runStep, hp]) hv

theorem RunBase.rup {F : List PBConstr} {obj : Option Objective} {s₀ : State} {baseVar : ℕ}
    {e : ProofLog} {db : List (ℕ × PBConstr)} (h : RunBase F obj s₀ baseVar e db)
    {c : PBConstr} {hs : List Hint} (hr : rup db c hs = true) (hv : ∀ v ∈ c.vars, v < e.var) :
    RunBase F obj s₀ baseVar (e.push [.step (.rup c hs)] 1 0) ((e.next, c.normalize) :: db) ∧
      Sub db ((e.next, c.normalize) :: db) :=
  h.step (fun _ hc => by cases hc) (by simp [runStep, hr])
    fun v hv' => hv _ (mem_vars_of_mem_vars_normalize hv')

theorem RunBase.vars_of_lookup {F : List PBConstr} {obj : Option Objective} {s₀ : State}
    {baseVar : ℕ} {e : ProofLog} {db : List (ℕ × PBConstr)}
    (h : RunBase F obj s₀ baseVar e db) {k : ℕ} {c : PBConstr} (hk : lookup db k = some c) :
    ∀ v ∈ c.vars, v < e.var :=
  fun v hv => h.var_lt _ (mem_of_lookup hk) v hv

theorem RunBase.add {F : List PBConstr} {obj : Option Objective} {s₀ : State} {baseVar : ℕ}
    {e : ProofLog} {db : List (ℕ × PBConstr)} (h : RunBase F obj s₀ baseVar e db) {a b : ℕ}
    {c d : PBConstr} (ha : lookup db a = some c) (hb : lookup db b = some d) :
    RunBase F obj s₀ baseVar (e.push [.step (.pol [.id a, .id b, .add])] 1 0)
        ((e.next, c.add d) :: db) ∧
      Sub db ((e.next, c.add d) :: db) :=
  h.pol (polEval_add ha hb) fun v hv => (vars_add hv).elim
    (h.vars_of_lookup ha v) (h.vars_of_lookup hb v)

theorem RunBase.reify {F : List PBConstr} {obj : Option Objective} {s₀ : State} {baseVar : ℕ}
    {e : ProofLog} {db : List (ℕ × PBConstr)} (h : RunBase F obj s₀ baseVar e db)
    (htcb : s₀.tcb = false) (hcore : ∀ x ∈ s₀.core, ∀ v ∈ x.2.vars, v < baseVar)
    (havoid : ∀ v, baseVar ≤ v → s₀.avoidsVar v = true) {c : PBConstr}
    (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    RunBase F obj s₀ baseVar (e.push (VeriPB.reify e.var c) 4 1)
        ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) ∧
      Sub db ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) := by
  have hfresh : ({ s₀ with db := db, next := e.next } : State).fresh e.var = true := by
    simp only [State.fresh, Bool.and_eq_true, List.all_eq_true, List.mem_append]
    refine ⟨fun x hx => ?_, by simpa [State.avoidsVar] using havoid e.var h.base_le⟩
    have : e.var ∉ x.2.vars := fun hm => by
      rcases hx with hx | hx
      · have := h.var_lt x hx _ hm
        omega
      · have := hcore x hx _ hm
        have := h.base_le
        omega
    simpa using this
  obtain ⟨r1, r2, r3⟩ := runTop_push_reify htcb h.run h.id_lt h.var_lt hv hsat hfresh
  exact ⟨⟨r1, r2, r3, Nat.le_trans h.base_le (Nat.le_succ _)⟩, sub_reify h.id_lt c⟩

/-- **A derived constraint over preserved variables holds at every solution** of the formula: the
checker runs from `F` with the preserved set `pres` to a state with the same preserved set and no
logged solution, whose database holds `c`; the witnesses of `red` change only variables outside
`pres`. -/
theorem holds_of_runTop {F : List PBConstr} {pres : List ℕ} {steps : List TopStep} {s : State}
    (h : runTop F none (State.init F none (some pres)) steps = some s)
    (hpres : s.pres = some pres) (hpc : s.presChanged = false) (hlog : s.logged = []) {k : ℕ}
    {c : PBConstr}
    (hk : lookup s.db k = some c) (hv : ∀ x ∈ c.vars, x ∈ pres) {σ : ℕ → Bool}
    (hσ : ∀ c ∈ F, c.Holds σ) : c.Holds σ := by
  obtain ⟨-, he⟩ := invariants_of_runTop h
  obtain ⟨g, -, hmaps, hid⟩ := he.fwd 0 (.inr rfl)
  have hmem : proj pres σ ∈ proj ((some pres).getD []) '' solsLE F none 0 :=
    ⟨σ, solsLE_def F none 0 ▸ ⟨hσ, by simp [objValue]⟩, rfl⟩
  have hfm := hmaps hmem
  rw [State.fwdTarget_def] at hfm
  rcases hfm with ⟨_, ⟨τ, ⟨hτ, -⟩, rfl⟩, hτσ⟩ | ⟨m, ⟨hm, -⟩, -⟩
  · have heq := hid hpc _ hmem _ hτσ.symm
    simp only [hpres, Option.getD_some] at heq
    refine (holds_congr fun t ht => ?_).2 (hτ.lookup hk)
    have hx : termVar t ∈ pres := hv _ (List.mem_map_of_mem ht)
    have := congrArg (fun l => l[(pres.idxOf (termVar t))]?) heq
    simp only [proj, List.getElem?_map, List.getElem?_idxOf hx, Option.map_some,
      Option.some.injEq] at this
    exact this.symm
  · simp [hlog, logCount] at hm

/-! ### Reverse unit propagation on clauses and on the database -/

/-- A `rup` step for a clause starts from the negations of its literals. -/
theorem rup_clause {db : List (ℕ × PBConstr)} {ls : List (Literal ℕ)} {hs : List Hint}
    (h : RupOk db (clause ls).negate hs (ls.map Std.Internal.Sat.Literal.negate ++ [])) :
    rup db (clause ls) (.neg :: hs) = true :=
  rup_of_rupOk (RupOk.imp rfl (nodup_vars_negate _)
    (fun σ _ hc => holds_negate_clause σ ls hc) h)

theorem RupOk.id_imp {db : List (ℕ × PBConstr)} {neg c : PBConstr} {k : ℕ}
    {hs : List Hint} {K L : List (Literal ℕ)} (hk : lookup db k = some c)
    (hd : (c.terms.map termVar).Nodup) (hi : ∀ σ, Consistent σ K → c.Holds σ → Consistent σ L)
    (hrest : RupOk db neg hs (L ++ K)) : RupOk db neg (.id k :: hs) K :=
  RupOk.imp hk hd hi hrest

theorem RupOk.id_conflict {db : List (ℕ × PBConstr)} {neg c : PBConstr} {k : ℕ}
    {hs : List Hint} {K : List (Literal ℕ)} (hk : lookup db k = some c)
    (hd : (c.terms.map termVar).Nodup) (hi : ∀ σ, Consistent σ K → ¬ c.Holds σ) :
    RupOk db neg (.id k :: hs) K :=
  RupOk.conflict hk hd hi

theorem lit_of {σ : ℕ → Bool} {K : List (Literal ℕ)} (h : Consistent σ K) {v : ℕ}
    {b : Bool} (hl : (v, b) ∈ K) : σ v = b := by
  simpa using h _ hl

theorem vars_clause {ls : List (Literal ℕ)} {x : ℕ} (h : x ∈ (clause ls).vars) :
    ∃ l ∈ ls, l.1 = x := by
  simpa [clause, PBConstr.vars, List.map_map] using h

/-- A `rup` step for a clause with antecedent `D` starts from `D` and the negated literals. -/
theorem rup_clause_append {db : List (ℕ × PBConstr)} {D ls : List (Literal ℕ)}
    {hs : List Hint}
    (h : RupOk db (clause (D.map Std.Internal.Sat.Literal.negate ++ ls)).negate hs
      (D ++ ls.map Std.Internal.Sat.Literal.negate)) :
    rup db (clause (D.map Std.Internal.Sat.Literal.negate ++ ls)) (.neg :: hs) = true :=
  rup_clause (by simpa [List.map_map, Function.comp_def, negate_negate] using h)

/-- A list of database-id hints, each deriving one literal from `K₀`. -/
theorem RupOk.id_imps {α : Type*} {db : List (ℕ × PBConstr)} {neg : PBConstr}
    {K₀ : List (Literal ℕ)} {rest : List Hint} (xs : List α) (hint : α → ℕ)
    (lit : α → Literal ℕ) {K : List (Literal ℕ)} (hK : ∀ l ∈ K₀, l ∈ K)
    (hx : ∀ x ∈ xs, ∃ c : PBConstr, lookup db (hint x) = some c.normalize ∧
      ∀ σ, Consistent σ K₀ → c.normalize.Holds σ → Literal.eval σ (lit x) = true)
    (hrest : RupOk db neg rest (xs.map lit ++ K)) :
    RupOk db neg (xs.map (fun x => .id (hint x)) ++ rest) K := by
  have h := RupOk.imps (db := db) (neg := neg) (K₀ := K₀) (rest := rest)
    (xs.map fun x => (Hint.id (hint x), lit x)) K hK
    (fun y hy => by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hy
      obtain ⟨c, hc, hsem⟩ := hx x hx'
      exact ⟨c.normalize, hc, nodup_termVar_normalize _, hsem⟩)
    (by rwa [List.map_map])
  rwa [List.map_map] at h

/-- Under `D`, a normalized clause `D ⇒ ⋁ ls` implies one of `ls`. -/
private theorem holds_clause_negD {D ls : List (Literal ℕ)} {σ : ℕ → Bool}
    (hD : Consistent σ D)
    (hc : (clause (D.map Std.Internal.Sat.Literal.negate ++ ls)).normalize.Holds σ) :
    ∃ l ∈ ls, Literal.eval σ l = true := by
  simp only [holds_normalize, holds_clause, List.mem_append, List.mem_map] at hc
  obtain ⟨l, ⟨m, hm, rfl⟩ | hl, hev⟩ := hc
  · simp [Literal.eval_negate, hD m hm] at hev
  · exact ⟨l, hl, hev⟩

/-- Under `D`, a normalized clause `D ⇒ lit` implies `lit`. -/
theorem holds_clause_negD_singleton {D : List (Literal ℕ)} {lit : Literal ℕ}
    {σ : ℕ → Bool} (hD : Consistent σ D)
    (hc : (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit])).normalize.Holds σ) :
    Literal.eval σ lit = true := by
  obtain ⟨_, hl, hev⟩ := holds_clause_negD hD hc
  rwa [← List.mem_singleton.1 hl]

/-- Under `D`, a normalized clause `D ⇒ ¬v` makes `v` false. -/
theorem holds_clause_negD_false {D : List (Literal ℕ)} {v : ℕ} {σ : ℕ → Bool}
    (hD : Consistent σ D)
    (hc : (clause (D.map Std.Internal.Sat.Literal.negate ++ [(v, false)])).normalize.Holds σ) :
    σ v = false := by
  simpa using holds_clause_negD_singleton hD hc

/-- A clause `D ⇒ ¬v` holds exactly when `D` forces `v` false. -/
theorem holds_clause_negD_iff (D : List (Literal ℕ)) (v : ℕ) (σ : ℕ → Bool) :
    (clause (D.map Std.Internal.Sat.Literal.negate ++ [(v, false)])).Holds σ ↔
      (Consistent σ D → σ v = false) := by
  constructor
  · exact fun hc hD => holds_clause_negD_false hD ((holds_normalize σ _).2 hc)
  · intro h
    by_contra hne
    simp only [holds_clause, List.mem_append, List.mem_map, List.mem_singleton, not_exists,
      not_and] at hne
    have hD : Consistent σ D := fun l hl => by
      simpa [Literal.eval_negate] using hne l.negate (.inl ⟨l, hl, rfl⟩)
    simpa [h hD] using hne (v, false) (.inr rfl)

/-- Under `D` and the falsity of every node's state variable in `L`, the at-least-one clause
`D ⇒ ⋁ S_u` fails. -/
theorem alo_conflict_clause {β : Type*} {D : List (Literal ℕ)} {L : List β}
    (nodeS : β → ℕ) {σ : ℕ → Bool} (hD : Consistent σ D) (hL : ∀ u ∈ L, σ (nodeS u) = false) :
    ¬ (clause (D.map Std.Internal.Sat.Literal.negate ++
        L.map fun u => (nodeS u, true))).normalize.Holds
      σ := fun hc => by
  obtain ⟨_, hl, hev⟩ := holds_clause_negD hD hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
  simp [hL u hu] at hev

/-- All variables of `clause (D.map negate ++ ls)` are below `M` when those of `D` and `ls`
are. -/
theorem vars_clause_append {D ls : List (Literal ℕ)} {v M : ℕ}
    (hD : ∀ l ∈ D, l.1 < M) (hls : ∀ l ∈ ls, l.1 < M)
    (hv : v ∈ (clause (D.map Std.Internal.Sat.Literal.negate ++ ls)).vars) : v < M := by
  obtain ⟨l, hl, rfl⟩ := vars_clause hv
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    simpa [Std.Internal.Sat.Literal.negate] using hD m hm
  · exact hls l hl

/-- Close a `RupOk` run from hints each falsifying a node `uVar o` and an at-least-one clause over
`L = outs.map uVar`. -/
private theorem rupOk_outs_alo {α β : Type*} {db : List (ℕ × PBConstr)} {neg : PBConstr}
    {D K : List (Literal ℕ)} {L : List β} {outs : List α} {alo : ℕ}
    (nodeS : β → ℕ) (uVar : α → β) (hintId : α → ℕ) (hmap : outs.map uVar = L)
    (hD : ∀ l ∈ D, l ∈ K)
    (houts : ∀ o ∈ outs, ∃ c : PBConstr, lookup db (hintId o) = some c.normalize ∧
      ∀ σ, Consistent σ K → c.normalize.Holds σ → σ (nodeS (uVar o)) = false)
    (halo : lookup db alo =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++
        L.map fun u => (nodeS u, true))).normalize) :
    RupOk db neg (outs.map (fun o => .id (hintId o)) ++ [.id alo]) K :=
  RupOk.id_imps (K₀ := K) outs hintId (fun o => (nodeS (uVar o), false)) (fun _ hl => hl)
    (fun o ho => by
      obtain ⟨c, hc, hsem⟩ := houts o ho
      exact ⟨c, hc, fun σ hσ hcσ => by simpa using hsem σ hσ hcσ⟩)
    (RupOk.id_conflict halo (nodup_termVar_normalize _) fun σ hσ =>
      alo_conflict_clause nodeS (fun m hm => hσ m (List.mem_append_right _ (hD m hm)))
        fun u hu => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hmap ▸ hu)
        exact lit_of hσ (List.mem_append_left _ (List.mem_map.2 ⟨o, ho, rfl⟩)))

/-- Derive the at-least-one clause of the next layer by RUP from the successor clauses and the
previous layer's at-least-one clause. -/
theorem rup_alo_clause {α β : Type*} {db : List (ℕ × PBConstr)}
    {D : List (Literal ℕ)} {L L' : List β} {outs : List α} {alo : ℕ}
    (nodeS : β → ℕ) (uVar : α → β) (succId : α → ℕ) (hmap : outs.map uVar = L)
    (hsucc : ∀ o ∈ outs, ∃ c : PBConstr, lookup db (succId o) = some c.normalize ∧
      ∀ σ, Consistent σ (D ++ L'.map fun u => (nodeS u, false)) →
        c.normalize.Holds σ → σ (nodeS (uVar o)) = false)
    (halo : lookup db alo =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++
        L.map fun u => (nodeS u, true))).normalize) :
    rup db (clause (D.map Std.Internal.Sat.Literal.negate ++ L'.map fun u => (nodeS u, true)))
      (.neg :: outs.map (fun o => .id (succId o)) ++ [.id alo]) = true := by
  refine rup_clause_append ?_
  rw [List.map_map]
  exact rupOk_outs_alo nodeS uVar succId hmap (fun _ hl => List.mem_append_left _ hl) hsucc halo

/-- Derive `D ⇒ lit` by RUP from hints implying `(tgt x, false)` and a final conflicting
hint. -/
theorem rup_dead_clause {α : Type*} {db : List (ℕ × PBConstr)}
    {D : List (Literal ℕ)} {lit : Literal ℕ} {xs : List α} (hint : α → ℕ) (tgt : α → ℕ)
    {last : ℕ}
    (hx : ∀ x ∈ xs, ∃ c : PBConstr, lookup db (hint x) = some c.normalize ∧
      ∀ σ, Consistent σ (D ++ [lit.negate]) → c.normalize.Holds σ → σ (tgt x) = false)
    (hlast : ∃ c : PBConstr, lookup db last = some c.normalize ∧
      ∀ σ, Consistent σ (xs.map (fun x => (tgt x, false)) ++ (D ++ [lit.negate])) →
        ¬ c.normalize.Holds σ) :
    rup db (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit]))
      (.neg :: xs.map (fun x => .id (hint x)) ++ [.id last]) = true :=
  rup_clause_append <| RupOk.id_imps xs hint (fun x => (tgt x, false)) (fun _ hl => hl)
    (fun x hx' => by
      obtain ⟨c, hc, hsem⟩ := hx x hx'
      exact ⟨c, hc, fun σ hσ hcσ => by simpa using hsem σ hσ hcσ⟩)
    (let ⟨_, hc, hcon⟩ := hlast; RupOk.id_conflict hc (nodup_termVar_normalize _) hcon)

/-- Derive `D ⇒ ¬uS` by RUP from target refutations looked up in `dl` and a successor clause
implying `σ uS = false` whenever `D` holds and every `tgtS x` is false. -/
private theorem rup_dead_succ_clause {α : Type*} {db : List (ℕ × PBConstr)}
    {D : List (Literal ℕ)} {uS : ℕ} {xs : List α} {dl : List (ℕ × ℕ)} (tgtS : α → ℕ) {succ : ℕ}
    (hdl : ∀ x ∈ dl, lookup db x.2 =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++ [(x.1, false)])).normalize)
    (hdead : ∀ x ∈ xs, ∃ k, (tgtS x, k) ∈ dl)
    (hsucc : ∃ c : PBConstr, lookup db succ = some c.normalize ∧
      ∀ σ K, (∀ l ∈ D, l ∈ K) → (∀ x ∈ xs, (tgtS x, false) ∈ K) →
        Consistent σ K → c.normalize.Holds σ → σ uS = false) :
    rup db (clause (D.map Std.Internal.Sat.Literal.negate ++ [(uS, false)]))
      (.neg :: xs.map (fun x => .id (dlook dl (tgtS x))) ++ [.id succ]) = true := by
  obtain ⟨c, hcl, hsf⟩ := hsucc
  refine rup_dead_clause (fun x => dlook dl (tgtS x)) tgtS
    (fun x hx => ⟨_, hdl _ (List.pairLookup_mem 0 (hdead x hx)), fun _ hσ hc =>
      holds_clause_negD_false (consistent_append.1 hσ).1 hc⟩)
    ⟨c, hcl, fun σ hσ hc => ?_⟩
  have h1 := hsf σ _ (fun _ hl => by simp [hl])
    (fun x hx => List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩)) hσ hc
  have h2 := lit_of hσ (v := uS) (b := true) (by simp [Std.Internal.Sat.Literal.negate])
  simp [h1] at h2

/-- Derive a removal clause `D ⇒ lit` by RUP from target refutations looked up in `dl`,
transitions and the at-least-one clause. -/
private theorem rup_rem_clause {α β : Type*} {db : List (ℕ × PBConstr)}
    {D : List (Literal ℕ)} {lit : Literal ℕ} {L : List β} {outs : List α} {dl : List (ℕ × ℕ)}
    (nodeS : β → ℕ) (uVar : α → β) (tauId tgtS : α → ℕ) {alo : ℕ}
    (hmap : outs.map uVar = L)
    (hdl : ∀ x ∈ dl, lookup db x.2 =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++ [(x.1, false)])).normalize)
    (hdead : ∀ o ∈ outs, ∃ k, (tgtS o, k) ∈ dl)
    (htau : ∀ o ∈ outs, ∃ c : PBConstr, lookup db (tauId o) = some c.normalize ∧
      ∀ σ, c.normalize.Holds σ → σ (nodeS (uVar o)) = true →
        Literal.eval σ lit.negate = true → σ (tgtS o) = true)
    (halo : lookup db alo =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++
        L.map fun u => (nodeS u, true))).normalize) :
    rup db (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit]))
      (.neg :: outs.map (fun o => .id (dlook dl (tgtS o))) ++
        outs.map (fun o => .id (tauId o)) ++ [.id alo]) = true := by
  simp only [List.cons_append, List.append_assoc]
  refine rup_clause_append <|
    RupOk.id_imps outs (fun o => dlook dl (tgtS o)) (fun o => (tgtS o, false)) (fun _ hl => hl)
    (fun o ho => ⟨_, hdl _ (List.pairLookup_mem 0 (hdead o ho)), fun _ hσ hc => by
      simpa using holds_clause_negD_false (consistent_append.1 hσ).1 hc⟩)
    (rupOk_outs_alo nodeS uVar tauId hmap
      (fun _ hl => by simp [hl])
      (fun o ho => by
        obtain ⟨c, hc, himp⟩ := htau o ho
        refine ⟨c, hc, fun σ hσ hcσ => ?_⟩
        have htgt := lit_of hσ (v := tgtS o) (b := false)
          (List.mem_append_left _ (List.mem_map.2 ⟨o, ho, rfl⟩))
        cases hu : σ (nodeS (uVar o))
        · rfl
        · simp [himp σ hcσ hu (hσ _ (by simp))] at htgt) halo)

/-! ### Generic layer, chain, and backward-pass specifications -/

/-- Generic layer-well-formedness predicate shared by knapsack dynamic-program emitters. -/
structure DPLayOk {Layer Node : Type*} (layerIdx : Layer → ℕ) (layerNodes : Layer → List Node)
    (layerAlo : Layer → ℕ) (nodeSt : Node → St) (layFn : ℕ → List St)
    (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop) (aloClause : List Node → PBConstr)
    (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (r : Layer) : Prop where
  /-- The index. -/
  idx : layerIdx r = i
  /-- The states are those of the layer. -/
  lay : (layerNodes r).map nodeSt = layFn i
  /-- The nodes' facts. -/
  nodes : ∀ u ∈ layerNodes r, NodeOk i db V u
  /-- The at-least-one constraint. -/
  alo : lookup db (layerAlo r) = some (aloClause (layerNodes r)).normalize

theorem DPLayOk.mono {Layer Node : Type*} {layerIdx : Layer → ℕ}
    {layerNodes : Layer → List Node} {layerAlo : Layer → ℕ} {nodeSt : Node → St}
    {layFn : ℕ → List St} {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {aloClause : List Node → PBConstr} {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    {r : Layer}
    (hNodeMono : ∀ {u}, Sub db db' → V ≤ V' → NodeOk i db V u → NodeOk i db' V' u)
    (h : DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk aloClause i db V r)
    (hs : Sub db db') (hV : V ≤ V') :
    DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk aloClause i db' V' r :=
  ⟨h.idx, h.lay, fun u hu => hNodeMono hs hV (h.nodes u hu), hs _ _ h.alo⟩

/-- Generic chain of layers before layer `j`, latest first. -/
def DPChain {Layer Node Out : Type*} (layerIdx : Layer → ℕ)
    (layerNodes : Layer → List Node) (layerOuts : Layer → List Out) (layerAlo : Layer → ℕ)
    (nodeSt : Node → St) (outU : Out → Node) (layFn : ℕ → List St)
    (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop)
    (OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop)
    (aloClause : List Node → PBConstr)
    (db : List (ℕ × PBConstr)) (V : ℕ) : ℕ → List Node → List Layer → Prop
  | _, _, [] => True
  | j, L', r :: rs =>
      layerIdx r + 1 = j ∧
        DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk aloClause (layerIdx r) db V r ∧
        (layerOuts r).map outU = layerNodes r ∧
        (∀ o ∈ layerOuts r, OutOk (layerIdx r) db V L' o) ∧
        DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
          db V (layerIdx r) (layerNodes r) rs

theorem DPChain.nil {Layer Node Out : Type*} {layerIdx : Layer → ℕ}
    {layerNodes : Layer → List Node} {layerOuts : Layer → List Out} {layerAlo : Layer → ℕ}
    {nodeSt : Node → St} {outU : Out → Node} {layFn : ℕ → List St}
    {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {aloClause : List Node → PBConstr} {db : List (ℕ × PBConstr)} {V j : ℕ} {L' : List Node} :
    DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
      db V j L' [] := by trivial

/-- Characterizing equivalence for an empty `DPChain`. -/
theorem DPChain.nil_iff {Layer Node Out : Type*} {layerIdx : Layer → ℕ}
    {layerNodes : Layer → List Node} {layerOuts : Layer → List Out} {layerAlo : Layer → ℕ}
    {nodeSt : Node → St} {outU : Out → Node} {layFn : ℕ → List St}
    {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {aloClause : List Node → PBConstr} {db : List (ℕ × PBConstr)} {V j : ℕ} {L' : List Node} :
    DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
      db V j L' [] ↔ True :=
  Iff.rfl

/-- Characterizing equivalence for a non-empty `DPChain`. -/
theorem DPChain.cons_iff {Layer Node Out : Type*} {layerIdx : Layer → ℕ}
    {layerNodes : Layer → List Node} {layerOuts : Layer → List Out} {layerAlo : Layer → ℕ}
    {nodeSt : Node → St} {outU : Out → Node} {layFn : ℕ → List St}
    {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {aloClause : List Node → PBConstr} {db : List (ℕ × PBConstr)} {V j : ℕ} {L' : List Node}
    {r : Layer} {rs : List Layer} :
    DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
      db V j L' (r :: rs) ↔
      layerIdx r + 1 = j ∧
        DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk aloClause (layerIdx r) db V r ∧
        (layerOuts r).map outU = layerNodes r ∧
        (∀ o ∈ layerOuts r, OutOk (layerIdx r) db V L' o) ∧
        DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
          db V (layerIdx r) (layerNodes r) rs :=
  Iff.rfl

theorem DPChain.mono {Layer Node Out : Type*} {layerIdx : Layer → ℕ}
    {layerNodes : Layer → List Node} {layerOuts : Layer → List Out} {layerAlo : Layer → ℕ}
    {nodeSt : Node → St} {outU : Out → Node} {layFn : ℕ → List St}
    {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {aloClause : List Node → PBConstr} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    (hNodeMono : ∀ {i u}, Sub db db' → V ≤ V' → NodeOk i db V u → NodeOk i db' V' u)
    (hOutMono : ∀ {i L' o}, Sub db db' → V ≤ V' → OutOk i db V L' o → OutOk i db' V' L' o)
    (hs : Sub db db') (hV : V ≤ V') :
    ∀ {j : ℕ} {L' : List Node} {rs : List Layer},
      DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
        db V j L' rs →
      DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
        db' V' j L' rs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2.mono (fun hs' hV' => hNodeMono hs' hV') hs hV, h3,
      fun o ho => hOutMono hs hV (h4 o ho),
      DPChain.mono hNodeMono hOutMono hs hV h5⟩

/-- Generic backward-pass record specification for one layer before the last. -/
structure DPBackAt {Choice Layer Node Out Back : Type*} (layerIdx : Layer → ℕ)
    (layerNodes : Layer → List Node) (layerOuts : Layer → List Out) (layerAlo : Layer → ℕ)
    (nodeSt : Node → St) (nodeS : Node → ℕ) (outU : Out → Node)
    (backLayer : Back → Layer) (backAlive : Back → List St) (backDead : Back → List (ℕ × ℕ))
    (n : ℕ) (layFn : ℕ → List St) (choices : ℕ → List Choice) (step : ℕ → St → Choice → St)
    (accept : St → Bool) (NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop)
    (OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop)
    (aloClause : List Node → PBConstr) (DeadOk : List (ℕ × PBConstr) → List (ℕ × ℕ) → Prop)
    (db : List (ℕ × PBConstr)) (V : ℕ) (next : List Node) (x : Back) : Prop where
  /-- The index is that of an item. -/
  lt : layerIdx (backLayer x) < n
  /-- The layer's facts. -/
  lay : DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk aloClause
    (layerIdx (backLayer x)) db V (backLayer x)
  /-- The transitions are out of the nodes. -/
  outs : (layerOuts (backLayer x)).map outU = layerNodes (backLayer x)
  /-- The transitions' facts. -/
  out : ∀ o ∈ layerOuts (backLayer x), OutOk (layerIdx (backLayer x)) db V next o
  /-- The alive states of the next layer. -/
  alive : backAlive x =
    DynamicProgramming.liveStates layFn choices step accept
      (n - (layerIdx (backLayer x) + 1)) (layerIdx (backLayer x) + 1)
  /-- The refutations are in the database. -/
  dead : DeadOk db (backDead x)
  /-- Every node of the next layer that is not alive is refuted. -/
  cover : ∀ t ∈ next, nodeSt t ∉ backAlive x → ∃ k, (nodeS t, k) ∈ backDead x

theorem DPBackAt.mono {Choice Layer Node Out Back : Type*} {layerIdx : Layer → ℕ}
    {layerNodes : Layer → List Node} {layerOuts : Layer → List Out} {layerAlo : Layer → ℕ}
    {nodeSt : Node → St} {nodeS : Node → ℕ} {outU : Out → Node}
    {backLayer : Back → Layer} {backAlive : Back → List St} {backDead : Back → List (ℕ × ℕ)}
    {n : ℕ} {layFn : ℕ → List St} {choices : ℕ → List Choice} {step : ℕ → St → Choice → St}
    {accept : St → Bool} {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {aloClause : List Node → PBConstr} {DeadOk : List (ℕ × PBConstr) → List (ℕ × ℕ) → Prop}
    {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {next : List Node} {x : Back}
    (hNodeMono : ∀ {i u}, Sub db db' → V ≤ V' → NodeOk i db V u → NodeOk i db' V' u)
    (hOutMono : ∀ {i L' o}, Sub db db' → V ≤ V' → OutOk i db V L' o → OutOk i db' V' L' o)
    (hDeadMono : ∀ {dl}, Sub db db' → DeadOk db dl → DeadOk db' dl)
    (h : DPBackAt layerIdx layerNodes layerOuts layerAlo nodeSt nodeS outU backLayer backAlive
      backDead n layFn choices step accept NodeOk OutOk aloClause DeadOk db V next x)
    (hs : Sub db db') (hV : V ≤ V') :
    DPBackAt layerIdx layerNodes layerOuts layerAlo nodeSt nodeS outU backLayer backAlive
      backDead n layFn choices step accept NodeOk OutOk aloClause DeadOk db' V' next x :=
  ⟨h.lt, h.lay.mono (fun hs' hV' => hNodeMono hs' hV') hs hV, h.outs,
    fun o ho => hOutMono hs hV (h.out o ho), h.alive, hDeadMono hs h.dead, h.cover⟩

/-! ### Generic list-emitter specifications -/

/-- Generic specification for a conditional list-emitting pass that preserves `ProofLog.var`. -/
theorem emitFilter_spec {α γ : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {f : ProofLog → List α → ProofLog × List γ}
    {cond : α → Bool} {nextLog : ProofLog → α → ProofLog} {mkOut : α → ProofLog → γ}
    {ElemOk : List (ℕ × PBConstr) → ℕ → α → Prop}
    {OutOk : List (ℕ × PBConstr) → α → γ → Prop}
    (hnil : ∀ e, f e [] = (e, []))
    (hcons : ∀ e a as, f e (a :: as) =
      if cond a then
        let r := f (nextLog e a) as
        (r.1, mkOut a e :: r.2)
      else f e as)
    (hElem : ∀ {db db' V a}, Sub db db' → ElemOk db V a → ElemOk db' V a)
    (hOut : ∀ {db db' a y}, Sub db db' → OutOk db a y → OutOk db' a y)
    (hstep : ∀ {e db a}, Run e db → ElemOk db e.var a → cond a = true →
      ∃ db₁, Run (nextLog e a) db₁ ∧ Sub db db₁ ∧ OutOk db₁ a (mkOut a e) ∧
        (nextLog e a).var = e.var)
    (xs : List α) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : Run e db) (hxs : ∀ a ∈ xs, ElemOk db e.var a) :
    ∃ db', Run (f e xs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (f e xs).2, ∃ a ∈ xs, cond a = true ∧ OutOk db' a y) ∧
      (∀ a ∈ xs, cond a = true → ∃ e', mkOut a e' ∈ (f e xs).2) ∧
      (f e xs).1.var = e.var := by
  induction xs generalizing e db with
  | nil => exact ⟨db, hnil e ▸ h, Sub.refl _, by simp [hnil], by simp [hnil], by simp [hnil]⟩
  | cons a xs ih =>
    rw [hcons]
    cases hc : cond a with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨db₁, h₁, s₁, hout₁, hv₁⟩ := hstep h (hxs a List.mem_cons_self) hc
      obtain ⟨db', h', s', hys, hcov, hv'⟩ := ih (nextLog e a) db₁ h₁
        (fun x hx => hv₁ ▸ hElem s₁ (hxs x (List.mem_cons_of_mem _ hx)))
      refine ⟨db', h', s₁.trans s', ?_, ?_, hv'.trans hv₁⟩
      · simp only [List.mem_cons]
        rintro y (rfl | hy)
        · exact ⟨a, .inl rfl, hc, hOut s' hout₁⟩
        · obtain ⟨b, hb, hcb, hob⟩ := hys y hy
          exact ⟨b, .inr hb, hcb, hob⟩
      · simp only [List.mem_cons]
        rintro b (rfl | hb) hcb
        · exact ⟨e, .inl rfl⟩
        · exact (hcov b hb hcb).imp fun _ => .inr
    | false =>
      obtain ⟨db', h', s', hys, hcov, hv'⟩ :=
        ih e db h (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      refine ⟨db', by simpa using h', s', fun y hy => ?_, fun b hb hcb => ?_, hv'⟩
      · obtain ⟨b, hb, hcb, hob⟩ := hys y hy
        exact ⟨b, List.mem_cons_of_mem _ hb, hcb, hob⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · simp [hc] at hcb
        · exact hcov b hb hcb

/-- Generic specification for a sequential list-mapping pass that preserves `ProofLog.var`. -/
theorem emitMap_spec {α β κ : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {f : ProofLog → List α → ProofLog × List β}
    {step : ProofLog → α → ProofLog × β}
    {key : β → κ} {keyIn : α → κ}
    {ElemOk : List (ℕ × PBConstr) → ℕ → α → Prop}
    {OutOk : List (ℕ × PBConstr) → ℕ → β → Prop}
    (hnil : ∀ e, f e [] = (e, []))
    (hcons : ∀ e a as, f e (a :: as) =
      let r := step e a
      let q := f r.1 as
      (q.1, r.2 :: q.2))
    (hElem : ∀ {db db' V a}, Sub db db' → ElemOk db V a → ElemOk db' V a)
    (hOut : ∀ {db db' V y}, Sub db db' → OutOk db V y → OutOk db' V y)
    (hstep : ∀ {e db a}, Run e db → ElemOk db e.var a →
      ∃ db₁, Run (step e a).1 db₁ ∧ Sub db db₁ ∧ key (step e a).2 = keyIn a ∧
        OutOk db₁ (step e a).1.var (step e a).2 ∧ (step e a).1.var = e.var)
    (xs : List α) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : Run e db) (hxs : ∀ a ∈ xs, ElemOk db e.var a) :
    ∃ db', Run (f e xs).1 db' ∧ Sub db db' ∧
      (f e xs).2.map key = xs.map keyIn ∧ (∀ y ∈ (f e xs).2, OutOk db' (f e xs).1.var y) ∧
      (f e xs).1.var = e.var := by
  induction xs generalizing e db with
  | nil => exact ⟨db, hnil e ▸ h, Sub.refl _, by simp [hnil], by simp [hnil], by simp [hnil]⟩
  | cons a xs ih =>
    rw [hcons]
    obtain ⟨db₁, h₁, s₁, hk₁, ho₁, hv₁⟩ := hstep h (hxs a List.mem_cons_self)
    obtain ⟨db', h', s', hmap, hall, hv'⟩ := ih (step e a).1 db₁ h₁
      (fun x hx => hv₁ ▸ hElem s₁ (hxs x (List.mem_cons_of_mem _ hx)))
    refine ⟨db', h', s₁.trans s', by simp [hmap, hk₁], fun y hy => ?_, hv'.trans hv₁⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hv' ▸ hOut s' ho₁
    · exact hall y hy

/-- Generic specification for a sequential list-appending pass that preserves `ProofLog.var`. -/
theorem emitFlatMap_spec {α β : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {f : ProofLog → List α → ProofLog × List β}
    {step : ProofLog → α → ProofLog × List β}
    {ElemOk : List (ℕ × PBConstr) → ℕ → α → Prop}
    {OutOk : List (ℕ × PBConstr) → β → Prop} {Cov : α → List β → Prop}
    (hnil : ∀ e, f e [] = (e, []))
    (hcons : ∀ e a as, f e (a :: as) =
      let r := step e a
      let q := f r.1 as
      (q.1, r.2 ++ q.2))
    (hElem : ∀ {db db' V a}, Sub db db' → ElemOk db V a → ElemOk db' V a)
    (hOut : ∀ {db db' y}, Sub db db' → OutOk db y → OutOk db' y)
    (hstep : ∀ {e db a}, Run e db → ElemOk db e.var a →
      ∃ db₁, Run (step e a).1 db₁ ∧ Sub db db₁ ∧ (∀ y ∈ (step e a).2, OutOk db₁ y) ∧
        Cov a (step e a).2 ∧ (step e a).1.var = e.var)
    (xs : List α) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : Run e db) (hxs : ∀ a ∈ xs, ElemOk db e.var a) :
    ∃ db', Run (f e xs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (f e xs).2, OutOk db' y) ∧
      (∀ a ∈ xs, ∃ ys, (∀ y ∈ ys, y ∈ (f e xs).2) ∧ Cov a ys) ∧
      (f e xs).1.var = e.var := by
  induction xs generalizing e db with
  | nil => exact ⟨db, hnil e ▸ h, Sub.refl _, by simp [hnil], by simp [hnil], by simp [hnil]⟩
  | cons a xs ih =>
    rw [hcons]
    obtain ⟨db₁, h₁, s₁, ho₁, hcov₁, hv₁⟩ := hstep h (hxs a List.mem_cons_self)
    obtain ⟨db', h', s', hall, hcov, hv'⟩ :=
      ih (step e a).1 db₁ h₁ (fun x hx => hv₁ ▸ hElem s₁ (hxs x (List.mem_cons_of_mem _ hx)))
    refine ⟨db', h', s₁.trans s', fun y hy =>
        (List.mem_append.1 hy).elim (fun hy => hOut s' (ho₁ y hy)) (hall y),
      fun x hx => ?_, hv'.trans hv₁⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨(step e x).2, fun _ => List.mem_append_left _, hcov₁⟩
    · obtain ⟨ys, hys, hc⟩ := hcov x hx
      exact ⟨ys, fun _ hy => List.mem_append_right _ (hys _ hy), hc⟩

/-- Generic specification for the backward pass over a chain of layers: propagates live states
and dead-state refutations backwards while preserving `ProofLog.var`. -/
theorem emitBack_spec {Choice Layer Node Out Back : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {DeadOk : List (ℕ × PBConstr) → List (ℕ × ℕ) → Prop}
    {LayOk : ℕ → List (ℕ × PBConstr) → ℕ → Layer → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {Chain : List (ℕ × PBConstr) → ℕ → ℕ → List Node → List Layer → Prop}
    {BackAt : List (ℕ × PBConstr) → ℕ → List Node → Back → Prop}
    {layerIdx : Layer → ℕ} {layerNodes : Layer → List Node} {layerOuts : Layer → List Out}
    {nodeSt : Node → St} {nodeS : Node → ℕ} {outU : Out → Node}
    {mkBack : Layer → List St → List (ℕ × ℕ) → Back} {backLayer : Back → Layer}
    {n : ℕ} {layFn : ℕ → List St} {choices : ℕ → List Choice}
    {step : ℕ → St → Choice → St} {accept : St → Bool}
    {deadLayer : ℕ → List St → List (ℕ × ℕ) → ProofLog → List Out → ProofLog × List (ℕ × ℕ)}
    {backAll : ProofLog → List St → List (ℕ × ℕ) → List Layer → ProofLog × List Back}
    (hbackNil : ∀ e A dl, backAll e A dl [] = (e, []))
    (hbackCons : ∀ e A dl r rs, backAll e A dl (r :: rs) =
      let d := deadLayer (layerIdx r) A dl e (layerOuts r)
      let A' := ((layerNodes r).map nodeSt).filter fun st =>
        (choices (layerIdx r)).any fun b => step (layerIdx r) st b ∈ A
      let q := backAll d.1 A' d.2 rs
      (q.1, mkBack r A dl :: q.2))
    (hbackLayer : ∀ r A dl, backLayer (mkBack r A dl) = r)
    (hChain : ∀ {db V j L' r rs}, Chain db V j L' (r :: rs) →
      layerIdx r + 1 = j ∧ LayOk (layerIdx r) db V r ∧
        (layerOuts r).map outU = layerNodes r ∧
        (∀ o ∈ layerOuts r, OutOk (layerIdx r) db V L' o) ∧
        Chain db V (layerIdx r) (layerNodes r) rs)
    (hChainMono : ∀ {db db' V j L' rs}, Sub db db' → Chain db V j L' rs → Chain db' V j L' rs)
    (hLayMap : ∀ {i db V r}, LayOk i db V r → (layerNodes r).map nodeSt = layFn i)
    (hDead : ∀ {i A dl L' os e db}, i < n → Run e db →
      (∀ o ∈ os, OutOk i db e.var L' o) → DeadOk db dl →
      (∀ t ∈ L', nodeSt t ∉ A → ∃ k, (nodeS t, k) ∈ dl) →
      ∃ db', Run (deadLayer i A dl e os).1 db' ∧ Sub db db' ∧
        DeadOk db' (deadLayer i A dl e os).2 ∧
        (∀ o ∈ os, ((choices i).any fun b => step i (nodeSt (outU o)) b ∈ A) = false →
          ∃ k, (nodeS (outU o), k) ∈ (deadLayer i A dl e os).2) ∧
        (deadLayer i A dl e os).1.var = e.var)
    (hMkBackAt : ∀ {db db' V L' r A dl}, Sub db db' → layerIdx r < n →
      LayOk (layerIdx r) db V r → (layerOuts r).map outU = layerNodes r →
      (∀ o ∈ layerOuts r, OutOk (layerIdx r) db V L' o) →
      A = DynamicProgramming.liveStates layFn choices step accept
        (n - (layerIdx r + 1)) (layerIdx r + 1) →
      DeadOk db dl → (∀ t ∈ L', nodeSt t ∉ A → ∃ k, (nodeS t, k) ∈ dl) →
      BackAt db' V L' (mkBack r A dl))
    (rs : List Layer) (e : ProofLog) (A : List St) (dl : List (ℕ × ℕ)) (j : ℕ)
    (L' : List Node) (db : List (ℕ × PBConstr))
    (h : Run e db) (hch : Chain db e.var j L' rs) (hj : j ≤ n)
    (hA : A = DynamicProgramming.liveStates layFn choices step accept (n - j) j)
    (hdl : DeadOk db dl) (hcov : ∀ t ∈ L', nodeSt t ∉ A → ∃ k, (nodeS t, k) ∈ dl) :
    ∃ db', Run (backAll e A dl rs).1 db' ∧ Sub db db' ∧
      (∀ x ∈ (backAll e A dl rs).2, ∃ next, BackAt db' e.var next x) ∧
      (backAll e A dl rs).2.map backLayer = rs ∧ (backAll e A dl rs).1.var = e.var := by
  induction rs generalizing e A dl j L' db with
  | nil =>
    rw [hbackNil]
    exact ⟨db, h, Sub.refl _, by simp, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨hij, hlay, houts, hout, hc⟩ := hChain hch
    have hi : layerIdx r < n := by omega
    obtain ⟨db₁, h₁, s₁, hd₁, hall₁, hv₁⟩ := hDead hi h hout hdl hcov
    have hA' : ((layerNodes r).map nodeSt).filter (fun st =>
        (choices (layerIdx r)).any fun b => step (layerIdx r) st b ∈ A) =
        DynamicProgramming.liveStates layFn choices step accept (n - layerIdx r) (layerIdx r) := by
      rw [DynamicProgramming.liveStates_sub_of_lt layFn choices step accept hi, hLayMap hlay,
        hA, hij]
    obtain ⟨db', h', s', hall, hmap, hv⟩ := ih (deadLayer (layerIdx r) A dl e (layerOuts r)).1 _
      (deadLayer (layerIdx r) A dl e (layerOuts r)).2
      (layerIdx r) (layerNodes r) db₁ h₁ (hv₁ ▸ hChainMono s₁ hc) (by omega) hA' hd₁
      (fun t ht hn => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (houts ▸ ht)
        exact hall₁ o ho (by simpa [List.mem_filter, List.mem_map_of_mem ht] using hn))
    rw [hbackCons]
    refine ⟨db', h', s₁.trans s', fun x hx => ?_, by simp [hmap, hbackLayer], hv.trans hv₁⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨L', hMkBackAt (s₁.trans s') hi hlay houts hout (by rw [hA, hij]) hdl hcov⟩
    · exact (hall x hx).imp fun _ hnx => hv₁ ▸ hnx

/-- Specialized backward-pass specification directly for `emitBackAll`, `DPChain`, and
`DPBackAt`. -/
theorem emitBackAll_spec {Choice Layer Node Out Back : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {DeadOk : List (ℕ × PBConstr) → List (ℕ × ℕ) → Prop}
    {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {aloClause : List Node → PBConstr}
    {layerIdx : Layer → ℕ} {layerNodes : Layer → List Node} {layerOuts : Layer → List Out}
    {layerAlo : Layer → ℕ} {nodeSt : Node → St} {nodeS : Node → ℕ} {outU : Out → Node}
    {mkBack : Layer → List St → List (ℕ × ℕ) → Back}
    {backLayer : Back → Layer} {backAlive : Back → List St} {backDead : Back → List (ℕ × ℕ)}
    {n : ℕ} {layFn : ℕ → List St} {choices : ℕ → List Choice}
    {step : ℕ → St → Choice → St} {accept : St → Bool}
    {deadLayer : ℕ → List St → List (ℕ × ℕ) → ProofLog → List Out → ProofLog × List (ℕ × ℕ)}
    (hbl : ∀ r A dl, backLayer (mkBack r A dl) = r)
    (hba : ∀ r A dl, backAlive (mkBack r A dl) = A)
    (hbd : ∀ r A dl, backDead (mkBack r A dl) = dl)
    (hNodeMono : ∀ {i db db' V V' u}, Sub db db' → V ≤ V' → NodeOk i db V u → NodeOk i db' V' u)
    (hOutMono : ∀ {i db db' V V' L' o}, Sub db db' → V ≤ V' → OutOk i db V L' o →
      OutOk i db' V' L' o)
    (hDeadMono : ∀ {db db' dl}, Sub db db' → DeadOk db dl → DeadOk db' dl)
    (hDead : ∀ {i A dl L' os e db}, i < n → Run e db →
      (∀ o ∈ os, OutOk i db e.var L' o) → DeadOk db dl →
      (∀ t ∈ L', nodeSt t ∉ A → ∃ k, (nodeS t, k) ∈ dl) →
      ∃ db', Run (deadLayer i A dl e os).1 db' ∧ Sub db db' ∧
        DeadOk db' (deadLayer i A dl e os).2 ∧
        (∀ o ∈ os, ((choices i).any fun b => step i (nodeSt (outU o)) b ∈ A) = false →
          ∃ k, (nodeS (outU o), k) ∈ (deadLayer i A dl e os).2) ∧
        (deadLayer i A dl e os).1.var = e.var)
    (rs : List Layer) (e : ProofLog) (A : List St) (dl : List (ℕ × ℕ)) (j : ℕ)
    (L' : List Node) (db : List (ℕ × PBConstr)) (h : Run e db)
    (hch : DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk aloClause
      db e.var j L' rs)
    (hj : j ≤ n)
    (hA : A = DynamicProgramming.liveStates layFn choices step accept (n - j) j)
    (hdl : DeadOk db dl) (hcov : ∀ t ∈ L', nodeSt t ∉ A → ∃ k, (nodeS t, k) ∈ dl) :
    let res := emitBackAll layerIdx layerNodes layerOuts nodeSt choices step deadLayer mkBack
      e A dl rs
    ∃ db', Run res.1 db' ∧ Sub db db' ∧
      (∀ x ∈ res.2, ∃ next, DPBackAt layerIdx layerNodes layerOuts layerAlo nodeSt nodeS outU
        backLayer backAlive backDead n layFn choices step accept NodeOk OutOk aloClause DeadOk
        db' e.var next x) ∧
      res.2.map backLayer = rs ∧ res.1.var = e.var :=
  emitBack_spec
    (LayOk := DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk aloClause)
    (OutOk := OutOk)
    (Chain := DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk
      aloClause)
    (BackAt := DPBackAt layerIdx layerNodes layerOuts layerAlo nodeSt nodeS outU backLayer
      backAlive backDead n layFn choices step accept NodeOk OutOk aloClause DeadOk)
    (layerIdx := layerIdx) (layerNodes := layerNodes) (layerOuts := layerOuts)
    (nodeSt := nodeSt) (nodeS := nodeS) (outU := outU)
    (mkBack := mkBack) (backLayer := backLayer)
    (layFn := layFn) (choices := choices) (step := step) (accept := accept)
    (deadLayer := deadLayer)
    (backAll := emitBackAll layerIdx layerNodes layerOuts nodeSt choices step deadLayer mkBack)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hbl
    (fun h => h) (fun s hc => hc.mono hNodeMono hOutMono s le_rfl) (fun hl => hl.lay)
    hDead
    (fun s hi hlay houts hout hA' hd hc =>
      DPBackAt.mono hNodeMono hOutMono hDeadMono
        ⟨(hbl _ _ _).symm ▸ hi, (hbl _ _ _).symm ▸ hlay, (hbl _ _ _).symm ▸ houts,
          (hbl _ _ _).symm ▸ hout, by simp [hbl, hba, hA'], (hbd _ _ _).symm ▸ hd,
          by simpa [hba, hbd] using hc⟩ s le_rfl)
    rs e A dl j L' db h hch hj hA hdl hcov

/-- Generic specification for the forward pass over layers `i, …, n`: builds each layer's nodes,
transitions, and at-least-one constraint, returning `(rn, rs)` with `DPLayOk` on `rn` and
`DPChain` on `rs`. -/
theorem emitFwd_spec {Layer Node Out : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {NodeOk : ℕ → List (ℕ × PBConstr) → ℕ → Node → Prop}
    {OutOk : ℕ → List (ℕ × PBConstr) → ℕ → List Node → Out → Prop}
    {D : List (Literal ℕ)} {n : ℕ}
    (mkLayerRec : ℕ → List Node → List Out → ℕ → Layer)
    (layerIdx : Layer → ℕ) (layerNodes : Layer → List Node) (layerOuts : Layer → List Out)
    (layerAlo : Layer → ℕ) (nodeSt : Node → St) (nodeS : Node → ℕ) (outU : Out → Node)
    (outSucc : Out → ℕ) (layFn : ℕ → List St) (nextL : ℕ → List St → List St)
    (mkLayer : ℕ → ProofLog → List St → ProofLog × List Node)
    (trans : ℕ → List Node → ProofLog → List Node → ProofLog × List Out)
    (fwd : ℕ → ℕ → ProofLog → List Node → ℕ → List Layer → ProofLog × List Layer)
    (hIdx : ∀ i L os a, layerIdx (mkLayerRec i L os a) = i)
    (hNodes : ∀ i L os a, layerNodes (mkLayerRec i L os a) = L)
    (hOuts : ∀ i L os a, layerOuts (mkLayerRec i L os a) = os)
    (hAlo : ∀ i L os a, layerAlo (mkLayerRec i L os a) = a)
    (hLaySucc : ∀ i, layFn (i + 1) = nextL i (layFn i))
    (hfwd0 : ∀ i e L a recs, fwd 0 i e L a recs = (e, mkLayerRec i L [] a :: recs))
    (hfwdSucc : ∀ k i e L a recs, fwd (k + 1) i e L a recs =
      let r₁ := mkLayer (i + 1) e (nextL i (L.map nodeSt))
      let r₂ := trans i r₁.2 r₁.1 L
      let e' := r₂.1.push [.step (.rup (clause (D.map Std.Internal.Sat.Literal.negate ++
        r₁.2.map fun u => (nodeS u, true)))
        (.neg :: r₂.2.map (fun o => .id (outSucc o)) ++ [.id a]))] 1 0
      fwd k (i + 1) e' r₁.2 r₂.1.next (mkLayerRec i L r₂.2 a :: recs))
    (hNodeMono : ∀ {i db db' V V' u}, Sub db db' → V ≤ V' → NodeOk i db V u → NodeOk i db' V' u)
    (hOutMono : ∀ {i db db' V V' L' o}, Sub db db' → V ≤ V' → OutOk i db V L' o →
      OutOk i db' V' L' o)
    (hNodeS : ∀ {i db V u}, NodeOk i db V u → nodeS u < V)
    (hRup : ∀ {e db c h}, Run e db → rup db c h = true → (∀ v ∈ c.vars, v < e.var) →
      Run (e.push [.step (.rup c h)] 1 0) ((e.next, c.normalize) :: db) ∧
        Sub db ((e.next, c.normalize) :: db))
    (hDvar : ∀ {e db}, Run e db → ∀ l ∈ D, l.1 < e.var)
    (hMkLayer : ∀ {i e db}, i < n → Run e db →
      ∃ db₁, Run (mkLayer (i + 1) e (layFn (i + 1))).1 db₁ ∧ Sub db db₁ ∧
        (mkLayer (i + 1) e (layFn (i + 1))).2.map nodeSt = layFn (i + 1) ∧
        (∀ u ∈ (mkLayer (i + 1) e (layFn (i + 1))).2,
          NodeOk (i + 1) db₁ (mkLayer (i + 1) e (layFn (i + 1))).1.var u) ∧
        e.var ≤ (mkLayer (i + 1) e (layFn (i + 1))).1.var)
    (hTrans : ∀ {i e db L L'}, i < n → Run e db →
      (∀ u ∈ L, NodeOk i db e.var u) → (∀ t ∈ L', NodeOk (i + 1) db e.var t) →
      L'.map nodeSt = nextL i (L.map nodeSt) →
      ∃ db₂, Run (trans i L' e L).1 db₂ ∧ Sub db db₂ ∧
        (trans i L' e L).2.map outU = L ∧
        (∀ o ∈ (trans i L' e L).2, OutOk i db₂ (trans i L' e L).1.var L' o) ∧
        (trans i L' e L).1.var = e.var)
    (hRupAlo : ∀ {i db V L L'} {outs : List Out} {a}, i < n → outs.map outU = L →
      (∀ o ∈ outs, OutOk i db V L' o) →
      lookup db a = some (clause (D.map Std.Internal.Sat.Literal.negate ++
        L.map fun u => (nodeS u, true))).normalize →
      rup db (clause (D.map Std.Internal.Sat.Literal.negate ++ L'.map fun u => (nodeS u, true)))
        (.neg :: outs.map (fun o => .id (outSucc o)) ++ [.id a]) = true) :
    ∀ (k i : ℕ) (e : ProofLog) (L : List Node) (a : ℕ) (recs : List Layer)
      (db : List (ℕ × PBConstr)), i + k = n → Run e db →
      DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk
        (fun M => clause (D.map Std.Internal.Sat.Literal.negate ++ M.map fun u => (nodeS u, true)))
        i db e.var (mkLayerRec i L [] a) →
      DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk
        (fun M => clause (D.map Std.Internal.Sat.Literal.negate ++ M.map fun u => (nodeS u, true)))
        db e.var i L recs →
      recs.map layerIdx = (List.range i).reverse →
      ∃ db', Run (fwd k i e L a recs).1 db' ∧ Sub db db' ∧
        ∃ rn rs, (fwd k i e L a recs).2 = rn :: rs ∧
          DPLayOk layerIdx layerNodes layerAlo nodeSt layFn NodeOk
            (fun M => clause (D.map Std.Internal.Sat.Literal.negate ++
              M.map fun u => (nodeS u, true)))
            n db' (fwd k i e L a recs).1.var rn ∧
          DPChain layerIdx layerNodes layerOuts layerAlo nodeSt outU layFn NodeOk OutOk
            (fun M => clause (D.map Std.Internal.Sat.Literal.negate ++
              M.map fun u => (nodeS u, true)))
            db' (fwd k i e L a recs).1.var n (layerNodes rn) rs ∧
          rs.map layerIdx = (List.range n).reverse := by
  intro k
  induction k with
  | zero =>
    intro i e L a recs db hk h hL hc hidx
    obtain rfl : i = n := by omega
    rw [hfwd0]
    exact ⟨db, h, Sub.refl _, _, recs, rfl, hL, by rwa [hNodes], hidx⟩
  | succ k ih =>
    intro i e L a recs db hk h hL hc hidx
    have hi : i < n := by omega
    have hLl : L.map nodeSt = layFn i := by simpa [hNodes] using hL.lay
    have hLnodes : ∀ u ∈ L, NodeOk i db e.var u := by simpa [hNodes] using hL.nodes
    have hLalo : lookup db a = some (clause (D.map Std.Internal.Sat.Literal.negate ++
        L.map fun u => (nodeS u, true))).normalize := by simpa [hNodes, hAlo] using hL.alo
    have hnextEq : nextL i (L.map nodeSt) = layFn (i + 1) := by rw [hLl, hLaySucc]
    obtain ⟨db₁, h₁, s₁, hmap₁, hok₁, hv₁⟩ := hMkLayer hi h
    rw [← hnextEq] at h₁ hmap₁ hok₁ hv₁
    set r₁ := mkLayer (i + 1) e (nextL i (L.map nodeSt))
    obtain ⟨db₂, h₂, s₂, hmap₂, hok₂, hv₂⟩ := hTrans hi h₁
      (fun u hu => hNodeMono s₁ hv₁ (hLnodes u hu)) hok₁ hmap₁
    set r₂ := trans i r₁.2 r₁.1 L
    obtain ⟨h₃, s₃⟩ := hRup h₂ (hRupAlo hi hmap₂ hok₂ (s₂ _ _ (s₁ _ _ hLalo)))
      fun _ hv => vars_clause_append (hDvar h₂) (fun _ hl => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
        exact hv₂ ▸ hNodeS (hok₁ t ht)) hv
    have hs := s₁.trans (s₂.trans s₃)
    obtain ⟨db', h', s', rest⟩ := ih (i + 1) _ r₁.2 r₂.1.next (mkLayerRec i L r₂.2 a :: recs) _
      (by omega) h₃
      ⟨hIdx .., (hNodes ..).symm ▸ hmap₁.trans hnextEq,
        (hNodes ..).symm ▸ fun u hu => hNodeMono (s₂.trans s₃) (by simp [hv₂]) (hok₁ u hu),
        by simpa [hNodes, hAlo] using lookup_cons_self⟩
      ⟨(hIdx ..).symm ▸ rfl,
        ⟨rfl, by simpa [hIdx, hNodes] using hLl,
          by simpa [hIdx, hNodes] using fun u hu =>
            hNodeMono hs (by simp [hv₂, hv₁]) (hLnodes u hu),
          by simpa [hNodes, hAlo] using hs _ _ hLalo⟩,
        by simpa [hOuts, hNodes] using hmap₂,
        by simpa [hIdx, hOuts] using fun o ho => hOutMono s₃ (by simp) (hok₂ o ho),
        by simpa [hIdx, hNodes] using hc.mono hNodeMono hOutMono hs (by simp [hv₂, hv₁])⟩
      (by simp [List.range_succ, hIdx, hidx])
    rw [hfwdSucc]
    exact ⟨db', h', hs.trans s', rest⟩

/-- Filter-emitting a list of single-step RUP clauses `D ⇒ lit a` with hints `hs a` and outputs
`mkOut a e.next`, preserving `ProofLog.var`. -/
theorem emitRupFilter_spec {α γ : Type*} {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {ElemOk : List (ℕ × PBConstr) → ℕ → α → Prop} {D : List (Literal ℕ)}
    {f : ProofLog → List α → ProofLog × List γ} (cond : α → Bool)
    (lit : α → Literal ℕ) (hs : α → List Hint) (mkOut : α → ℕ → γ)
    (hnil : ∀ e, f e [] = (e, []))
    (hcons : ∀ e a as, f e (a :: as) =
      if cond a then
        let r := f (e.push [.step (.rup (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit a]))
          (hs a))] 1 0) as
        (r.1, mkOut a e.next :: r.2)
      else f e as)
    (hElemMono : ∀ {db db' V a}, Sub db db' → ElemOk db V a → ElemOk db' V a)
    (hRup : ∀ {e db c h}, Run e db → rup db c h = true → (∀ v ∈ c.vars, v < e.var) →
      Run (e.push [.step (.rup c h)] 1 0) ((e.next, c.normalize) :: db) ∧
        Sub db ((e.next, c.normalize) :: db))
    (hDvar : ∀ {e db}, Run e db → ∀ l ∈ D, l.1 < e.var)
    (hStep : ∀ {e db a}, Run e db → ElemOk db e.var a → cond a = true →
      rup db (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit a])) (hs a) = true ∧
        (lit a).1 < e.var)
    (xs : List α) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : Run e db) (hxs : ∀ a ∈ xs, ElemOk db e.var a) :
    ∃ db', Run (f e xs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (f e xs).2, ∃ a ∈ xs, ∃ k, y = mkOut a k ∧
        lookup db' k = some (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit a])).normalize) ∧
      (∀ a ∈ xs, cond a = true → ∃ k, mkOut a k ∈ (f e xs).2) ∧ (f e xs).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec (f := f) (cond := cond)
    (nextLog := fun e a => e.push [.step (.rup
      (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit a])) (hs a))] 1 0)
    (mkOut := fun a e => mkOut a e.next) (ElemOk := ElemOk)
    (OutOk := fun db a y => ∃ k, y = mkOut a k ∧
      lookup db k = some (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit a])).normalize)
    hnil hcons hElemMono (fun s ⟨k, hy, hl⟩ => ⟨k, hy, s _ _ hl⟩)
    (fun hr he hc => by
      obtain ⟨hrup, hlv⟩ := hStep hr he hc
      obtain ⟨h₁, s₁⟩ := hRup hr hrup fun _ hv => vars_clause_append (hDvar hr) (by simp [hlv]) hv
      exact ⟨_, h₁, s₁, ⟨_, rfl, lookup_cons_self⟩, rfl⟩)
    xs e db h hxs
  exact ⟨db', h', s', fun y hy => by
      obtain ⟨a, ha, -, h1⟩ := hys y hy
      exact ⟨a, ha, h1⟩,
    fun a ha hc => by
      obtain ⟨e', he'⟩ := hcov a ha hc
      exact ⟨e'.next, he'⟩, hv⟩

/-- Generic specification of a backward dead-layer pass: refutes every node whose outgoing choices
all leave `A`, using `rup_dead_succ_clause` and `emitRupFilter_spec`. -/
theorem emitDeadLayer_spec {Out Tr Choice : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {OutOk : List (ℕ × PBConstr) → ℕ → Out → Prop}
    {D : List (Literal ℕ)} {A : List St} {dl : List (ℕ × ℕ)}
    {f : ProofLog → List Out → ProofLog × List (ℕ × ℕ)}
    (choices : List Choice) (outU : Out → ℕ) (outSt : Out → St) (outTr : Out → List Tr)
    (trTgtS : Tr → ℕ) (outSucc : Out → ℕ) (step : St → Choice → St)
    (hnil : ∀ e, f e [] = (e, []))
    (hcons : ∀ e o os, f e (o :: os) =
      if choices.any (fun b => step (outSt o) b ∈ A) then f e os
      else
        let r := f (e.push [.step (.rup (clause (D.map Std.Internal.Sat.Literal.negate ++
          [(outU o, false)])) (.neg :: (outTr o).map (fun x => .id (dlook dl (trTgtS x))) ++
          [.id (outSucc o)]))] 1 0) os
        (r.1, (outU o, e.next) :: r.2))
    (hOutMono : ∀ {db db' V o}, Sub db db' → OutOk db V o → OutOk db' V o)
    (hRup : ∀ {e db c h}, Run e db → rup db c h = true → (∀ v ∈ c.vars, v < e.var) →
      Run (e.push [.step (.rup c h)] 1 0) ((e.next, c.normalize) :: db) ∧
        Sub db ((e.next, c.normalize) :: db))
    (hDvar : ∀ {e db}, Run e db → ∀ l ∈ D, l.1 < e.var)
    (hDead : ∀ {db V o}, OutOk db V o → (∀ b ∈ choices, step (outSt o) b ∉ A) →
      ∀ x ∈ outTr o, ∃ k, (trTgtS x, k) ∈ dl)
    (hSucc : ∀ {db V o}, OutOk db V o →
      ∃ c : PBConstr, lookup db (outSucc o) = some c.normalize ∧
        ∀ σ K, (∀ l ∈ D, l ∈ K) → (∀ x ∈ outTr o, (trTgtS x, false) ∈ K) →
          Consistent σ K → c.normalize.Holds σ → σ (outU o) = false)
    (hVar : ∀ {db V o}, OutOk db V o → outU o < V)
    (os : List Out) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : Run e db)
    (hos : ∀ o ∈ os, OutOk db e.var o)
    (hdl : ∀ x ∈ dl, lookup db x.2 =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++ [(x.1, false)])).normalize) :
    ∃ db', Run (f e os).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (f e os).2, lookup db' y.2 =
        some (clause (D.map Std.Internal.Sat.Literal.negate ++ [(y.1, false)])).normalize) ∧
      (∀ o ∈ os, (choices.any fun b => step (outSt o) b ∈ A) = false →
        ∃ k, (outU o, k) ∈ (f e os).2) ∧ (f e os).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitRupFilter_spec (Run := Run) (D := D) (f := f)
    (cond := fun o => !(choices.any fun b => step (outSt o) b ∈ A))
    (lit := fun o => (outU o, false))
    (hs := fun o => .neg :: (outTr o).map (fun x => .id (dlook dl (trTgtS x))) ++ [.id (outSucc o)])
    (mkOut := fun o k => (outU o, k))
    (ElemOk := fun db V o => (∀ x ∈ dl, lookup db x.2 =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++ [(x.1, false)])).normalize) ∧
      OutOk db V o)
    hnil (fun e o os => by
      rw [hcons]
      cases choices.any (fun b => step (outSt o) b ∈ A) <;> rfl)
    (fun s ⟨hd, ho⟩ => ⟨fun x hx => s _ _ (hd x hx), hOutMono s ho⟩) hRup hDvar
    (fun _ ⟨hdl', ho⟩ hany => by
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hany
      exact ⟨rup_dead_succ_clause trTgtS hdl' (hDead ho hany) (hSucc ho), hVar ho⟩)
    os e db h fun o ho => ⟨hdl, hos o ho⟩
  exact ⟨db', h', s', fun y hy => by
      obtain ⟨_, _, _, rfl, hl⟩ := hys y hy
      exact hl,
    fun o ho hf => hcov o ho (by simp [hf]), hv⟩

/-- Generic specification of a per-layer value-removal pass: emits `D ⇒ lit b` for every value `b`
whose successors from every node of the layer leave `A`, using `rup_rem_clause` and
`emitRupFilter_spec`. -/
theorem emitRemLayer_spec {Node Out Val OutRec : Type*}
    {Run : ProofLog → List (ℕ × PBConstr) → Prop}
    {StateOk : List (ℕ × PBConstr) → ℕ → Prop} {ValOk : Val → Prop}
    {D : List (Literal ℕ)} {L : List Node} {outs : List Out} {A : List St}
    {dl : List (ℕ × ℕ)} {alo : ℕ}
    {f : ProofLog → List Val → ProofLog × List OutRec}
    (nodeS : Node → ℕ) (outU : Out → Node) (outSt : Out → St)
    (tauOf : Out → Val → ℕ) (tgtS : Out → Val → ℕ) (step : St → Val → St)
    (lit : Val → Literal ℕ) (mkOut : Val → ℕ → OutRec) (hmap : outs.map outU = L)
    (hnil : ∀ e, f e [] = (e, []))
    (hcons : ∀ e b bs, f e (b :: bs) =
      if outs.all (fun o => step (outSt o) b ∉ A) then
        let r := f (e.push [.step (.rup (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit b]))
          (.neg :: outs.map (fun o => .id (dlook dl (tgtS o b))) ++
            outs.map (fun o => .id (tauOf o b)) ++ [.id alo]))] 1 0) bs
        (r.1, mkOut b e.next :: r.2)
      else f e bs)
    (hStMono : ∀ {db db' V}, Sub db db' → StateOk db V → StateOk db' V)
    (hRup : ∀ {e db c h}, Run e db → rup db c h = true → (∀ v ∈ c.vars, v < e.var) →
      Run (e.push [.step (.rup c h)] 1 0) ((e.next, c.normalize) :: db) ∧
        Sub db ((e.next, c.normalize) :: db))
    (hDvar : ∀ {e db}, Run e db → ∀ l ∈ D, l.1 < e.var)
    (hDead : ∀ {db V}, StateOk db V → ∀ x ∈ dl, lookup db x.2 =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++ [(x.1, false)])).normalize)
    (hAlo : ∀ {db V}, StateOk db V → lookup db alo =
      some (clause (D.map Std.Internal.Sat.Literal.negate ++
        L.map fun u => (nodeS u, true))).normalize)
    (hOut : ∀ {db V b}, StateOk db V → ValOk b →
      (∀ o ∈ outs, step (outSt o) b ∉ A) → ∀ o ∈ outs,
        (∃ k, (tgtS o b, k) ∈ dl) ∧
        ∃ c : PBConstr, lookup db (tauOf o b) = some c.normalize ∧
          ∀ σ, c.normalize.Holds σ → σ (nodeS (outU o)) = true →
            Literal.eval σ (lit b).negate = true → σ (tgtS o b) = true)
    (hLitVar : ∀ {e db b}, Run e db → StateOk db e.var → ValOk b → (lit b).1 < e.var)
    (bs : List Val) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : Run e db)
    (hst : StateOk db e.var) (hbs : ∀ b ∈ bs, ValOk b) :
    ∃ db', Run (f e bs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (f e bs).2, ∃ b ∈ bs, ∃ k, y = mkOut b k ∧
        lookup db' k = some (clause (D.map Std.Internal.Sat.Literal.negate ++ [lit b])).normalize) ∧
      (∀ b ∈ bs, (outs.all fun o => step (outSt o) b ∉ A) = true →
        ∃ k, mkOut b k ∈ (f e bs).2) ∧ (f e bs).1.var = e.var :=
  emitRupFilter_spec (Run := Run) (D := D) (f := f)
    (cond := fun b => outs.all fun o => step (outSt o) b ∉ A) (lit := lit)
    (hs := fun b => .neg :: outs.map (fun o => .id (dlook dl (tgtS o b))) ++
      outs.map (fun o => .id (tauOf o b)) ++ [.id alo])
    (mkOut := mkOut) (ElemOk := fun db V b => StateOk db V ∧ ValOk b)
    hnil hcons (fun s ⟨hx, hb⟩ => ⟨hStMono s hx, hb⟩) hRup hDvar
    (fun {_ _ b} hr ⟨hx, hb⟩ hall =>
      let ho := hOut hx hb (by simpa using hall)
      ⟨rup_rem_clause nodeS outU (fun o => tauOf o b) (fun o => tgtS o b) hmap
        (hDead hx) (fun o h => (ho o h).1) (fun o h => (ho o h).2) (hAlo hx),
        hLitVar hr hx hb⟩)
    bs e db h fun b hb => ⟨hst, hbs b hb⟩

end Inst

end Cslib.Logic.PL.VeriPB.Knapsack

end
