/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick
import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick.Forward
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
import CslibFrontier.Foundations.Data.List.LookupBEq

/-!
# The two-equality knapsack propagator: acceptance and exactness

The checker accepts the proof of the two-equality knapsack propagator
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick`) on every instance, and the
propagator removes exactly the unsupported values: those of the items, of the weight and of the
profit. Both are proved, not checked when the proof runs.

**Acceptance** (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.checkRed_propagate`). The proof runs
and the database it reaches holds the removal clause `D ⇒ [x ≠ v]`
(`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remClause_iff`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remSClause_iff`) of every removed value
(`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.runTop_propagate`). The encoding semantics, proof-run
invariant (`Inst.Run`), node/transition proofs, and forward pass live in
`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick.Encoding` and
`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick.Forward`; this file proves the
last-layer sum-linking clauses (`Inst.sSteps_spec`), the backward pass (`Inst.deadFinal_spec`,
`Inst.deadLayer_spec`, `Inst.backAll_spec`), the removal clauses (`Inst.remLayer_spec`,
`Inst.remSum_spec`), and the end-to-end acceptance and exactness theorems.

**The encoding** is exact (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_formula_iff`): the
assignments satisfying the formula and agreeing with the antecedent are exactly those whose direct
literals pick a value of the current domain of each item, of `W` and of `P`, the values of `W` and
`P` being the weight and the profit of the items' values.

**Exactness** (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removed_iff`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedW_iff`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedP_iff`). A value is *supported* when some
choice of values of the current domains of the items, with that value, has its weight and its
profit in theirs (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.Solution`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedN`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedS`). A removed value is unsupported because
the checker's soundness makes its derived clause `D ⇒ [x ≠ v]` hold at every solution of the
formula (`Inst.holds_of_run`), and a supported value gives
one, the direct literals of a choice (`Inst.asg`), agreeing
with the antecedent. An unsupported value is removed because the layers are exactly the states
reachable under the current domains (`Inst.mem_lay_iff`)
and the backward pass keeps exactly the states with a feasible completion
(`DynamicProgramming.mem_liveStates_iff`). So the remaining values of `W` and
`P` are exactly the weights and profits of the feasible states of the last layer, and their
bounds, the least and greatest of them, are exact too.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.weight`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.profit`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.Solution`: the weight and the profit of a choice of
  values, and the solutions under the current domains.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedN`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedS`: supported values.

## Main results

* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_formula_iff`: the solutions of the encoding
  under the antecedent are exactly the choices of values of the current domains with the weight
  and the profit in theirs.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.runTop_propagate`: the propagator's proof runs and
  derives the removal clause of every removed value, whose meaning is
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remClause_iff` and
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remSClause_iff`.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.checkRed_propagate`: the checker accepts every proof
  of the propagator.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removed_iff`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedW_iff`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedP_iff`: the propagator removes exactly the
  unsupported values of the current domains.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
* [S. Gocht, C. McCreesh, J. Nordström, *An Auditable Constraint Programming
  Solver*][GochtMcCreeshNordstrom2022]
-/

namespace Cslib.Logic.PL.VeriPB.Knapsack.Trick

open PBConstr
open Knapsack.Inst (part part_def part_add_part lhs_sumTerms holds_clause consistent_append
  slack_fwd rup_clause holds_clause_negD_false holds_clause_negD_iff alo_conflict_clause
  vars_clause_append
  rup_dead_clause emitRupFilter_spec emitDeadLayer_spec emitRemLayer_spec emitMap_spec
  emitFlatMap_spec emitBackAll_spec DPBackAt lit_of vars_add polEval_add vars_clause Sub)

namespace Inst

variable (I : Inst)

/-! ### The sums at the last layer -/

/-- The coefficients of the sum `s`. -/
def sA (s : Bool) : ℕ → ℕ → ℕ := if s then I.cp else I.cw

/-- The first inequality of the sum `s`: at least its sum over the items. -/
def sLink₁ (s : Bool) : PBConstr := if s then I.linkP₁ else I.linkW₁

/-- The second inequality of the sum `s`: at most its sum over the items. -/
def sLink₂ (s : Bool) : PBConstr := if s then I.linkP₂ else I.linkW₂

theorem cD_up (s : Bool) (i : ℕ) (st : St) :
    I.cD i st (sUp s) = I.dimC (I.sA s) true i (sCoord s st) := by
  cases s <;> rfl

theorem cD_down (s : Bool) (i : ℕ) (st : St) :
    I.cD i st (sUp s + 1) = I.dimC (I.sA s) false i (I.tot (I.sA s) i - sCoord s st) := by
  cases s <;> rfl

theorem sLink₁_eq (s : Bool) :
    I.sLink₁ s = ⟨I.terms (I.sA s) true I.n ++ sTerms (I.sDom s) (I.sBase s) false,
      sTot (I.sDom s)⟩ := by
  cases s <;> rfl

theorem sLink₂_eq (s : Bool) :
    I.sLink₂ s = ⟨I.terms (I.sA s) false I.n ++ sTerms (I.sDom s) (I.sBase s) true,
      I.tot (I.sA s) I.n⟩ := by
  cases s <;> rfl

theorem wBase_le_sBase (s : Bool) : I.wBase ≤ I.sBase s := by
  cases s <;> simp [sBase, pBase]

scoped grind_pattern wBase_le_sBase => I.sBase s

theorem sBase_add_le_M (s : Bool) : I.sBase s + (I.sDom s).length ≤ I.M := by
  cases s <;> simp [sBase, sDom, M, pBase]

theorem lookup_sums {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) (s : Bool) :
    lookup db (if s then 3 else 1) = some (I.sLink₁ s).normalize ∧
      lookup db (if s then 4 else 2) = some (I.sLink₂ s).normalize ∧
      lookup db (sAlo s) = some (alo (I.sBase s) (I.sDom s).length).normalize ∧
      lookup db (sAmo s) = some (amo (I.sBase s) (I.sDom s).length).normalize := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := I.lookup_fixed h
  cases s <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

theorem nodup_link (a : ℕ → ℕ → ℕ) (pol pol' : Bool) (s : Bool) :
    ((I.terms a pol I.n ++ sTerms (I.sDom s) (I.sBase s) pol').map termVar).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨I.nodup_terms a pol I.n, nodup_sTerms _ _ _, fun x hx y hy => ?_⟩
  have := I.vars_terms hx
  have := (vars_sTerms hy).1
  grind [wBase]

/-- The `↑` partial state of a node of the last layer plus the second inequality of the sum
bounds the sum's value from below. -/
theorem link_up (s : Bool) {σ : ℕ → Bool} {st : St} {z : ℕ} (hz : I.M ≤ z)
    (hA : ((impl [(z, true)] (I.dimC (I.sA s) true I.n (sCoord s st))).normalize.add
      (I.sLink₂ s).normalize).Holds σ) (hzσ : σ z = true) :
    sCoord s st ≤ sPart σ (I.sDom s) (I.sBase s) true := by
  have h1 := slack_fwd (c := I.dimC (I.sA s) true I.n (sCoord s st)) (z := z)
    (fun h => Nat.not_lt_of_ge (le_trans (I.off_le_wBase le_rfl) (le_trans I.wBase_le_M hz))
      (I.vars_dimC h)) (I.nodup_terms _ true I.n) σ
  have h2 := slack_normalize (c := I.sLink₂ s) ((I.sLink₂_eq s).symm ▸ I.nodup_link _ _ _ s) σ
  have h3 := part_add_part σ (I.flat (I.sA s)) true (I.off I.n)
  simp only [holds_add_iff, sLink₂_eq, dimC, Knapsack.Inst.dimC, lhs_sumTerms, hzσ, ite_true,
    lhs_append, lhs_sTerms, terms_eq, Bool.not_true, sPart_def, tot_eq] at h1 h2 h3 hA ⊢
  omega

/-- The `↓` partial state of a node of the last layer plus the first inequality of the sum bounds
the sum's value from above. -/
theorem link_down (s : Bool) {σ : ℕ → Bool} {st : St} {z : ℕ} (hz : I.M ≤ z)
    (hb : sCoord s st ≤ I.tot (I.sA s) I.n)
    (hA : ((impl [(z, true)] (I.dimC (I.sA s) false I.n
      (I.tot (I.sA s) I.n - sCoord s st))).normalize.add (I.sLink₁ s).normalize).Holds σ)
    (hzσ : σ z = true) : sPart σ (I.sDom s) (I.sBase s) true ≤ sCoord s st := by
  have h1 := slack_fwd (c := I.dimC (I.sA s) false I.n (I.tot (I.sA s) I.n - sCoord s st))
    (z := z)
    (fun h => Nat.not_lt_of_ge (le_trans (I.off_le_wBase le_rfl) (le_trans I.wBase_le_M hz))
      (I.vars_dimC h)) (I.nodup_terms _ false I.n) σ
  have h2 := slack_normalize (c := I.sLink₁ s) ((I.sLink₁_eq s).symm ▸ I.nodup_link _ _ _ s) σ
  have h3 := part_add_part σ (I.flat (I.sA s)) true (I.off I.n)
  have h4 := sPart_add σ (I.sDom s) (I.sBase s) true
  simp only [holds_add_iff, sLink₁_eq, dimC, Knapsack.Inst.dimC, lhs_sumTerms, hzσ, ite_true,
    lhs_append, lhs_sTerms, terms_eq, Bool.not_true, sPart_def, tot_eq] at h1 h2 h3 h4 hb hA ⊢
  omega

/-- The literals that make the other positions of the sum `s` false. -/
def othersFalseS (s : Bool) (k : ℕ) : List (Literal ℕ) :=
  ((List.range (I.sDom s).length).filter (· != k)).map fun k' => (I.sBase s + k', false)

/-- **A clause `S_t ⇒ [s ≠ u]` runs**, for a node `t` of the last layer and a value `u` of the
current domain of the sum `s` other than its coordinate. -/
theorem sSteps_spec (s : Bool) {k : ℕ} {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db)
    {t : Node} (ht : I.NodeOk I.n db e.var t) (hk : k < (I.sDom s).length)
    (hne : dval (I.sDom s) k ≠ sCoord s t.st) :
    ∃ db', I.Run (e.push (I.sSteps s t k e) 2 0) db' ∧ Sub db db' ∧
      lookup db' (e.next + 1) = some (I.sClause s t k).normalize := by
  obtain ⟨hl₁, hl₂, -, hamo⟩ := I.lookup_sums h s
  have hb : sCoord s t.st ≤ I.tot (I.sA s) I.n :=
    match s with | false => ht.bnd.1 | true => ht.bnd.2
  have key : ∃ c, polEval db (if sCoord s t.st < dval (I.sDom s) k then
        [PolOp.id (t.fwd (sUp s + 1)), .id (if s then 3 else 1), .add]
      else [PolOp.id (t.fwd (sUp s)), .id (if s then 4 else 2), .add]) [] = some [c] ∧
      (∀ v ∈ c.vars, v < e.var) ∧ (c.terms.map termVar).Nodup ∧
      ∀ σ, (∀ d < 4, σ (t.z d) = true) → PicksD σ (I.sDom s) (I.sBase s) k → ¬ c.Holds σ := by
    by_cases hlt : sCoord s t.st < dval (I.sDom s) k
    · have hd : sUp s + 1 < 4 := by cases s <;> decide
      have hf := ht.fw _ hd
      refine ⟨_, by simp [hlt, polEval_add hf hl₁],
        fun v hv => (vars_add hv).elim (I.vars_of_lookup h hf v) (I.vars_of_lookup h hl₁ v),
        nodup_termVar_normalize _, fun σ hz hp hA => ?_⟩
      have := I.link_down s (z := t.z (sUp s + 1)) (le_trans ht.nv (Nat.le_add_right _ _)) hb
        (by simpa [cD_down] using hA) (hz _ hd)
      grind [sPart_true hp]
    · have hd : sUp s < 4 := by cases s <;> decide
      have hf := ht.fw _ hd
      refine ⟨_, by simp [hlt, polEval_add hf hl₂],
        fun v hv => (vars_add hv).elim (I.vars_of_lookup h hf v) (I.vars_of_lookup h hl₂ v),
        nodup_termVar_normalize _, fun σ hz hp hA => ?_⟩
      have := I.link_up s (z := t.z (sUp s)) (le_trans ht.nv (Nat.le_add_right _ _))
        (by simpa [cD_up] using hA) (hz _ hd)
      grind [sPart_true hp]
  obtain ⟨c, hp, hvc, hnd, hsem⟩ := key
  obtain ⟨h₁, s₁⟩ := Run.pol I h hp hvc
  have hr : rup ((e.next, c) :: db) (I.sClause s t k)
      [.neg, .id (sAmo s), .id (t.fwd 4), .id e.next] = true :=
    rup_clause <| Knapsack.Inst.RupOk.id_imp (L := I.othersFalseS s k) (s₁.apply hamo)
      (nodup_termVar_normalize _) (fun σ hσ hc l hl => by
        obtain ⟨k', ⟨hk', hne'⟩, rfl⟩ := by
          simpa [othersFalseS, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] using hl
        simpa using eq_false_of_amo ((holds_normalize _ _).1 hc) hk
          (lit_of hσ (by simp [Std.Internal.Sat.Literal.negate])) hk' hne')
      (rupOk_node_fwd (s₁.apply ht.sf) (by simp [Std.Internal.Sat.Literal.negate])
        (Knapsack.Inst.RupOk.id_conflict lookup_cons_self hnd fun σ hσ hc =>
          hsem σ (fun d hd => by
            rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
              exact lit_of hσ (by simp))
            (picksD_iff.2 ⟨hk, lit_of hσ (by simp [Std.Internal.Sat.Literal.negate]),
              fun k' hk' hne' =>
              lit_of hσ (by simp [othersFalseS, hk', hne'])⟩) hc))
  obtain ⟨h₂, s₂⟩ := Run.rup I h₁ hr fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    rcases (by simpa using hl : l = (t.S, false) ∨ l = (I.sBase s + k, false)) with rfl | rfl
    · exact I.nodeSteps_vars ht
    · exact lt_of_lt_of_le (Nat.add_lt_add_left hk _) (le_trans (I.sBase_add_le_M s) h.base.base_le)
  exact ⟨_, by simpa [Knapsack.Inst.push_push, sSteps] using h₂, s₁.trans s₂,
    by simp [lookup_cons]⟩

/-- The clauses `S ⇒ [s ≠ u]` in the database. -/
private def SlOk (db : List (ℕ × PBConstr)) (sl : List ((ℕ × Bool × ℕ) × ℕ)) : Prop :=
  ∀ x ∈ sl,
    lookup db x.2 = some (clause [(x.1.1, false), (I.sBase x.1.2.1 + x.1.2.2, false)]).normalize

private theorem SlOk.mono {db db' : List (ℕ × PBConstr)} {sl : List ((ℕ × Bool × ℕ) × ℕ)}
    (h : I.SlOk db sl) (hs : Sub db db') : I.SlOk db' sl := fun x hx => hs.apply (h x hx)

theorem mem_others {s : Bool} {t : Node} {k : ℕ} :
    k ∈ I.others s t ↔ k ∈ livePos (I.sDom s) ∧ dval (I.sDom s) k ≠ sCoord s t.st := by
  simp [others]

private theorem sAll_spec {t : Node} (xs : List (Bool × ℕ)) (e : ProofLog)
    (db : List (ℕ × PBConstr)) (h : I.Run e db) (ht : I.NodeOk I.n db e.var t)
    (hxs : ∀ x ∈ xs, x.2 ∈ I.others x.1 t) :
    ∃ db', I.Run (I.sAll t e xs).1 db' ∧ Sub db db' ∧ I.SlOk db' (I.sAll t e xs).2 ∧
      (I.sAll t e xs).2.map (·.1) = xs.map (fun x => (t.S, x)) ∧
      (I.sAll t e xs).1.var = e.var := by
  obtain ⟨db', h', s', hmap, hsl, hv⟩ := emitMap_spec (f := I.sAll t)
    (step := fun e x => (e.push (I.sSteps x.1 t x.2 e) 2 0, ((t.S, x.1, x.2), e.next + 1)))
    (key := Prod.fst) (keyIn := fun x => (t.S, x))
    (ElemOk := fun db V x => I.NodeOk I.n db V t ∧ x.2 ∈ I.others x.1 t)
    (OutOk := fun db _ y =>
      lookup db y.2 = some (clause [(y.1.1, false), (I.sBase y.1.2.1 + y.1.2.2, false)]).normalize)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s ⟨ht', hx⟩ => ⟨ht'.mono I s le_rfl, hx⟩)
    (fun s hy => s.apply hy)
    (fun {e' db' x} hr ⟨ht', hx⟩ => by
      obtain ⟨hkl, hne⟩ := I.mem_others.1 hx
      obtain ⟨db₁, h₁, s₁, hl₁⟩ := I.sSteps_spec x.1 hr ht' (mem_livePos.1 hkl).1 hne
      exact ⟨db₁, h₁, s₁, rfl, hl₁, by simp [ProofLog.push]⟩)
    xs e db h (fun x hx => ⟨ht, hxs x hx⟩)
  exact ⟨db', h', s', hsl, hmap, hv⟩

private theorem sLayer_spec (ts : List Node) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run e db) (hts : ∀ t ∈ ts, I.NodeOk I.n db e.var t) :
    ∃ db', I.Run (I.sLayer e ts).1 db' ∧ Sub db db' ∧ I.SlOk db' (I.sLayer e ts).2 ∧
      (∀ t ∈ ts, ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ (I.sLayer e ts).2) ∧
      (I.sLayer e ts).1.var = e.var := by
  obtain ⟨db', h', s', hsl, hcov, hv⟩ := emitFlatMap_spec (f := I.sLayer)
    (step := fun e t => I.sAll t e ((I.others false t).map (false, ·) ++
      (I.others true t).map (true, ·)))
    (ElemOk := fun db V t => I.NodeOk I.n db V t)
    (OutOk := fun db y =>
      lookup db y.2 = some (clause [(y.1.1, false), (I.sBase y.1.2.1 + y.1.2.2, false)]).normalize)
    (Cov := fun t ys => ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ ys)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s ht => ht.mono I s le_rfl) (fun s hy => s.apply hy)
    (fun {e' db' t} hr ht => by
      obtain ⟨db₁, h₁, s₁, hsl₁, hmap₁, hv₁⟩ := I.sAll_spec
        ((I.others false t).map (false, ·) ++ (I.others true t).map (true, ·)) e' db' hr ht
        (fun x hx => by
          simp only [List.mem_append, List.mem_map] at hx
          rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact hk)
      refine ⟨db₁, h₁, s₁, hsl₁, fun s k hk => ?_, hv₁⟩
      have hmem : (t.S, s, k) ∈ (I.sAll t e' ((I.others false t).map (false, ·) ++
          (I.others true t).map (true, ·))).2.map (·.1) := by
        rw [hmap₁]
        cases s <;> simp [hk]
      obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hmem
      exact ⟨y.2, hy1 ▸ hy⟩)
    ts e db h hts
  exact ⟨db', h', s', hsl, fun t ht s k hk => by
    obtain ⟨ys, hsub, hc⟩ := hcov t ht
    obtain ⟨m, hm⟩ := hc s k hk
    exact ⟨m, hsub _ hm⟩, hv⟩

/-! ### The backward pass -/

/-- The refutations `dl` are in the database. -/
def DeadOk (db : List (ℕ × PBConstr)) (dl : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ dl, lookup db x.2 = some (I.deadClause x.1).normalize

theorem DeadOk.mono {db db' : List (ℕ × PBConstr)} {dl : List (ℕ × ℕ)}
    (h : I.DeadOk db dl) (hs : Sub db db') : I.DeadOk db' dl := fun x hx => hs.apply (h x hx)

private theorem vars_antecedent_lt {e : ProofLog} {db : List (ℕ × PBConstr)}
    (h : I.Run e db) {l : Literal ℕ} (hl : l ∈ I.antecedent) : l.1 < e.var :=
  lt_of_lt_of_le (I.vars_antecedent hl) h.base.base_le

theorem mem_antecedent_sum (s : Bool) {k : ℕ} (hk : k < (I.sDom s).length)
    (hl : dlive (I.sDom s) k = false) : (I.sBase s + k, false) ∈ I.antecedent := by
  cases s <;> simp only [antecedent, sDom, sBase, List.mem_append, List.mem_filterMap,
    List.mem_range, Bool.false_eq_true, ↓reduceIte] at hk hl ⊢
  · exact .inl (.inr ⟨k, hk, by simp [hl]⟩)
  · exact .inr ⟨k, hk, by simp [hl]⟩

theorem mem_antecedent_item {j k : ℕ} (hj : j < I.n) (hk : k < I.len j)
    (hl : dlive (I.dom j) k = false) : (I.var j k, false) ∈ I.antecedent := by
  simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact .inl (.inl ⟨j, hj, k, hk, by simp [hl]⟩)

theorem deadSum_spec {st : St} (h : I.feasible st = false) :
    ∀ k ∈ livePos (I.sDom (I.deadSum st)), dval (I.sDom (I.deadSum st)) k ≠
      sCoord (I.deadSum st) st := by
  intro k hk
  cases hd : I.deadSum st <;> rw [hd] at hk
  · simp only [deadSum, List.any_eq_false, beq_iff_eq] at hd
    exact hd k hk
  · simp only [feasible, show (livePos I.wDom).any (fun k => dval I.wDom k == st.1) = true from hd,
      Bool.true_and, List.any_eq_false, beq_iff_eq] at h
    exact h k hk

private theorem holds_clause_neg2 {σ : ℕ → Bool} {a b : ℕ}
    (hc : (clause [(a, false), (b, false)]).normalize.Holds σ) :
    σ a = false ∨ σ b = false := by
  rw [holds_normalize, holds_clause] at hc
  simpa using hc

/-- **The refutations of the infeasible states of the last layer run**, from their clauses
`S_t ⇒ [s ≠ u]` and the at-least-one constraint of the sum. -/
private theorem deadFinal_spec {sl : List ((ℕ × Bool × ℕ) × ℕ)} (ts : List Node) (e : ProofLog)
    (db : List (ℕ × PBConstr)) (h : I.Run e db) (hts : ∀ t ∈ ts, I.NodeOk I.n db e.var t)
    (hsl : I.SlOk db sl)
    (hcov : ∀ t ∈ ts, ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ sl) :
    ∃ db', I.Run (I.deadFinal sl e ts).1 db' ∧ Sub db db' ∧
      I.DeadOk db' (I.deadFinal sl e ts).2 ∧
      (∀ t ∈ ts, I.feasible t.st = false → ∃ k, (t.S, k) ∈ (I.deadFinal sl e ts).2) ∧
      (I.deadFinal sl e ts).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov', hv⟩ := emitRupFilter_spec (Run := I.Run) (D := I.antecedent)
    (f := I.deadFinal sl) (cond := fun t => !I.feasible t.st) (lit := fun t => (t.S, false))
    (hs := fun t => let s := I.deadSum t.st
      .neg :: (I.others s t).map (fun k => .id (plook sl (t.S, s, k))) ++ [.id (sAlo s)])
    (mkOut := fun t k => (t.S, k))
    (ElemOk := fun db V t => I.SlOk db sl ∧ I.NodeOk I.n db V t ∧
      ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ sl)
    (fun _ => rfl) (fun _ t _ => by
      simp only [deadFinal]
      cases I.feasible t.st <;> rfl)
    (fun s ⟨hs', ht, hc⟩ => ⟨hs'.mono I s, ht.mono I s le_rfl, hc⟩)
    (fun hr hrup hv => Run.rup I hr hrup hv) (fun hr _ => I.vars_antecedent_lt hr)
    (fun {_ _ t} hr ⟨hsl', ht, hct⟩ hf => by
      have hfF : I.feasible t.st = false := by simpa using hf
      set s := I.deadSum t.st
      refine ⟨rup_dead_clause (D := I.antecedent) (lit := (t.S, false)) (xs := I.others s t)
        (fun k => plook sl (t.S, s, k)) (fun k => I.sBase s + k)
        (fun k hk => ⟨_, hsl' _ (List.pairLookup_mem 0 (hct s k hk)), fun σ hσ hc =>
          (holds_clause_neg2 hc).resolve_left <| by
            simp [lit_of hσ (v := t.S) (b := true) (by simp [Std.Internal.Sat.Literal.negate])]⟩)
        ⟨_, (I.lookup_sums hr s).2.2.1, fun σ hσ hc => by
          rw [holds_normalize, holds_alo] at hc
          obtain ⟨k, hk, hσk⟩ := hc
          by_cases hl : dlive (I.sDom s) k = true
          · have hkl : k ∈ livePos (I.sDom s) := mem_livePos.2 ⟨hk, hl⟩
            have hko := I.mem_others.2 ⟨hkl, I.deadSum_spec hfF k hkl⟩
            have := lit_of hσ (v := I.sBase s + k) (b := false)
              (List.mem_append_left _ (List.mem_map.2 ⟨k, hko, rfl⟩))
            simp [this] at hσk
          · have := lit_of hσ (v := I.sBase s + k) (b := false)
              (List.mem_append_right _ (List.mem_append_left _
                (I.mem_antecedent_sum s hk (by simpa using hl))))
            simp [this] at hσk⟩, I.nodeSteps_vars ht⟩)
    ts e db h fun t ht => ⟨hsl, hts t ht, hcov t ht⟩
  exact ⟨db', h', s', fun y hy => by
      obtain ⟨_, _, _, rfl, hl⟩ := hys y hy
      exact hl,
    fun t ht hf => hcov' t ht (by simp [hf]), hv⟩

/-- **The refutations of an earlier layer run**: a state all of whose targets are refuted is
refuted by RUP. -/
theorem deadLayer_spec {i : ℕ} (hi : i < I.n) {A : List St} {dl : List (ℕ × ℕ)}
    {L' : List Node} (os : List Out) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run e db)
    (hos : ∀ o ∈ os, I.OutOk i db e.var L' o) (hdl : I.DeadOk db dl)
    (hL' : ∀ t ∈ L', t.st ∉ A → ∃ k, (t.S, k) ∈ dl) :
    ∃ db', I.Run (I.deadLayer i A dl e os).1 db' ∧ Sub db db' ∧
      I.DeadOk db' (I.deadLayer i A dl e os).2 ∧
      (∀ o ∈ os, ((livePos (I.dom i)).any fun k => I.succ i o.u.st k ∈ A) = false →
        ∃ k, (o.u.S, k) ∈ (I.deadLayer i A dl e os).2) ∧
      (I.deadLayer i A dl e os).1.var = e.var :=
  emitDeadLayer_spec (Run := I.Run) (D := I.antecedent) (A := A) (dl := dl)
    (f := I.deadLayer i A dl) (OutOk := fun db V o => I.OutOk i db V L' o) (livePos (I.dom i))
    (·.u.S) (·.u.st) (·.tr) (·.tgt.S) (·.succ) (I.succ i)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s ho => ho.mono I s le_rfl)
    (fun hr hrup hv => Run.rup I hr hrup hv) (fun hr _ => I.vars_antecedent_lt hr)
    (fun ho hany x hx => by
      obtain ⟨htm, hts, -, -⟩ := I.trOk_iff.1 (ho.tr x hx)
      exact hL' _ htm fun hA => hany _ (ho.pos ▸ List.mem_map_of_mem hx) (hts ▸ hA))
    (fun ho => ⟨_, ho.succ, fun _ _ hD hT hσ hc => I.succ_false hi hD hT hσ hc⟩)
    (fun ho => I.nodeSteps_vars ho.u) os e db h hos hdl

/-- What the backward pass returns for a layer `r` before the last: its facts, the alive states
and the refutations of the layer `next` after it. -/
abbrev BackAt (db : List (ℕ × PBConstr)) (V : ℕ) (next : List Node) (x : Back) : Prop :=
  DPBackAt Layer.i Layer.nodes Layer.outs Layer.alo Node.st Node.S Out.u Back.layer Back.alive
    Back.dead I.n I.lay (fun j => livePos (I.dom j)) I.succ I.feasible I.NodeOk I.OutOk
    I.aloClause I.DeadOk db V next x

theorem BackAt.mono {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {next : List Node}
    {x : Back} (h : I.BackAt db V next x) (hs : Sub db db')
    (hV : V ≤ V') : I.BackAt db' V' next x :=
  DPBackAt.mono (fun hs hV hu => hu.mono I hs hV) (fun hs hV ho => ho.mono I hs hV)
    (fun hs hd => hd.mono I hs) h hs hV

/-- **The backward pass runs.** -/
theorem backAll_spec (rs : List Layer) (e : ProofLog) (A : List St) (dl : List (ℕ × ℕ)) (j : ℕ)
    (L' : List Node) (db : List (ℕ × PBConstr)) (h : I.Run e db) (hch : I.Chain db e.var j L' rs)
    (hj : j ≤ I.n) (hA : A = I.alive j) (hdl : I.DeadOk db dl)
    (hcov : ∀ t ∈ L', t.st ∉ A → ∃ k, (t.S, k) ∈ dl) :
    ∃ db', I.Run (I.backAll e A dl rs).1 db' ∧ Sub db db' ∧
      (∀ x ∈ (I.backAll e A dl rs).2, ∃ next, I.BackAt db' e.var next x) ∧
      (I.backAll e A dl rs).2.map (·.layer) = rs ∧ (I.backAll e A dl rs).1.var = e.var :=
  emitBackAll_spec (Run := I.Run) (DeadOk := I.DeadOk) (NodeOk := I.NodeOk) (OutOk := I.OutOk)
    (aloClause := I.aloClause) (layerIdx := Layer.i) (layerNodes := Layer.nodes)
    (layerOuts := Layer.outs) (layerAlo := Layer.alo) (nodeSt := Node.st) (nodeS := Node.S)
    (outU := Out.u) (mkBack := Back.mk) (backLayer := Back.layer) (backAlive := Back.alive)
    (backDead := Back.dead) (n := I.n) (layFn := I.lay) (choices := fun j => livePos (I.dom j))
    (step := I.succ) (accept := I.feasible) (deadLayer := I.deadLayer)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun hs hV hu => hu.mono I hs hV) (fun hs hV ho => ho.mono I hs hV)
    (fun hs hd => hd.mono I hs)
    (fun hi hr ho hd hc => I.deadLayer_spec hi _ _ _ hr ho hd hc)
    rs e A dl j L' db h hch hj hA hdl hcov

/-! ### The removals -/

theorem remClause_eq_clause (i k : ℕ) :
    I.remClause i k = clause (I.negD ++ [(I.var i k, false)]) := rfl

private theorem remLayer_spec {next : List Node} {r : Layer} {A : List St}
    {dl : List (ℕ × ℕ)} (ks : List ℕ) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run e db) (hx : I.BackAt db e.var next ⟨r, A, dl⟩)
    (hks : ∀ k ∈ ks, k ∈ livePos (I.dom r.i)) :
    ∃ db', I.Run (I.remLayer r A dl e ks).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remLayer r A dl e ks).2, y.1.1 = r.i ∧ y.1.2 ∈ ks ∧
        lookup db' y.2 = some (I.remClause r.i y.1.2).normalize) ∧
      (∀ k ∈ ks, (r.outs.all fun o => I.succ r.i o.u.st k ∉ A) = true →
        ∃ m, ((r.i, k), m) ∈ (I.remLayer r A dl e ks).2) ∧
      (I.remLayer r A dl e ks).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitRemLayer_spec (Run := I.Run)
    (StateOk := fun db V => I.BackAt db V next ⟨r, A, dl⟩)
    (ValOk := fun k => k ∈ livePos (I.dom r.i)) (D := I.antecedent) (L := r.nodes)
    (outs := r.outs) (A := A) (dl := dl) (alo := r.alo) (f := I.remLayer r A dl)
    Node.S Out.u (·.u.st) (·.tau) (fun o k => (o.tgtOf k).S) (I.succ r.i)
    (fun k => (I.var r.i k, false)) (fun k m => ((r.i, k), m)) hx.outs
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s hx' => BackAt.mono I hx' s le_rfl)
    (fun hr hrup hv => Run.rup I hr hrup hv) (fun hr _ => I.vars_antecedent_lt hr)
    (fun hx' => hx'.dead) (fun hx' => hx'.lay.alo)
    (fun hx' hk hall o ho => by
      obtain ⟨y, hy, hf, rfl⟩ := List.find?_of_mem_map ((hx'.out o ho).pos.symm ▸ hk)
      obtain ⟨hym, hys, -, hyl⟩ := I.trOk_iff.1 ((hx'.out o ho).tr y hy)
      have ht : o.tgtOf y.pos = y.tgt := by simp [Out.tgtOf, hf]
      have hτ : o.tau y.pos = y.id := by simp [Out.tau, hf]
      exact ⟨ht ▸ hx'.cover _ hym (hys ▸ hall o ho), _, hτ ▸ hyl, fun _ hc hu hlit =>
        ht ▸ I.holds_trClause.1 hc hu (by simpa [Std.Internal.Sat.Literal.negate] using hlit)⟩)
    (fun hr hx' hk => lt_of_lt_of_le (I.var_lt (i := I.n) hx'.lt (mem_livePos.1 hk).1)
      (le_trans I.wBase_le_M hr.base.base_le))
    ks e db h hx hks
  exact ⟨db', h', s', fun y hy => by
    obtain ⟨k, hk, m, rfl, hl⟩ := hys y hy
    exact ⟨rfl, hk, hl⟩, hcov, hv⟩

private theorem remAll_spec (xs : List Back) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run e db) (hxs : ∀ x ∈ xs, ∃ next, I.BackAt db e.var next x) :
    ∃ db', I.Run (I.remAll e xs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remAll e xs).2, y.1.2 ∈ livePos (I.dom y.1.1) ∧ y.1.1 < I.n ∧
        lookup db' y.2 = some (I.remClause y.1.1 y.1.2).normalize) ∧
      (∀ x ∈ xs, ∀ k ∈ livePos (I.dom x.layer.i),
        (x.layer.outs.all fun o => I.succ x.layer.i o.u.st k ∉ x.alive) = true →
        ∃ m, ((x.layer.i, k), m) ∈ (I.remAll e xs).2) ∧ (I.remAll e xs).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFlatMap_spec (f := I.remAll)
    (step := fun e x => I.remLayer x.layer x.alive x.dead e (livePos (I.dom x.layer.i)))
    (ElemOk := fun db V x => ∃ next, I.BackAt db V next x)
    (OutOk := fun db y => y.1.2 ∈ livePos (I.dom y.1.1) ∧ y.1.1 < I.n ∧
      lookup db y.2 = some (I.remClause y.1.1 y.1.2).normalize)
    (Cov := fun x ys => ∀ k ∈ livePos (I.dom x.layer.i),
      (x.layer.outs.all fun o => I.succ x.layer.i o.u.st k ∉ x.alive) = true →
      ∃ m, ((x.layer.i, k), m) ∈ ys)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s ⟨nx, hn⟩ => ⟨nx, BackAt.mono I hn s le_rfl⟩)
    (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, s.apply h3⟩)
    (fun {e' db' x} hr ⟨nx, hx⟩ => by
      obtain ⟨db₁, h₁, s₁, hys₁, hcov₁, hv₁⟩ :=
        I.remLayer_spec (livePos (I.dom x.layer.i)) e' db' hr hx (fun _ hk => hk)
      exact ⟨db₁, h₁, s₁, fun y hy => by
        obtain ⟨h1, h2, h3⟩ := hys₁ y hy
        exact ⟨h1 ▸ h2, h1 ▸ hx.lt, h1 ▸ h3⟩, hcov₁, hv₁⟩)
    xs e db h hxs
  exact ⟨db', h', s', hys, fun x hx k hk hall => by
    obtain ⟨ys, hsub, hc⟩ := hcov x hx
    obtain ⟨m, hm⟩ := hc k hk hall
    exact ⟨m, hsub _ hm⟩, hv⟩

theorem remSClause_eq_clause (s : Bool) (k : ℕ) :
    I.remSClause s k = clause (I.negD ++ [(I.sBase s + k, false)]) := rfl

/-- **The removals of the values of the sum `s` run.** -/
private theorem remSum_spec (s : Bool) {L : List Node} {sl : List ((ℕ × Bool × ℕ) × ℕ)}
    {dl : List (ℕ × ℕ)} {a : ℕ} (ks : List ℕ) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run e db) (hsl : I.SlOk db sl) (hdl : I.DeadOk db dl)
    (ha : lookup db a = some (I.aloClause L).normalize)
    (hcov : ∀ t ∈ L, ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ sl)
    (hdc : ∀ t ∈ L, I.feasible t.st = false → ∃ m, (t.S, m) ∈ dl)
    (hks : ∀ k ∈ ks, k ∈ livePos (I.sDom s)) :
    ∃ db', I.Run (I.remSum s L sl dl a e ks).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remSum s L sl dl a e ks).2, y.1 ∈ ks ∧
        lookup db' y.2 = some (I.remSClause s y.1).normalize) ∧
      (∀ k ∈ ks, (L.all fun t => !(I.feasible t.st && sCoord s t.st == dval (I.sDom s) k)) =
        true → ∃ m, (k, m) ∈ (I.remSum s L sl dl a e ks).2) ∧
      (I.remSum s L sl dl a e ks).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov', hv⟩ := emitRupFilter_spec (Run := I.Run) (D := I.antecedent)
    (f := I.remSum s L sl dl a)
    (cond := fun k => L.all fun t => !(I.feasible t.st && sCoord s t.st == dval (I.sDom s) k))
    (lit := fun k => (I.sBase s + k, false))
    (hs := fun k => .neg :: L.map (fun t => .id (if I.feasible t.st then plook sl (t.S, s, k)
      else plook dl t.S)) ++ [.id a])
    (mkOut := fun k m => (k, m))
    (ElemOk := fun db _ k => I.SlOk db sl ∧ I.DeadOk db dl ∧
      lookup db a = some (I.aloClause L).normalize ∧ k ∈ livePos (I.sDom s))
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s' ⟨h1, h2, h3, hk⟩ => ⟨h1.mono I s', h2.mono I s', s'.apply h3, hk⟩)
    (fun hr hrup hv => Run.rup I hr hrup hv) (fun hr _ => I.vars_antecedent_lt hr)
    (fun {_ _ k} hr ⟨hsl', hdl', ha', hk⟩ hall => by
      refine ⟨rup_dead_clause (D := I.antecedent) (lit := (I.sBase s + k, false)) (xs := L)
        (fun t => if I.feasible t.st then plook sl (t.S, s, k) else plook dl t.S)
        (·.S) (fun t ht => ?_) ⟨_, ha', fun σ hσ => alo_conflict_clause Node.S
          (fun m hm => hσ m (by simp [hm])) fun t ht => lit_of hσ (v := t.S) (b := false)
          (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩))⟩, ?_⟩
      · by_cases hf : I.feasible t.st = true
        · simp only [hf, ↓reduceIte]
          have hne : dval (I.sDom s) k ≠ sCoord s t.st := by
            have := List.all_eq_true.1 hall t ht
            simp only [hf, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at this
            exact Ne.symm this
          exact ⟨_, hsl' _ (List.pairLookup_mem 0 (hcov t ht s k (I.mem_others.2 ⟨hk, hne⟩))),
            fun σ hσ hc => (holds_clause_neg2 hc).resolve_right <| by
              simp [lit_of hσ (v := I.sBase s + k) (b := true)
                (by simp [Std.Internal.Sat.Literal.negate])]⟩
        · have hfF : I.feasible t.st = false := by simpa using hf
          simp only [hfF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, hdl' _ (List.pairLookup_mem 0 (hdc t ht hfF)), fun _ hσ hc =>
            holds_clause_negD_false (consistent_append.1 hσ).1 hc⟩
      · exact lt_of_lt_of_le (Nat.add_lt_add_left (mem_livePos.1 hk).1 _)
          (le_trans (I.sBase_add_le_M s) hr.base.base_le))
    ks e db h fun k hk => ⟨hsl, hdl, ha, hks k hk⟩
  exact ⟨db', h', s', fun y hy => by
    obtain ⟨k, hk, m, rfl, hl⟩ := hys y hy
    exact ⟨hk, hl⟩, hcov', hv⟩

/-! ### The whole proof -/

theorem remSum_cover {s : Bool} {L : List Node} {k : ℕ} (hL : L.map (·.st) = I.lay I.n)
    (h : ∀ st ∈ I.lay I.n, ¬ (I.feasible st = true ∧ sCoord s st = dval (I.sDom s) k)) :
    (L.all fun t => !(I.feasible t.st && sCoord s t.st == dval (I.sDom s) k)) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  intro t ht
  have := h t.st (hL ▸ List.mem_map_of_mem ht)
  cases hf : I.feasible t.st <;> simp_all

/-- **The whole proof runs**, and derives the removal clause of every removed value; every value
of a current domain without support in the diagram is removed. -/
private theorem emit_spec : ∃ db, I.Run I.emit.acc db ∧
    (∀ y ∈ I.emit.items, y.1.2 ∈ livePos (I.dom y.1.1) ∧ y.1.1 < I.n ∧
      lookup db y.2 = some (I.remClause y.1.1 y.1.2).normalize) ∧
    (∀ j < I.n, ∀ k ∈ livePos (I.dom j), (∀ st ∈ I.lay j, I.succ j st k ∉ I.alive (j + 1)) →
      ∃ m, ((j, k), m) ∈ I.emit.items) ∧
    (∀ s : Bool, ∀ y ∈ (if s then I.emit.ps else I.emit.ws), y.1 ∈ livePos (I.sDom s) ∧
      lookup db y.2 = some (I.remSClause s y.1).normalize) ∧
    (∀ s : Bool, ∀ k ∈ livePos (I.sDom s),
      (∀ st ∈ I.lay I.n, ¬ (I.feasible st = true ∧ sCoord s st = dval (I.sDom s) k)) →
      ∃ m, (k, m) ∈ (if s then I.emit.ps else I.emit.ws)) := by
  obtain ⟨db₂, h₂, rn, rs, hf, hrn, hc, hidx⟩ := I.forward_spec
  set f := I.forward with hfdef
  obtain ⟨db₃, h₃, s₃, hsl₃, hcov₃, hv₃⟩ := I.sLayer_spec rn.nodes f.1 db₂ h₂ hrn.nodes
  set sp := I.sLayer f.1 rn.nodes with hsp
  obtain ⟨db₄, h₄, s₄, hd₄, hall₄, hv₄⟩ := I.deadFinal_spec (sl := sp.2) rn.nodes sp.1 db₃ h₃
    (fun t ht => hv₃.symm ▸ (hrn.nodes t ht).mono I s₃ le_rfl) hsl₃ hcov₃
  set dp := I.deadFinal sp.2 sp.1 rn.nodes with hdp
  have hA : (rn.nodes.map (·.st)).filter I.feasible = I.alive I.n := by
    simp only [alive, Nat.sub_self, DynamicProgramming.liveStates, hrn.lay]
  obtain ⟨db₅, h₅, s₅, hall₅, hmap₅, hv₅⟩ := I.backAll_spec rs dp.1
    ((rn.nodes.map (·.st)).filter I.feasible) dp.2 I.n rn.nodes db₄ h₄
    (hv₄.symm ▸ hv₃.symm ▸ Chain.mono I (s₃.trans s₄) le_rfl hc) le_rfl hA hd₄
    (fun t ht hn => hall₄ t ht (by simpa [List.mem_filter, List.mem_map_of_mem ht] using hn))
  set bp := I.backAll dp.1 ((rn.nodes.map (·.st)).filter I.feasible) dp.2 rs with hbp
  obtain ⟨db₆, h₆, s₆, hys₆, hcov₆, hv₆⟩ :=
    I.remAll_spec _ _ db₅ h₅ (fun x hx => hv₅.symm ▸ hall₅ x hx)
  set rp := I.remAll bp.1 bp.2 with hrp
  have hs₆ := s₄.trans (s₅.trans s₆)
  obtain ⟨db₇, h₇, s₇, hys₇, hcov₇, -⟩ := I.remSum_spec false (L := rn.nodes) (sl := sp.2)
    (dl := dp.2) (a := rn.alo) (livePos I.wDom) rp.1 db₆ h₆ (hsl₃.mono I hs₆)
    (hd₄.mono I (s₅.trans s₆)) ((s₃.trans hs₆).apply hrn.alo) hcov₃ hall₄ (fun k hk => hk)
  set rw' := I.remSum false rn.nodes sp.2 dp.2 rn.alo rp.1 (livePos I.wDom) with hrw
  obtain ⟨db₈, h₈, s₈, hys₈, hcov₈, -⟩ := I.remSum_spec true (L := rn.nodes) (sl := sp.2)
    (dl := dp.2) (a := rn.alo) (livePos I.pDom) rw'.1 db₇ h₇ (hsl₃.mono I (hs₆.trans s₇))
    (hd₄.mono I (s₅.trans (s₆.trans s₇))) ((s₃.trans (hs₆.trans s₇)).apply hrn.alo) hcov₃ hall₄
    (fun k hk => hk)
  have he : I.emit = ⟨(I.remSum true rn.nodes sp.2 dp.2 rn.alo rw'.1 (livePos I.pDom)).1,
      rp.2, rw'.2, (I.remSum true rn.nodes sp.2 dp.2 rn.alo rw'.1 (livePos I.pDom)).2⟩ := by
    simp only [emit, ← hfdef, hf]
    rfl
  rw [he]
  refine ⟨db₈, h₈, fun y hy => ?_, fun j hj k hk hall => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hys₆ y hy
    exact ⟨h1, h2, (s₇.trans s₈).apply h3⟩
  · have hjr : j ∈ bp.2.map (fun x => x.layer.i) :=
      List.map_map .. ▸ hmap₅.symm ▸ hidx.symm ▸ by simpa using hj
    obtain ⟨x, hx, hxj⟩ := List.mem_map.1 hjr
    obtain ⟨nx, hnx⟩ := hall₅ x hx
    refine (hcov₆ x hx k (hxj ▸ hk) (List.all_eq_true.2 fun o ho => decide_eq_true ?_)).imp
      fun m hm => hxj ▸ hm
    have hst : o.u.st ∈ I.lay x.layer.i :=
      hnx.lay.lay ▸ List.mem_map_of_mem (hnx.outs ▸ List.mem_map_of_mem ho)
    exact hnx.alive.symm ▸ hxj.symm ▸ hall _ (hxj ▸ hst)
  · cases s
    · exact fun y hy => ⟨(hys₇ y hy).1, s₈.apply (hys₇ y hy).2⟩
    · exact hys₈
  · intro k hk hall
    have hcv := I.remSum_cover hrn.lay hall
    cases s
    · exact hcov₇ k hk hcv
    · exact hcov₈ k hk hcv

/-- **The propagator's proof runs, and derives the removal clause** `D ⇒ [x ≠ v]` of every removed
value: the checker, run on the formula with the direct literals preserved, reaches a database
holding the normalized removal clause of each removed value of an item, of `W` and of `P`. -/
public theorem runTop_propagate :
    ∃ s, runTop I.formula none (State.init I.formula none (some I.pres))
        I.propagate.proof.steps = some s ∧
      (∀ j k, (j, k) ∈ I.propagate.removed →
        ∃ m, lookup s.db m = some (I.remClause j k).normalize) ∧
      (∀ k ∈ I.propagate.removedW, ∃ m, lookup s.db m = some (I.remSClause false k).normalize) ∧
      ∀ k ∈ I.propagate.removedP, ∃ m, lookup s.db m = some (I.remSClause true k).normalize := by
  obtain ⟨db, h, hys, -, hss, -⟩ := I.emit_spec
  have hst := (I.state_def db I.emit.acc.next).symm
  refine ⟨I.state db I.emit.acc.next, hst ▸ h.base.run, fun j k hm => ?_, fun k hm => ?_,
    fun k hm => ?_⟩
  · obtain ⟨⟨⟨j', k'⟩, m⟩, hy, hyk⟩ := List.mem_map.1 hm
    cases hyk
    exact ⟨m, hst ▸ (hys _ hy).2.2⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    exact ⟨y.2, hst ▸ (hss false y hy).2⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    exact ⟨y.2, hst ▸ (hss true y hy).2⟩

/-- **The checker accepts the propagator's proof**, with the direct literals preserved. -/
public theorem checkRed_propagate :
    checkRed I.formula none I.propagate.proof (some I.pres) = true := by
  obtain ⟨s, hs, -⟩ := I.runTop_propagate
  rw [checkRed, hs]
  rfl

/-- **The removal clause of an item value holds exactly when** an assignment agreeing with the
antecedent does not give item `j` the value at position `k`. -/
public theorem holds_remClause_iff (j k : ℕ) (σ : ℕ → Bool) :
    (I.remClause j k).Holds σ ↔ (Consistent σ I.antecedent → σ (I.var j k) = false) := by
  rw [remClause_eq_clause]
  exact holds_clause_negD_iff I.antecedent _ σ

/-- **The removal clause of a value of a sum holds exactly when** an assignment agreeing with the
antecedent does not give the sum `s` (`W` for `false`, `P` for `true`) the value at position
`k`. -/
public theorem holds_remSClause_iff (s : Bool) (k : ℕ) (σ : ℕ → Bool) :
    (I.remSClause s k).Holds σ ↔
      (Consistent σ I.antecedent → σ ((if s then I.pBase else I.wBase) + k) = false) := by
  rw [remSClause_eq_clause]
  exact holds_clause_negD_iff I.antecedent _ σ

/-! ### The dynamic program is exact -/

/-- `∑_{j<i} a j (c j)`, the sum of a choice `c` of positions over the first `i` items. -/
def pre (a : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ := ((List.range i).map fun j => a j (c j)).sum

/-- The state of a choice after the first `i` items. -/
def stC (c : ℕ → ℕ) (i : ℕ) : St := (pre I.cw c i, pre I.cp c i)

/-- The choice `c` picks positions of the current domains for the items `i ≤ j < m`. -/
def Allowed (c : ℕ → ℕ) (i m : ℕ) : Prop := ∀ j, i ≤ j → j < m → c j ∈ livePos (I.dom j)

theorem pre_succ (a : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (i : ℕ) : pre a c (i + 1) = pre a c i + a i (c i) := by
  simp [pre, List.range_succ]

private theorem stC_succ (c : ℕ → ℕ) (i : ℕ) : I.stC c (i + 1) = I.succ i (I.stC c i) (c i) := by
  simp [stC, succ, pre_succ]

/-- **The layers are the reachable states**: the states of the choices allowed by the current
domains on the first `i` items. -/
theorem mem_lay_iff {i : ℕ} {st : St} : st ∈ I.lay i ↔ ∃ c, I.Allowed c 0 i ∧ I.stC c i = st := by
  have h := DynamicProgramming.mem_exactLayer_iff
    (layer := I.lay) (choices := fun j => livePos (I.dom j)) (step := I.succ)
    (init := (0, 0)) (stateOf := I.stC)
    rfl (fun _ _ => by simp only [lay, mem_nextL, eq_comm])
    (fun _ => rfl) (fun c j => I.stC_succ c j) (i := i) (st := st)
  simpa only [Allowed, Nat.zero_le, true_implies] using h

/-- The value at position `k` of item `j` is supported, in the dynamic program's terms. -/
private def SupN (j k : ℕ) : Prop :=
  ∃ c, I.Allowed c 0 I.n ∧ c j = k ∧ I.feasible (I.stC c I.n) = true

/-- **Completeness of the dynamic program**: if no transition by the position `k` out of layer
`j` reaches an alive state, the value is unsupported, and conversely. -/
theorem forall_not_alive_iff {j : ℕ} (hj : j < I.n) {k : ℕ} (hk : k ∈ livePos (I.dom j)) :
    (∀ st ∈ I.lay j, I.succ j st k ∉ I.alive (j + 1)) ↔ ¬ I.SupN j k := by
  have h := DynamicProgramming.forall_not_liveStates_iff
    (layer := I.lay) (choices := fun j => livePos (I.dom j)) (step := I.succ)
    (accept := I.feasible) (n := I.n) (init := (0, 0)) (stateOf := I.stC)
    rfl (fun _ _ => by simp only [lay, mem_nextL, eq_comm])
    (fun _ => rfl) (fun c j => I.stC_succ c j) hj hk
  simpa only [alive, SupN, Allowed, Nat.zero_le, true_implies] using h

/-- The value at position `k` of the sum `s` is supported, in the dynamic program's terms. -/
private def SupS (s : Bool) (k : ℕ) : Prop :=
  ∃ c, I.Allowed c 0 I.n ∧ I.feasible (I.stC c I.n) = true ∧
    sCoord s (I.stC c I.n) = dval (I.sDom s) k

theorem forall_not_final_iff (s : Bool) (k : ℕ) :
    (∀ st ∈ I.lay I.n, ¬ (I.feasible st = true ∧ sCoord s st = dval (I.sDom s) k)) ↔
      ¬ I.SupS s k := by
  simp [SupS, I.mem_lay_iff]

/-! ### The assignment of a choice -/

/-- The assignment of the direct literals that picks the position `c j` of each item `j`, `kw`
of the weight and `kp` of the profit. -/
def asg (c : ℕ → ℕ) (kw kp : ℕ) (x : ℕ) : Bool :=
  if x < I.wBase then (List.range I.n).any (fun j => x == I.var j (c j))
  else if x < I.pBase then x - I.wBase == kw else x - I.pBase == kp

theorem asg_var {c : ℕ → ℕ} (hc : ∀ j < I.n, c j < I.len j) (kw kp : ℕ) {j k : ℕ}
    (hj : j < I.n) (hk : k < I.len j) : I.asg c kw kp (I.var j k) = (k == c j) := by
  have hlt : I.var j k < I.wBase := I.var_lt hj hk
  simp only [asg, hlt, ↓reduceIte]
  cases h : (k == c j)
  · simp only [List.any_eq_false, List.mem_range, beq_iff_eq]
    intro j' hj' he
    obtain ⟨rfl, rfl⟩ := I.var_inj hk (hc j' hj') he
    simp at h
  · exact List.any_eq_true.2 ⟨j, List.mem_range.2 hj, by simp [beq_iff_eq.1 h]⟩

theorem asg_w (c : ℕ → ℕ) (kw kp : ℕ) {k : ℕ} (hk : k < I.wDom.length) :
    I.asg c kw kp (I.wBase + k) = (k == kw) := by
  simp [asg, pBase, hk]

theorem asg_p (c : ℕ → ℕ) (kw kp : ℕ) (k : ℕ) :
    I.asg c kw kp (I.pBase + k) = (k == kp) := by
  have : I.wBase ≤ I.pBase := by simp [pBase]
  simp [asg, show ¬ I.pBase + k < I.wBase by omega, show ¬ I.pBase + k < I.pBase by omega]

theorem picks_asg {c : ℕ → ℕ} (hc : ∀ j < I.n, c j < I.len j) (kw kp : ℕ) {j : ℕ}
    (hj : j < I.n) : I.Picks (I.asg c kw kp) j (c j) :=
  I.picks_iff.2 ⟨hc j hj, by simp [I.asg_var hc kw kp hj (hc j hj)],
    fun k' hk' hne => by simpa [I.asg_var hc kw kp hj hk'] using hne⟩

theorem part_of_picks {σ : ℕ → Bool} {c : ℕ → ℕ} (hc : ∀ j < I.n, I.Picks σ j (c j))
    (a : ℕ → ℕ → ℕ) : ∀ {i : ℕ}, i ≤ I.n → part σ (I.flat a) true (I.off i) = pre a c i
  | 0, _ => by simp [off, pre, part_def]
  | i + 1, hi => by
    rw [I.part_off_succ _ a true (by omega), part_of_picks hc a (by omega),
      I.rowPart_true (hc i (by omega)) a, pre_succ]

theorem picksD_w {c : ℕ → ℕ} {kw kp : ℕ} (hkw : kw < I.wDom.length) :
    PicksD (I.asg c kw kp) I.wDom I.wBase kw :=
  picksD_iff.2 ⟨hkw, by simp [I.asg_w c kw kp hkw],
    fun k' hk' hne => by simpa [I.asg_w c kw kp hk'] using hne⟩

theorem picksD_p {c : ℕ → ℕ} {kw kp : ℕ} (hkp : kp < I.pDom.length) :
    PicksD (I.asg c kw kp) I.pDom I.pBase kp :=
  picksD_iff.2 ⟨hkp, by simp [I.asg_p], fun k' _ hne => by simpa [I.asg_p] using hne⟩

/-- **The sum inequalities at an assignment picking the positions `c j` of the items, `kw` of `W`
and `kp` of `P`**: those of the weight hold exactly when the value at `kw` is the weight of `c`, and
those of the profit exactly when the value at `kp` is its profit. -/
theorem holds_links_iff {σ : ℕ → Bool} {c : ℕ → ℕ} {kw kp : ℕ}
    (hc : ∀ j < I.n, I.Picks σ j (c j)) (hkw : PicksD σ I.wDom I.wBase kw)
    (hkp : PicksD σ I.pDom I.pBase kp) :
    (I.linkW₁.Holds σ ∧ I.linkW₂.Holds σ ↔ dval I.wDom kw = pre I.cw c I.n) ∧
      (I.linkP₁.Holds σ ∧ I.linkP₂.Holds σ ↔ dval I.pDom kp = pre I.cp c I.n) := by
  have hpw := I.part_of_picks hc I.cw le_rfl
  have hpp := I.part_of_picks hc I.cp le_rfl
  have aw := part_add_part σ (I.flat I.cw) true (I.off I.n)
  have ap := part_add_part σ (I.flat I.cp) true (I.off I.n)
  have sw := sPart_add σ I.wDom I.wBase true
  have sp := sPart_add σ I.pDom I.pBase true
  have tw := sPart_true hkw
  have tp := sPart_true hkp
  simp only [linkW₁, linkW₂, linkP₁, linkP₂, Holds, lhs_append, lhs_terms, lhs_sTerms, tot_eq,
    Bool.not_true, sPart_def] at *
  constructor <;> constructor <;> intro h <;> grind

/-- **An assignment picking the positions `c j` of the items, `kw` of `W` and `kp` of `P` solves
the formula** when the weight and the profit of `c` are the values at `kw` and `kp`. -/
theorem holds_formula_of {σ : ℕ → Bool} {c : ℕ → ℕ} {kw kp : ℕ}
    (hc : ∀ j < I.n, I.Picks σ j (c j)) (hkw : PicksD σ I.wDom I.wBase kw)
    (hkp : PicksD σ I.pDom I.pBase kp)
    (hw : dval I.wDom kw = pre I.cw c I.n) (hp : dval I.pDom kp = pre I.cp c I.n) :
    ∀ c' ∈ I.formula, c'.Holds σ := by
  have hW := (I.holds_links_iff hc hkw hkp).1.2 hw
  have hP := (I.holds_links_iff hc hkw hkp).2.2 hp
  intro c' hc'
  simp only [formula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hc'
  rcases hc' with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩
  · exact hW.1
  · exact hW.2
  · exact hP.1
  · exact hP.2
  · exact (holds_alo _ _ _).2 ⟨kw, (picksD_iff.1 hkw).1, (picksD_iff.1 hkw).2.1⟩
  · exact holds_amo_of (k := kw) (picksD_iff.1 hkw).2.2
  · exact (holds_alo _ _ _).2 ⟨kp, (picksD_iff.1 hkp).1, (picksD_iff.1 hkp).2.1⟩
  · exact holds_amo_of (k := kp) (picksD_iff.1 hkp).2.2
  · exact (holds_alo _ _ _).2 ⟨c j, (I.picks_iff.1 (hc j hj)).1, (I.picks_iff.1 (hc j hj)).2.1⟩
  · exact holds_amo_of (k := c j) (I.picks_iff.1 (hc j hj)).2.2

/-- **The assignment of a choice solves the formula** when the weight and the profit are the
values it picks for `W` and `P`. -/
theorem holds_formula_asg {c : ℕ → ℕ} (hc : ∀ j < I.n, c j < I.len j) {kw kp : ℕ}
    (hkw : kw < I.wDom.length) (hkp : kp < I.pDom.length)
    (hw : dval I.wDom kw = pre I.cw c I.n) (hp : dval I.pDom kp = pre I.cp c I.n) :
    ∀ c' ∈ I.formula, c'.Holds (I.asg c kw kp) :=
  I.holds_formula_of (fun _ hj => I.picks_asg hc kw kp hj) (I.picksD_w hkw) (I.picksD_p hkp) hw hp

/-- **An assignment picking positions of the current domains agrees with the antecedent.** -/
theorem consistent_of {σ : ℕ → Bool} {c : ℕ → ℕ} {kw kp : ℕ}
    (hc : ∀ j < I.n, I.Picks σ j (c j)) (hcl : ∀ j < I.n, dlive (I.dom j) (c j) = true)
    (hkw : PicksD σ I.wDom I.wBase kw) (hkwl : dlive I.wDom kw = true)
    (hkp : PicksD σ I.pDom I.pBase kp) (hkpl : dlive I.pDom kp = true) :
    Consistent σ I.antecedent := by
  intro l hl
  simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_range] at hl
  rcases hl with (⟨j, hj, k, hk, hl⟩ | ⟨k, hk, hl⟩) | ⟨k, hk, hl⟩ <;>
    split_ifs at hl with hlv <;> cases hl
  · simp [(I.picks_iff.1 (hc j hj)).2.2 k hk (by grind [hcl j hj])]
  · simp [(picksD_iff.1 hkw).2.2 k hk (by grind)]
  · simp [(picksD_iff.1 hkp).2.2 k hk (by grind)]

/-- **The assignment of an allowed choice agrees with the antecedent.** -/
theorem consistent_asg {c : ℕ → ℕ} (hc : I.Allowed c 0 I.n) {kw kp : ℕ}
    (hkw : kw ∈ livePos I.wDom) (hkp : kp ∈ livePos I.pDom) :
    Consistent (I.asg c kw kp) I.antecedent := by
  have hc' : ∀ j < I.n, c j < I.len j := fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).1
  exact I.consistent_of (fun _ hj => I.picks_asg hc' kw kp hj)
    (fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).2) (I.picksD_w (mem_livePos.1 hkw).1)
    (mem_livePos.1 hkw).2 (I.picksD_p (mem_livePos.1 hkp).1) (mem_livePos.1 hkp).2

theorem exists_of_feasible {st : St} (h : I.feasible st = true) :
    (∃ kw ∈ livePos I.wDom, dval I.wDom kw = st.1) ∧
      ∃ kp ∈ livePos I.pDom, dval I.pDom kp = st.2 := by
  simpa [feasible, List.any_eq_true] using h

/-! ### The encoding is exact -/

/-- **The weight of a choice** `c` of positions: `∑ⱼ wⱼ vⱼ`, `vⱼ` the value at position `c j` of
item `j`. -/
@[expose] public def weight (c : ℕ → ℕ) : ℕ := ((List.range I.n).map fun j => I.cw j (c j)).sum

/-- **The profit of a choice** `c` of positions: `∑ⱼ pⱼ vⱼ`, `vⱼ` the value at position `c j` of
item `j`. -/
@[expose] public def profit (c : ℕ → ℕ) : ℕ := ((List.range I.n).map fun j => I.cp j (c j)).sum

private theorem mem_formula_item {j : ℕ} (hj : j < I.n) :
    alo (I.off j) (I.len j) ∈ I.formula ∧ amo (I.off j) (I.len j) ∈ I.formula :=
  ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩),
    List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩)⟩

/-- The exactly-one constraints of a domain and the assignment's choice in it. -/
private theorem picksD_of {σ : ℕ → Bool} {D : Dom} {base : ℕ} (h₁ : (alo base D.length).Holds σ)
    (h₂ : (amo base D.length).Holds σ) : ∃ k, PicksD σ D base k := by
  obtain ⟨k, hk, hσ⟩ := (holds_alo σ _ _).1 h₁
  exact ⟨k, picksD_iff.2 ⟨hk, hσ, fun k' hk' hne => eq_false_of_amo h₂ hk hσ hk' hne⟩⟩

private theorem picksD_iff_eval {σ : ℕ → Bool} {D : Dom} {base k : ℕ} :
    PicksD σ D base k ↔ k < D.length ∧ ∀ k' < D.length, σ (base + k') = (k' == k) := by
  rw [picksD_iff]
  refine ⟨fun ⟨hk, ht, hf⟩ =>
      ⟨hk, fun k' hk' => by by_cases h : k' = k <;> simp [h, ht, hf k' hk']⟩,
    fun ⟨hk, h⟩ => ⟨hk, by simp [h k hk], fun k' hk' hne => by simpa [h k' hk'] using hne⟩⟩

/-- **The encoding is exact**: an assignment satisfies the formula and agrees with the antecedent
exactly when its direct literals pick a position `c j` of the current domain of each item `j`, a
position `kw` of that of `W` and `kp` of that of `P`, the values at `kw` and `kp` being the weight
and the profit of `c`. -/
public theorem holds_formula_iff (σ : ℕ → Bool) :
    ((∀ c ∈ I.formula, c.Holds σ) ∧ Consistent σ I.antecedent) ↔
      ∃ c kw kp, (∀ j < I.n, c j ∈ livePos (I.dom j)) ∧ kw ∈ livePos I.wDom ∧
        kp ∈ livePos I.pDom ∧ dval I.wDom kw = I.weight c ∧ dval I.pDom kp = I.profit c ∧
        (∀ j < I.n, ∀ k < I.len j, σ (I.var j k) = (k == c j)) ∧
        (∀ k < I.wDom.length, σ (I.wBase + k) = (k == kw)) ∧
        ∀ k < I.pDom.length, σ (I.pBase + k) = (k == kp) := by
  constructor
  · rintro ⟨hF, hD⟩
    have hex : ∀ j, j < I.n → ∃ k, I.Picks σ j k := fun j hj =>
      (picksD_of (D := I.dom j) (hF _ (I.mem_formula_item hj).1)
        (hF _ (I.mem_formula_item hj).2)).imp fun _ => I.picks_iff_picksD.2
    choose! c hc using hex
    obtain ⟨kw, hpw⟩ := picksD_of (D := I.wDom) (base := I.wBase)
      (hF _ (List.mem_append_left _ (by simp))) (hF _ (List.mem_append_left _ (by simp)))
    obtain ⟨kp, hpp⟩ := picksD_of (D := I.pDom) (base := I.pBase)
      (hF _ (List.mem_append_left _ (by simp))) (hF _ (List.mem_append_left _ (by simp)))
    have hliveOf : ∀ {v : ℕ} {b : Bool}, σ v = true → (b = false → (v, false) ∈ I.antecedent) →
        b = true := fun hσ hm => by
      by_contra hb
      have := lit_of hD (hm (by simpa using hb))
      simp [hσ] at this
    have hL := I.holds_links_iff hc hpw hpp
    refine ⟨c, kw, kp,
      fun j hj => mem_livePos.2
        ⟨(I.picks_iff.1 (hc j hj)).1,
          hliveOf (I.picks_iff.1 (hc j hj)).2.1
            (I.mem_antecedent_item hj (I.picks_iff.1 (hc j hj)).1)⟩,
      mem_livePos.2 ⟨(picksD_iff.1 hpw).1,
        hliveOf (picksD_iff.1 hpw).2.1 (I.mem_antecedent_sum false (picksD_iff.1 hpw).1)⟩,
      mem_livePos.2 ⟨(picksD_iff.1 hpp).1,
        hliveOf (picksD_iff.1 hpp).2.1 (I.mem_antecedent_sum true (picksD_iff.1 hpp).1)⟩,
      hL.1.1 ⟨hF _ (List.mem_append_left _ (by simp)), hF _ (List.mem_append_left _ (by simp))⟩,
      hL.2.1 ⟨hF _ (List.mem_append_left _ (by simp)), hF _ (List.mem_append_left _ (by simp))⟩,
      fun j hj => (picksD_iff_eval.1 (I.picks_iff_picksD.1 (hc j hj))).2, (picksD_iff_eval.1 hpw).2,
      (picksD_iff_eval.1 hpp).2⟩
  · rintro ⟨c, kw, kp, hc, hkw, hkp, hw, hp, hσc, hσw, hσp⟩
    have hpk : ∀ j < I.n, I.Picks σ j (c j) := fun j hj =>
      I.picks_iff_picksD.2 (picksD_iff_eval.2 ⟨(mem_livePos.1 (hc j hj)).1, hσc j hj⟩)
    have hpw : PicksD σ I.wDom I.wBase kw := picksD_iff_eval.2 ⟨(mem_livePos.1 hkw).1, hσw⟩
    have hpp : PicksD σ I.pDom I.pBase kp := picksD_iff_eval.2 ⟨(mem_livePos.1 hkp).1, hσp⟩
    exact ⟨I.holds_formula_of hpk hpw hpp hw hp, I.consistent_of hpk
      (fun j hj => (mem_livePos.1 (hc j hj)).2) hpw (mem_livePos.1 hkw).2 hpp (mem_livePos.1 hkp).2⟩

/-! ### The removals are exactly the unsupported values -/

/-- **A solution under the current domains**: a choice `c` of positions of the current domains of
the items whose weight and profit are values of the current domains of `W` and `P`. -/
@[expose] public def Solution (c : ℕ → ℕ) : Prop :=
  (∀ j < I.n, c j ∈ livePos (I.dom j)) ∧ (∃ kw ∈ livePos I.wDom, dval I.wDom kw = I.weight c) ∧
    ∃ kp ∈ livePos I.pDom, dval I.pDom kp = I.profit c

/-- **The value at position `k` of item `j` is supported**: `j` is an item and some solution
under the current domains picks the position `k` for it. -/
@[expose] public def SupportedN (j k : ℕ) : Prop := j < I.n ∧ ∃ c, I.Solution c ∧ c j = k

/-- **The value at position `k` of the sum `s` is supported** (`W` for `false`, `P` for `true`):
the position is in the current domain and the value there is the weight, or the profit, of some
solution under the current domains. -/
@[expose] public def SupportedS (s : Bool) (k : ℕ) : Prop :=
  k ∈ livePos (if s then I.pDom else I.wDom) ∧ ∃ c, I.Solution c ∧
    dval (if s then I.pDom else I.wDom) k = if s then I.profit c else I.weight c

private theorem solution_iff (c : ℕ → ℕ) :
    I.Solution c ↔ I.Allowed c 0 I.n ∧ I.feasible (I.stC c I.n) = true := by
  simp [Solution, Allowed, feasible, stC, weight, profit, pre]

private theorem supportedN_iff (j k : ℕ) : I.SupportedN j k ↔ j < I.n ∧ I.SupN j k := by
  simp only [SupportedN, SupN, I.solution_iff]
  exact and_congr_right fun _ => exists_congr fun _ => by tauto

private theorem supportedS_iff (s : Bool) (k : ℕ) :
    I.SupportedS s k ↔ k ∈ livePos (I.sDom s) ∧ I.SupS s k := by
  have hco : ∀ c, sCoord s (I.stC c I.n) = if s then I.profit c else I.weight c := fun _ => by
    cases s <;> rfl
  simp only [SupportedS, SupS, sDom, I.solution_iff, hco]
  exact and_congr_right fun _ => exists_congr fun _ => by grind

private theorem asg_false_of_rem {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db)
    {m v : ℕ} (hl : lookup db m = some (clause (I.negD ++ [(v, false)])).normalize)
    (hv : v < I.M) {c : ℕ → ℕ} (hc : I.Allowed c 0 I.n) {kw kp : ℕ}
    (hkw : kw ∈ livePos I.wDom) (hkp : kp ∈ livePos I.pDom)
    (hw : dval I.wDom kw = pre I.cw c I.n) (hp : dval I.pDom kp = pre I.cp c I.n) :
    I.asg c kw kp v = false :=
  holds_clause_negD_false (I.consistent_asg hc hkw hkp) <| I.holds_of_run h hl
    (fun _ hx => vars_clause_append (fun _ => I.vars_antecedent) (by simp [hv])
      (mem_vars_of_mem_vars_normalize hx))
    (I.holds_formula_asg (fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).1)
      (mem_livePos.1 hkw).1 (mem_livePos.1 hkp).1 hw hp)

private theorem mem_removed_iff' {j k : ℕ} :
    (j, k) ∈ I.propagate.removed ↔ j < I.n ∧ k ∈ livePos (I.dom j) ∧ ¬ I.SupN j k := by
  obtain ⟨db, h, hys, hcov, -, -⟩ := I.emit_spec
  constructor
  · intro hm
    obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hm
    obtain ⟨hb, hj, hl⟩ := hys y hy
    rw [hyk] at hb hj hl
    refine ⟨hj, hb, fun ⟨c, hc, hcj, hfin⟩ => ?_⟩
    obtain ⟨⟨kw, hkw, hw⟩, ⟨kp, hkp, hp⟩⟩ := I.exists_of_feasible hfin
    have hfalse := I.asg_false_of_rem h (I.remClause_eq_clause j k ▸ hl)
      (lt_of_lt_of_le (I.var_lt (i := I.n) hj (mem_livePos.1 hb).1) I.wBase_le_M)
      hc hkw hkp hw hp
    have hc' : ∀ j < I.n, c j < I.len j := fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).1
    simp [I.asg_var hc' _ _ hj (mem_livePos.1 hb).1, hcj] at hfalse
  · rintro ⟨hj, hk, hns⟩
    obtain ⟨m, hm⟩ := hcov j hj k hk ((I.forall_not_alive_iff hj hk).2 hns)
    exact List.mem_map.2 ⟨_, hm, rfl⟩

private theorem mem_removedS_iff' (s : Bool) {k : ℕ} :
    k ∈ (if s then I.propagate.removedP else I.propagate.removedW) ↔
      k ∈ livePos (I.sDom s) ∧ ¬ I.SupS s k := by
  obtain ⟨db, h, -, -, hys, hcov⟩ := I.emit_spec
  have hrem : (if s then I.propagate.removedP else I.propagate.removedW) =
      (if s then I.emit.ps else I.emit.ws).map (·.1) := by cases s <;> rfl
  rw [hrem]
  constructor
  · intro hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hb, hl⟩ := hys s y hy
    refine ⟨hb, fun ⟨c, hc, hfin, he⟩ => ?_⟩
    obtain ⟨⟨kw, hkw, hw⟩, ⟨kp, hkp, hp⟩⟩ := I.exists_of_feasible hfin
    obtain ⟨kw', kp', hkw', hkp', hw', hp', hsk⟩ : ∃ kw' kp', kw' ∈ livePos I.wDom ∧
        kp' ∈ livePos I.pDom ∧ dval I.wDom kw' = pre I.cw c I.n ∧
        dval I.pDom kp' = pre I.cp c I.n ∧ I.asg c kw' kp' (I.sBase s + y.1) = true := by
      cases s
      · exact ⟨y.1, kp, hb, hkp, by simpa [sCoord, stC, sDom] using he.symm, hp,
          by simp [sBase, I.asg_w c _ _ (mem_livePos.1 hb).1]⟩
      · exact ⟨kw, y.1, hkw, hb, hw, by simpa [sCoord, stC, sDom] using he.symm,
          by simp [sBase, I.asg_p]⟩
    have hv : I.sBase s + y.1 < I.M :=
      lt_of_lt_of_le (Nat.add_lt_add_left (mem_livePos.1 hb).1 _) (I.sBase_add_le_M s)
    have hfalse := I.asg_false_of_rem h (I.remSClause_eq_clause s y.1 ▸ hl) hv hc hkw' hkp' hw' hp'
    simp [hsk] at hfalse
  · rintro ⟨hk, hns⟩
    obtain ⟨m, hm⟩ := hcov s k hk ((I.forall_not_final_iff s k).2 hns)
    exact List.mem_map.2 ⟨_, hm, rfl⟩

/-- **The removed values of the items are exactly the unsupported values of their current
domains.** The direction "removed ⇒ unsupported" holds because the checker accepts the proof,
which derives `D ⇒ [xⱼ ≠ v]`; the converse is the exactness of the dynamic program. -/
public theorem mem_removed_iff {j k : ℕ} :
    (j, k) ∈ I.propagate.removed ↔ j < I.n ∧ k ∈ livePos (I.dom j) ∧ ¬ I.SupportedN j k := by
  rw [I.mem_removed_iff', I.supportedN_iff]
  tauto

private theorem mem_removedS_iff (s : Bool) {k : ℕ} :
    k ∈ (if s then I.propagate.removedP else I.propagate.removedW) ↔
      k ∈ livePos (I.sDom s) ∧ ¬ I.SupportedS s k := by
  rw [I.mem_removedS_iff', I.supportedS_iff]
  tauto

/-- **The removed values of the weight are exactly the unsupported values of its current
domain**: the remaining ones are the weights of the feasible states of the last layer. -/
public theorem mem_removedW_iff {k : ℕ} :
    k ∈ I.propagate.removedW ↔ k ∈ livePos I.wDom ∧ ¬ I.SupportedS false k :=
  I.mem_removedS_iff false

/-- **The removed values of the profit are exactly the unsupported values of its current
domain.** -/
public theorem mem_removedP_iff {k : ℕ} :
    k ∈ I.propagate.removedP ↔ k ∈ livePos I.pDom ∧ ¬ I.SupportedS true k :=
  I.mem_removedS_iff true

end Inst

end Cslib.Logic.PL.VeriPB.Knapsack.Trick
