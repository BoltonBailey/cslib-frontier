/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick
import CslibFrontier.Foundations.Data.List.LookupBEq

/-!
# Two-equality knapsack propagator: encoding semantics and proof-run invariants

Position-sum lemmas, item-variable and sum-domain semantics (`rowPart`, `rowTot`, `Picks`,
`sPart`, `PicksD`, `holds_alo`, `eq_false_of_amo`, `holds_amo_of`, `holds_cS`), and the proof-run
invariant (`Inst.Run`) shared by the forward-pass proof
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick.Forward`) and the end-to-end
acceptance and exactness proof
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrickProof`).
-/

public section

namespace Cslib.Logic.PL.VeriPB.Knapsack.Trick

open PBConstr
open Knapsack.Inst (part part_succ part_add_part lhs_sumTerms vars_sumTerms nodup_sumTerms
  holds_dimC bit Sub Sub.refl Sub.trans RunBase)

/-! ### Sums over lists of positions -/

private theorem sum_range_single {m k : ℕ} (f : ℕ → ℕ) (hk : k < m)
    (h0 : ∀ j < m, j ≠ k → f j = 0) : ((List.range m).map f).sum = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    by_cases hkm : k = m
    · subst hkm
      rw [List.sum_eq_zero fun _ hx => (List.mem_map.1 hx).elim fun _ ⟨hj, h⟩ => h ▸ by grind,
        Nat.zero_add]
    · rw [ih (by omega) (by grind), h0 m (by omega) (Ne.symm hkm), Nat.add_zero]

private theorem sum_range_add (m : ℕ) (f g : ℕ → ℕ) :
    ((List.range m).map fun j => f j + g j).sum =
      ((List.range m).map f).sum + ((List.range m).map g).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]
    omega

/-! ### The variables of the items -/

namespace Inst

variable (I : Inst)

private theorem off_succ (j : ℕ) : I.off (j + 1) = I.off j + I.len j := by
  simp [off, List.range_succ]

theorem off_mono {i j : ℕ} (h : i ≤ j) : I.off i ≤ I.off j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => grind [off_succ]

/-- The variables of the items `j < i` are below `off i`. -/
theorem var_lt {i j k : ℕ} (hj : j < i) (hk : k < I.len j) : I.var j k < I.off i := by
  have := I.off_mono (Nat.succ_le_of_lt hj)
  grind [off_succ, var]

theorem var_inj {j k j' k' : ℕ} (hk : k < I.len j) (hk' : k' < I.len j')
    (h : I.var j k = I.var j' k') : j = j' ∧ k = k' := by
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exact absurd (I.var_lt hlt hk) (by grind [var])
  · grind [var]
  · exact absurd (I.var_lt hlt hk') (by grind [var])

/-- The terms of the items are the Boolean emitter's terms over their coefficients. -/
theorem terms_eq (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    I.terms a pol i = Knapsack.Inst.sumTerms (I.flat a) pol (I.off i) := rfl

/-- The totals of the items are the Boolean emitter's totals over their coefficients. -/
theorem tot_eq (a : ℕ → ℕ → ℕ) (i : ℕ) : I.tot a i = Knapsack.Inst.tot (I.flat a) (I.off i) := rfl

/-- The coefficients of the items `j < i`. -/
private def coefsN (a : ℕ → ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range i).flatMap fun j => (List.range (I.len j)).map (a j)

private theorem length_coefsN (a : ℕ → ℕ → ℕ) (i : ℕ) : (I.coefsN a i).length = I.off i := by
  simp [coefsN, off, List.length_flatMap]

private theorem getD_coefsN (a : ℕ → ℕ → ℕ) {i j k : ℕ} (hj : j < i) (hk : k < I.len j) :
    (I.coefsN a i).getD (I.var j k) 0 = a j k := by
  induction i with
  | zero => omega
  | succ i ih =>
    have e : I.coefsN a (i + 1) = I.coefsN a i ++ (List.range (I.len i)).map (a i) := by
      simp [coefsN, List.range_succ]
    rw [e, List.getD_eq_getElem?_getD]
    by_cases hji : j < i
    · rw [List.getElem?_append_left (I.length_coefsN a i ▸ I.var_lt hji hk),
        ← List.getD_eq_getElem?_getD, ih hji]
    · obtain rfl : j = i := by omega
      rw [List.getElem?_append_right (by simp [length_coefsN, var])]
      simp [length_coefsN, var, hk]

private theorem flat_var (a : ℕ → ℕ → ℕ) {j k : ℕ} (hj : j < I.n) (hk : k < I.len j) :
    I.flat a (I.var j k) = a j k :=
  I.getD_coefsN a hj hk

theorem off_le_wBase {i : ℕ} (hi : i ≤ I.n) : I.off i ≤ I.wBase := I.off_mono hi

theorem wBase_le_M : I.wBase ≤ I.M := by grind [M, pBase]

/-- The sum over the positions of item `i`. -/
def rowPart (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) : ℕ :=
  ((List.range (I.len i)).map fun k => bit (σ (I.var i k)) pol (a i k)).sum

theorem rowPart_def (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    I.rowPart σ a pol i =
      ((List.range (I.len i)).map fun k => bit (σ (I.var i k)) pol (a i k)).sum := by
  rfl

/-- The total over the positions of item `i`. -/
def rowTot (a : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := ((List.range (I.len i)).map (a i)).sum

theorem rowTot_def (a : ℕ → ℕ → ℕ) (i : ℕ) :
    I.rowTot a i = ((List.range (I.len i)).map (a i)).sum := by rfl

theorem part_off_succ (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) {i : ℕ} (hi : i < I.n) :
    part σ (I.flat a) pol (I.off (i + 1)) =
      part σ (I.flat a) pol (I.off i) + I.rowPart σ a pol i := by
  simp only [off_succ, Knapsack.Inst.part_def, List.range_add, List.map_append, List.sum_append,
    List.map_map, rowPart]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [Function.comp_apply, show I.off i + t = I.var i t from rfl,
    I.flat_var a hi (List.mem_range.1 ht)]

theorem tot_succ (a : ℕ → ℕ → ℕ) {i : ℕ} (hi : i < I.n) :
    I.tot a (i + 1) = I.tot a i + I.rowTot a i := by
  simp only [tot, off_succ, List.range_add, List.map_append, List.sum_append, List.map_map, rowTot]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [Function.comp_apply, show I.off i + t = I.var i t from rfl,
    I.flat_var a hi (List.mem_range.1 ht)]

private theorem rowPart_add (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    I.rowPart σ a pol i + I.rowPart σ a (!pol) i = I.rowTot a i := by
  rw [rowPart, rowPart, ← sum_range_add, rowTot]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  cases σ (I.var i k) <;> cases pol <;> simp [bit]

/-- **The assignment picks the position `k` of item `i`**: its direct literal is true and the
others of the item false. -/
def Picks (σ : ℕ → Bool) (i k : ℕ) : Prop :=
  k < I.len i ∧ σ (I.var i k) = true ∧ ∀ k' < I.len i, k' ≠ k → σ (I.var i k') = false

theorem picks_iff {σ : ℕ → Bool} {i k : ℕ} :
    I.Picks σ i k ↔
      k < I.len i ∧ σ (I.var i k) = true ∧ ∀ k' < I.len i, k' ≠ k → σ (I.var i k') = false := by
  rfl

theorem rowPart_true {σ : ℕ → Bool} {i k : ℕ} (h : I.Picks σ i k) (a : ℕ → ℕ → ℕ) :
    I.rowPart σ a true i = a i k := by
  rw [rowPart, sum_range_single _ h.1 fun j hj hne => by simp [bit, h.2.2 j hj hne]]
  simp [bit, h.2.1]

theorem rowPart_false {σ : ℕ → Bool} {i k : ℕ} (h : I.Picks σ i k) (a : ℕ → ℕ → ℕ) :
    I.rowPart σ a false i + a i k = I.rowTot a i := by
  simpa [I.rowPart_true h] using I.rowPart_add σ a false i

theorem lhs_terms (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    lhs σ (I.terms a pol i) = part σ (I.flat a) pol (I.off i) := lhs_sumTerms σ _ pol _

theorem vars_terms {a : ℕ → ℕ → ℕ} {pol : Bool} {i x : ℕ}
    (h : x ∈ (I.terms a pol i).map termVar) : x < I.off i := vars_sumTerms h

theorem nodup_terms (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    ((I.terms a pol i).map termVar).Nodup := nodup_sumTerms _ pol _

theorem holds_dimC' (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i d : ℕ) :
    (I.dimC a pol i d).Holds σ ↔ d ≤ part σ (I.flat a) pol (I.off i) := holds_dimC σ _ pol _ d

theorem vars_dimC {a : ℕ → ℕ → ℕ} {pol : Bool} {i d x : ℕ} (h : x ∈ (I.dimC a pol i d).vars) :
    x < I.off i := vars_sumTerms h

/-! ### The domains of the sums -/

theorem lhs_sTerms (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    lhs σ (sTerms D base pol) =
      ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum := by
  unfold sTerms
  generalize List.range D.length = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · simp [bit, h, ih]
    · cases hσ : σ (base + k) <;> cases pol <;> simp [lhs_cons, termVal, bit, hσ, ih]

theorem vars_sTerms {D : Dom} {base : ℕ} {pol : Bool} {x : ℕ}
    (h : x ∈ (sTerms D base pol).map termVar) : base ≤ x ∧ x < base + D.length := by
  simp only [sTerms, List.mem_map, List.mem_filterMap, List.mem_range] at h
  obtain ⟨_, ⟨k, hk, ht⟩, rfl⟩ := h
  split_ifs at ht
  grind [termVar]

theorem nodup_sTerms (D : Dom) (base : ℕ) (pol : Bool) :
    ((sTerms D base pol).map termVar).Nodup := by
  rw [sTerms, List.map_filterMap, List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  refine List.nodup_range.imp_of_mem fun _ _ hne _ hx _ hy => ?_
  split_ifs at hx hy <;> grind [termVar]

/-- The sum of a domain at an assignment of its direct literals. -/
def sPart (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) : ℕ :=
  ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum

theorem sPart_def (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    sPart σ D base pol =
      ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum := by rfl

theorem sPart_add (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    sPart σ D base pol + sPart σ D base (!pol) = sTot D := by
  rw [sPart, sPart, ← sum_range_add, sTot]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  cases σ (base + k) <;> cases pol <;> simp [bit]

/-- The assignment picks the position `k` of a domain. -/
def PicksD (σ : ℕ → Bool) (D : Dom) (base k : ℕ) : Prop :=
  k < D.length ∧ σ (base + k) = true ∧ ∀ k' < D.length, k' ≠ k → σ (base + k') = false

theorem picksD_iff {σ : ℕ → Bool} {D : Dom} {base k : ℕ} :
    PicksD σ D base k ↔
      k < D.length ∧ σ (base + k) = true ∧ ∀ k' < D.length, k' ≠ k → σ (base + k') = false := by
  rfl

theorem sPart_true {σ : ℕ → Bool} {D : Dom} {base k : ℕ} (h : PicksD σ D base k) :
    sPart σ D base true = dval D k := by
  rw [sPart, sum_range_single _ h.1 fun j hj hne => by simp [bit, h.2.2 j hj hne]]
  simp [bit, h.2.1]

theorem holds_alo (σ : ℕ → Bool) (base m : ℕ) :
    (alo base m).Holds σ ↔ ∃ k < m, σ (base + k) = true := by
  have h : alo base m = clause ((List.range m).map fun k => (base + k, true)) := by
    simp [alo, clause]
  simp [h, Knapsack.Inst.holds_clause]

private theorem holds_amo_iff {σ : ℕ → Bool} {base m : ℕ} :
    (amo base m).Holds σ ↔
      ∀ a < m, σ (base + a) = true → ∀ b < m, σ (base + b) = true → a = b := by
  have h (l : List ℕ) : (l.map fun k => termVal σ (1, (base + k, false))).sum +
      (l.filter fun k => σ (base + k)).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      rw [show termVal σ (1, (base + a, false)) = (!σ (base + a)).toNat by simp [termVal]]
      cases σ (base + a) <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true,
        Bool.toNat_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have hlen {l : List ℕ} (hnd : l.Nodup) : l.length ≤ 1 ↔ ∀ a ∈ l, ∀ b ∈ l, a = b := by
    match l with
    | [] | [_] => simp
    | a :: b :: _ =>
      simp only [List.length_cons, Nat.reduceLeDiff, false_iff, not_forall]
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self, by grind⟩
  have hm := h (List.range m)
  simp only [amo, Holds, lhs, List.map_map, Function.comp_def, List.length_range] at hm ⊢
  rw [show m - 1 ≤ ((List.range m).map fun k => termVal σ (1, (base + k, false))).sum ↔
      ((List.range m).filter fun k => σ (base + k)).length ≤ 1 by omega,
    hlen (List.nodup_range.filter _)]
  simp only [List.mem_filter, List.mem_range]
  grind

theorem eq_false_of_amo {σ : ℕ → Bool} {base m k : ℕ} (h : (amo base m).Holds σ) (hk : k < m)
    (hσ : σ (base + k) = true) {k' : ℕ} (hk' : k' < m) (hne : k' ≠ k) :
    σ (base + k') = false := by
  by_contra hc
  exact hne (holds_amo_iff.1 h k' hk' (by simpa using hc) k hk hσ)

theorem holds_amo_of {σ : ℕ → Bool} {base m k : ℕ}
    (h : ∀ k' < m, k' ≠ k → σ (base + k') = false) : (amo base m).Holds σ :=
  holds_amo_iff.2 fun a ha hσa b hb hσb => by grind

theorem holds_cS (σ : ℕ → Bool) (v : ℕ) :
    (cS v).Holds σ ↔ σ v = true ∧ σ (v + 1) = true ∧ σ (v + 2) = true ∧ σ (v + 3) = true := by
  simp only [cS, Holds, lhs, List.range_succ, List.range_zero, List.nil_append,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    termVal, Literal.eval_mk, Nat.add_zero]
  cases σ v <;> cases σ (v + 1) <;> cases σ (v + 2) <;> cases σ (v + 3) <;> decide

/-! ### Running the proof -/

/-- The checker state with the database `db` and the next number `m`, all else as at the start. -/
def state (db : List (ℕ × PBConstr)) (m : ℕ) : State :=
  { State.init I.formula none (some I.pres) with db := db, next := m }

theorem state_def (db : List (ℕ × PBConstr)) (m : ℕ) :
    I.state db m = { State.init I.formula none (some I.pres) with db := db, next := m } := by rfl

theorem picks_iff_picksD {σ : ℕ → Bool} {i k : ℕ} :
    I.Picks σ i k ↔ PicksD σ (I.dom i) (I.off i) k := by rfl

/-- **The proof so far runs** from the formula to the database `db`: the numbers of `db` are
below the next one, its variables below the next free one, which is not a direct literal, and
`db` keeps the formula. -/
def Run (e : ProofLog) (db : List (ℕ × PBConstr)) : Prop :=
  RunBase I.formula none (State.init I.formula none (some I.pres)) I.M e db ∧
    Sub (initDb I.formula) db

theorem run_iff {e : ProofLog} {db : List (ℕ × PBConstr)} :
    I.Run e db ↔
      RunBase I.formula none (State.init I.formula none (some I.pres)) I.M e db ∧
        Sub (initDb I.formula) db :=
  Iff.rfl

theorem Run.base {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) :
    RunBase I.formula none (State.init I.formula none (some I.pres)) I.M e db := h.1

theorem Run.sub {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) :
    Sub (initDb I.formula) db := h.2

/-- **A `pol` step runs.** -/
theorem Run.pol {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {ops : List PolOp}
    {c : PBConstr} (hp : polEval db ops [] = some [c]) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step (.pol ops)] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db) := by
  obtain ⟨h', hs⟩ := h.1.pol hp hv
  exact ⟨⟨h', h.2.trans hs⟩, hs⟩

/-- **A `rup` step runs** when the checker accepts it. -/
theorem Run.rup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    {hs : List Hint} (hr : rup db c hs = true) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step (.rup c hs)] 1 0) ((e.next, c.normalize) :: db) ∧
      Sub db ((e.next, c.normalize) :: db) := by
  obtain ⟨h', hs'⟩ := h.1.rup hr hv
  exact ⟨⟨h', h.2.trans hs'⟩, hs'⟩

/-- The variables of the formula are direct literals. -/
private theorem vars_formula : ∀ c ∈ I.formula, ∀ v ∈ c.vars, v < I.M := by
  intro c hc v hv
  have hWM : I.wBase + I.wDom.length ≤ I.M := by grind [M, pBase]
  have hPM : I.pBase + I.pDom.length ≤ I.M := by grind [M]
  have hlink {a pol pol' D b d} (hb : b + D.length ≤ I.M)
      (hv : v ∈ (PBConstr.mk (I.terms a pol I.n ++ sTerms D b pol') d).vars) : v < I.M := by
    simp only [PBConstr.vars, List.map_append, List.mem_append] at hv
    rcases hv with hv | hv
    · exact lt_of_lt_of_le (I.vars_terms hv) I.wBase_le_M
    · have := vars_sTerms hv
      omega
  simp only [formula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩
  any_goals exact hlink hWM hv
  any_goals exact hlink hPM hv
  all_goals
    simp only [alo, amo, PBConstr.vars, List.map_map, List.mem_map, List.mem_range,
      Function.comp_apply, termVar_mk] at hv
    obtain ⟨k, hk, rfl⟩ := hv
  any_goals omega
  all_goals exact lt_of_lt_of_le (I.var_lt hj hk) I.wBase_le_M

private theorem vars_initDb : ∀ x ∈ initDb I.formula, ∀ v ∈ x.2.vars, v < I.M := by
  intro x hx v hv
  obtain ⟨⟨c, _⟩, hci, rfl⟩ := List.mem_map.1 hx
  exact I.vars_formula c (List.fst_mem_of_mem_zipIdx hci) v (mem_vars_of_mem_vars_normalize hv)

private theorem length_formula : I.formula.length = 8 + 2 * I.n := by
  simp only [formula, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

/-- The proof starts at the formula. -/
theorem run_init : I.Run ⟨[], I.start, I.M⟩ (initDb I.formula) := by
  refine ⟨⟨?_, fun x hx => ?_, I.vars_initDb, le_rfl⟩, Sub.refl _⟩
  · simp only [List.reverse_nil, runTop_nil, State.init, start, length_formula]
    congr 2
    omega
  · have := (idOk_initDb I.formula).lt x hx
    grind [length_formula, start]

theorem vars_of_lookup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {k : ℕ}
    {c : PBConstr} (hk : lookup db k = some c) : ∀ v ∈ c.vars, v < e.var :=
  h.1.vars_of_lookup hk

/-- A `pol` step adding two constraints of the database runs. -/
theorem Run.add {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {a b : ℕ}
    {c d : PBConstr} (ha : lookup db a = some c) (hb : lookup db b = some d) :
    I.Run (e.push [.step (.pol [.id a, .id b, .add])] 1 0) ((e.next, c.add d) :: db) ∧
      Sub db ((e.next, c.add d) :: db) := by
  obtain ⟨h', hs⟩ := h.1.add ha hb
  exact ⟨⟨h', h.2.trans hs⟩, hs⟩

/-- The formula's constraint number `m + 1` is in the database. -/
private theorem lookup_formula {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {m : ℕ}
    {c : PBConstr} (hm : I.formula[m]? = some c) : lookup db (m + 1) = some c.normalize := by
  have hmem : (m + 1, c.normalize) ∈ initDb I.formula :=
    List.mem_map.2 ⟨(c, m), List.mem_zipIdx_iff_getElem?.2 hm, rfl⟩
  have hf := List.find?_eq_some_of_nodup_map (idOk_initDb I.formula).nodup hmem
  exact h.2.apply (by simpa [lookup, BEq.beq] using congrArg (Option.map Prod.snd) hf)

private theorem getElem?_flatMap_pair (a b : ℕ → PBConstr) : ∀ {n i : ℕ}, i < n →
    ((List.range n).flatMap fun j => [a j, b j])[2 * i]? = some (a i) ∧
      ((List.range n).flatMap fun j => [a j, b j])[2 * i + 1]? = some (b i)
  | 0, _, h => by omega
  | n + 1, i, h => by
    have hlen : ((List.range n).flatMap fun j => [a j, b j]).length = 2 * n := by
      simp only [List.length_flatMap, List.map_const', List.length_cons, List.length_nil,
        List.length_range, List.sum_replicate, smul_eq_mul]
      omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hi : i < n
    · obtain ⟨h1, h2⟩ := getElem?_flatMap_pair a b hi
      grind [List.getElem?_append_left]
    · obtain rfl : i = n := by omega
      simp [hlen]

theorem lookup_item {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {i : ℕ}
    (hi : i < I.n) :
    lookup db (aloId i) = some (alo (I.off i) (I.len i)).normalize ∧
      lookup db (amoId i) = some (amo (I.off i) (I.len i)).normalize := by
  obtain ⟨h1, h2⟩ := getElem?_flatMap_pair (fun j => alo (I.off j) (I.len j))
    (fun j => amo (I.off j) (I.len j)) hi
  rw [show aloId i = 8 + 2 * i + 1 by grind [aloId], show amoId i = 9 + 2 * i + 1 by grind [amoId]]
  refine ⟨I.lookup_formula h (m := 8 + 2 * i) ?_, I.lookup_formula h (m := 9 + 2 * i) ?_⟩
  · rw [formula, List.getElem?_append_right (by simp)]
    simpa using h1
  · rw [formula, List.getElem?_append_right (by simp [show 8 ≤ 9 + 2 * i by omega])]
    simpa [show 9 + 2 * i - 8 = 2 * i + 1 by omega] using h2

theorem lookup_fixed {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) :
    lookup db 1 = some I.linkW₁.normalize ∧ lookup db 2 = some I.linkW₂.normalize ∧
      lookup db 3 = some I.linkP₁.normalize ∧ lookup db 4 = some I.linkP₂.normalize ∧
      lookup db 5 = some (alo I.wBase I.wDom.length).normalize ∧
      lookup db 6 = some (amo I.wBase I.wDom.length).normalize ∧
      lookup db 7 = some (alo I.pBase I.pDom.length).normalize ∧
      lookup db 8 = some (amo I.pBase I.pDom.length).normalize :=
  ⟨I.lookup_formula h (m := 0) rfl, I.lookup_formula h (m := 1) rfl,
    I.lookup_formula h (m := 2) rfl, I.lookup_formula h (m := 3) rfl,
    I.lookup_formula h (m := 4) rfl, I.lookup_formula h (m := 5) rfl,
    I.lookup_formula h (m := 6) rfl, I.lookup_formula h (m := 7) rfl⟩

/-- A reification by the next free variable runs, with the numbers of its halves. -/
theorem Run.reify' {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    ∃ db', I.Run (e.push (VeriPB.reify e.var c) 4 1) db' ∧ Sub db db' ∧
      lookup db' (e.next + 1) = some (impl [(e.var, true)] c).normalize ∧
      lookup db' (e.next + 3) = some (impl [(e.var, false)] c.negate).normalize := by
  obtain ⟨h', s'⟩ := h.1.reify rfl I.vars_initDb (fun v hv' => by
    simp [State.avoidsVar, State.init, pres, Nat.not_lt.2 hv']) hv hsat
  exact ⟨_, ⟨h', h.2.trans s'⟩, s',
    by simp (disch := omega) only [lookup_cons, ite_eq_right, ↓reduceIte], lookup_cons_self⟩

/-- A constraint of the database over the direct literals holds at every solution of the formula,
by `holds_of_runTop`. -/
theorem holds_of_run {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {k : ℕ}
    {c : PBConstr} (hk : lookup db k = some c) (hv : ∀ x ∈ c.vars, x < I.M) {σ : ℕ → Bool}
    (hσ : ∀ c ∈ I.formula, c.Holds σ) : c.Holds σ :=
  Knapsack.Inst.holds_of_runTop (s := I.state db e.next) h.1.run rfl rfl rfl hk
    (fun x hx => by simpa [pres] using hv x hx) hσ

end Inst

end Cslib.Logic.PL.VeriPB.Knapsack.Trick
