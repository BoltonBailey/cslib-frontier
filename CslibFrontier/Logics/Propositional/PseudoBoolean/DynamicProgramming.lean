/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Chosen
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Reification
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Certified dynamic programs: encodings, certificates and the proof log

[Demirović, McCreesh, McIlree, Nordström, Oertel and
Sidorov][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024] certify a dynamic program for a
maximization problem by a VeriPB proof, written as the program runs, about its states and
transitions. Only the encoding of the *problem* as a pseudo-Boolean formula with an objective needs
a correctness theorem; the program and its proof are checked by
`Cslib.Logic.PL.VeriPB.checkRed` on each run. This file holds what the certified dynamic programs
of the library share.

* **Encodings.** `Cslib.Logic.PL.VeriPB.Encodes F f feas val` says that the formula `F` and the
  objective `f`, to be minimized, encode the maximization of `val` over `feas`: every feasible
  point is a solution of `F` of objective `-val`, and every solution of `F` is a feasible point of
  value `-f`. Then a proof that the checker accepts with the conclusion `BOUNDS lb : q ub` puts
  the optimum in `[-ub, -lb]` (`Cslib.Logic.PL.VeriPB.Encodes.bounds_of_checkRed`), equal to
  `-lb` when `lb = ub` (`Cslib.Logic.PL.VeriPB.Encodes.isGreatest_of_checkRed`), and one with the
  conclusion `BOUNDS INF : q ub` shows that nothing is feasible
  (`Cslib.Logic.PL.VeriPB.Encodes.eq_empty_of_checkRed`). These statements hold for every proof,
  whoever wrote it.
* **Selections.** For a problem that selects elements of `Fin n`, element `i` is the variable `i`
  (`Cslib.Logic.PL.VeriPB.chosen`), and the profit `∑ i ∈ S, p i` is the objective
  `∑ -pᵢ xᵢ` (`Cslib.Logic.PL.VeriPB.negProfit`). A formula whose solutions choose exactly the
  feasible sets then encodes the problem (`Cslib.Logic.PL.VeriPB.encodes_negProfit`).
* **Backward filtering.** `DynamicProgramming.liveStates` retains the states of a layer from
  which some sequence of allowed choices reaches an accepting state. Both the Boolean and
  two-equality knapsack propagators use this pass.
* **Certificates.** `Cslib.Logic.PL.VeriPB.Certificate` is the plain record of a claimed optimum
  and a candidate proof that a certified dynamic program returns. Its type relates neither.
* **The proof log.** `Cslib.Logic.PL.VeriPB.ProofLog` is a kernel proof being written, with the
  steps that the dynamic programs emit: the reification `z ⇔ C` of a constraint by a fresh
  variable (`Cslib.Logic.PL.VeriPB.reify`), cutting-planes `pol` steps, hinted `rup` steps and
  deletions. It numbers the constraints and the fresh variables as the checker does.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Encodes`: a formula and objective encode a maximization problem.
* `Cslib.Logic.PL.VeriPB.negProfit`: the objective `∑ -pᵢ xᵢ`.
* `Cslib.Logic.PL.VeriPB.Certificate`: a claimed optimum with a candidate proof.
* `Cslib.Logic.PL.VeriPB.ProofLog`: a kernel proof being written.

## Main results

* `Cslib.Logic.PL.VeriPB.Encodes.bounds_of_checkRed`,
  `Cslib.Logic.PL.VeriPB.Encodes.isGreatest_of_checkRed`,
  `Cslib.Logic.PL.VeriPB.Encodes.eq_empty_of_checkRed`: an accepted proof bounds the optimum, or
  shows infeasibility.
* `Cslib.Logic.PL.VeriPB.encodes_negProfit`: the encoding of a selection problem.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
-/

public section

namespace Cslib.Logic.PL.VeriPB

open Std.Sat (Literal)
open PBConstr

/-! ### Encodings of maximization problems -/

/-- **The formula `F` and the objective `f`, to be minimized, encode the maximization of `val`
over `feas`**: every feasible point is a solution of `F` with objective `-val`, and every solution
of `F` is a feasible point of value `-f`. -/
structure Encodes {α : Type*} (F : List PBConstr) (f : Objective) (feas : Set α) (val : α → ℤ) :
    Prop where
  /-- Every feasible point is a solution of objective `-val`. -/
  exists_eval : ∀ a ∈ feas, ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ f.eval σ = -val a
  /-- Every solution is a feasible point of value `-f`. -/
  exists_val : ∀ σ, (∀ c ∈ F, c.Holds σ) → ∃ a ∈ feas, val a = -f.eval σ

namespace Encodes

variable {α : Type*} {F : List PBConstr} {f : Objective} {feas : Set α} {val : α → ℤ}
  {P : RedProof} {q : ℕ} {asg : Option (List (Literal ℕ))} {pres : Option (List ℕ)}

/-- **An accepted proof bounds the optimum**: if the checker accepts a proof with the conclusion
`BOUNDS lb : q ub` for an encoding of a maximization problem, then every feasible point has value
at most `-lb`, and some feasible point has value at least `-ub`. -/
theorem bounds_of_checkRed (hE : Encodes F f feas val) {lb ub : ℤ}
    (h : checkRed F (some f) P pres = true)
    (hc : P.conclusion = .bounds (some lb) q (some ub) asg) :
    (∀ a ∈ feas, val a ≤ -lb) ∧ ∃ a ∈ feas, -ub ≤ val a := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨σ, hσ, he⟩ := hE.exists_eval a ha
    have := le_eval_of_checkRed h hc σ hσ
    omega
  · obtain ⟨σ, hσ, hle⟩ := exists_eval_le_of_checkRed h hc
    obtain ⟨a, ha, hv⟩ := hE.exists_val σ hσ
    exact ⟨a, ha, by omega⟩

/-- **An accepted proof of `BOUNDS lb : q lb` certifies the optimum `-lb`** of an encoded
maximization problem. -/
theorem isGreatest_of_checkRed (hE : Encodes F f feas val) {lb : ℤ}
    (h : checkRed F (some f) P pres = true)
    (hc : P.conclusion = .bounds (some lb) q (some lb) asg) :
    IsGreatest (val '' feas) (-lb) := by
  obtain ⟨hle, a, ha, hge⟩ := hE.bounds_of_checkRed h hc
  exact ⟨⟨a, ha, le_antisymm (hle a ha) hge⟩, fun _ ⟨b, hb, h⟩ => h ▸ hle b hb⟩

/-- **An accepted proof of `BOUNDS -k : q -k` certifies the natural optimum `k`** of an encoded
maximization problem with natural values. -/
theorem isGreatest_natCast_of_checkRed (hE : Encodes F f feas val) {g : α → ℕ}
    (hg : ∀ a, val a = g a) {k : ℕ} (h : checkRed F (some f) P pres = true)
    (hc : P.conclusion = .bounds (some (-k)) q (some (-k)) asg) :
    IsGreatest (g '' feas) k := by
  obtain ⟨⟨a, ha, hv⟩, hub⟩ := hE.isGreatest_of_checkRed h hc
  refine ⟨⟨a, ha, by
    rw [hg] at hv
    simpa using hv⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have := hub ⟨b, hb, rfl⟩
  rw [hg, neg_neg] at this
  exact_mod_cast this

/-- **An accepted proof of `BOUNDS INF : q ub` shows that nothing is feasible.** -/
theorem eq_empty_of_checkRed (hE : Encodes F f feas val) {ub : Option ℤ}
    (h : checkRed F (some f) P pres = true) (hc : P.conclusion = .bounds none q ub asg) :
    feas = ∅ :=
  Set.eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨σ, hσ, -⟩ := hE.exists_eval a ha
    exact not_satisfiable_of_checkRed_bounds h hc σ hσ

end Encodes

/-! ### Selection problems -/

variable {n : ℕ}

/-- **The negated profit** `∑ -pᵢ xᵢ` of the elements chosen, an objective to be minimized. -/
@[expose]
def negProfit (p : Fin n → ℕ) : Objective :=
  ⟨(List.finRange n).map fun i => (i.val, -(p i : ℤ)), 0⟩

/-- **The objective value is the negated profit of the elements chosen.** -/
theorem eval_negProfit (p : Fin n → ℕ) (σ : ℕ → Bool) :
    (negProfit p).eval σ = -∑ i ∈ chosen n σ, (p i : ℤ) := by
  rw [Objective.eval, negProfit, linVal, List.map_map, ← Fin.sum_univ_def, add_zero,
    ← Finset.sum_neg_distrib, chosen, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i.val <;> simp [h]

/-- **The encoding of a selection problem**: a formula whose solutions choose exactly the feasible
sets of elements, with the negated profit as objective, encodes the maximization of the profit
over the feasible sets. -/
theorem encodes_negProfit {F : List PBConstr} {feas : Set (Finset (Fin n))} (p : Fin n → ℕ)
    (hF : ∀ σ, (∀ c ∈ F, c.Holds σ) ↔ chosen n σ ∈ feas) :
    Encodes F (negProfit p) feas fun S => ∑ i ∈ S, (p i : ℤ) where
  exists_eval S hS := by
    obtain ⟨σ, rfl⟩ := exists_chosen_eq S
    exact ⟨σ, (hF σ).2 hS, eval_negProfit p σ⟩
  exists_val σ hσ := ⟨chosen n σ, (hF σ).1 hσ, by rw [eval_negProfit, neg_neg]⟩

/-! ### Certificates -/

/-- **A claimed optimum with a candidate proof**: a plain record. Its type imposes no relation
between them, nor any constraint on the proof's conclusion; only the checker's acceptance makes
the optimum certified. -/
structure Certificate (α : Type) where
  /-- The claimed optimum. -/
  optimum : α
  /-- The candidate proof. -/
  proof : RedProof

/-! ### The proof log -/

/-- **A kernel proof being written**: its steps, latest first, the number of the next constraint
and the next fresh variable. -/
structure ProofLog where
  /-- The steps written, latest first. -/
  steps : List TopStep
  /-- The number of the next constraint. -/
  next : ℕ
  /-- The next fresh variable. -/
  var : ℕ

namespace ProofLog

-- The bodies are exposed, so that the conclusion of a proof written through them unfolds.

/-- Reify the constraint `c` by the next fresh variable `z`, `z ⇔ c`
(`Cslib.Logic.PL.VeriPB.reify`): returns `z` and the numbers of `z ⇒ c` and of `c ⇒ z`. Each
`red` step with its empty subproof takes two numbers. -/
@[expose]
def reify (e : ProofLog) (c : PBConstr) : ProofLog × ℕ × ℕ × ℕ :=
  (⟨reifyBwd e.var c :: reifyFwd e.var c :: e.steps, e.next + 4, e.var + 1⟩,
    e.var, e.next + 1, e.next + 3)

/-- A `pol` step: returns the number of its constraint. -/
@[expose]
def pol (e : ProofLog) (ops : List PolOp) : ProofLog × ℕ :=
  (⟨.step (.pol ops) :: e.steps, e.next + 1, e.var⟩, e.next)

/-- A `rup` step with hints: returns the number of its constraint. -/
@[expose]
def rup (e : ProofLog) (c : PBConstr) (hs : List Hint) : ProofLog × ℕ :=
  (⟨.step (.rup c hs) :: e.steps, e.next + 1, e.var⟩, e.next)

/-- A `deld` step, which takes no number. -/
@[expose]
def deld (e : ProofLog) (ids : List ℕ) : ProofLog :=
  ⟨.deld ids :: e.steps, e.next, e.var⟩

/-- Append the steps `ss`, advancing the next number by `dn` and the next variable by `dv`. -/
@[expose]
def push (e : ProofLog) (ss : List TopStep) (dn dv : ℕ) : ProofLog :=
  ⟨ss.reverse ++ e.steps, e.next + dn, e.var + dv⟩

/-- Advancing a proof log adds `dn` to `next`. -/
@[simp]
theorem push_next (e : ProofLog) (ss : List TopStep) (dn dv : ℕ) :
    (e.push ss dn dv).next = e.next + dn := rfl

/-- Advancing a proof log adds `dv` to `var`. -/
@[simp]
theorem push_var (e : ProofLog) (ss : List TopStep) (dn dv : ℕ) :
    (e.push ss dn dv).var = e.var + dv := rfl

/-- The proof of the steps `pre` followed by the steps written, with the conclusion `c`. -/
@[expose]
def proof (e : ProofLog) (pre : List TopStep) (c : Conclusion) : RedProof :=
  ⟨pre ++ e.steps.reverse, c⟩

end ProofLog

/-! ### Backward filtering of exact layers -/

namespace DynamicProgramming

/-- Retain the states with an accepting continuation of `k` steps from layer `i`. Every state
visited along a continuation must occur in its layer. -/
@[expose] def liveStates {State Choice : Type*} [DecidableEq State] (layer : ℕ → List State)
    (choices : ℕ → List Choice) (step : ℕ → State → Choice → State) (accept : State → Bool) :
    ℕ → ℕ → List State
  | 0, i => (layer i).filter accept
  | k + 1, i =>
    let next := liveStates layer choices step accept k (i + 1)
    (layer i).filter fun state => (choices i).any fun choice => step i state choice ∈ next

/-- On exact layers closed under permitted transitions, backward filtering finds exactly the
states whose allowed choices give an accepting completion. The completion function is determined
by its empty-suffix and first-transition laws. -/
theorem mem_liveStates_iff {State Choice : Type*} [DecidableEq State] [Nonempty Choice]
    {layer : ℕ → List State} {choices : ℕ → List Choice} {step : ℕ → State → Choice → State}
    {accept : State → Bool} {n : ℕ} {finish : (ℕ → Choice) → ℕ → State → State}
    (hstep : ∀ {i state choice}, i < n → state ∈ layer i → choice ∈ choices i →
      step i state choice ∈ layer (i + 1))
    (hfinal : ∀ c state, finish c n state = state)
    (hfirst : ∀ c {i}, i < n → ∀ state, finish c i state =
      finish c (i + 1) (step i state (c i)))
    (k : ℕ) {i : ℕ} (hi : i + k = n) {state : State} :
    state ∈ liveStates layer choices step accept k i ↔
      state ∈ layer i ∧ ∃ c, (∀ j, i ≤ j → j < n → c j ∈ choices j) ∧
        accept (finish c i state) = true := by
  classical
  have hcongr (len : ℕ) {c d : ℕ → Choice} {i : ℕ} (hlen : i + len = n) {state : State}
      (h : ∀ j, i ≤ j → j < n → c j = d j) : finish c i state = finish d i state := by
    induction len generalizing i state with
    | zero =>
      have hin : i = n := by simpa only [Nat.add_zero] using hlen
      rw [hin, hfinal, hfinal]
    | succ len ih =>
      have hil : i < n := by omega
      rw [hfirst c hil, hfirst d hil, h i le_rfl hil]
      exact ih (by omega) fun j hj => h j (by omega)
  induction k generalizing i state with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    simp only [liveStates, List.mem_filter, hfinal]
    exact and_congr_right fun _ => ⟨fun ha =>
      ⟨fun _ => Classical.choice inferInstance, fun _ hlo hhi => (hhi.not_ge hlo).elim, ha⟩,
      fun ⟨_, _, ha⟩ => ha⟩
  | succ k ih =>
    have hil : i < n := by omega
    simp only [liveStates, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    refine and_congr_right fun hm => ⟨?_, ?_⟩
    · rintro ⟨b, hb, hnext⟩
      obtain ⟨_, c, hc, ha⟩ := (ih (i := i + 1) (by omega)).mp hnext
      refine ⟨Function.update c i b, fun j hlo hhi => ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hne
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hne]
          exact hc j (by omega) hhi
      · rw [hfirst _ hil, Function.update_self, hcongr k (d := c) (by omega)]
        · exact ha
        · exact fun _ hj _ => Function.update_of_ne (by omega) _ _
    · rintro ⟨c, hc, ha⟩
      refine ⟨c i, hc i le_rfl hil, (ih (i := i + 1) (by omega)).mpr
        ⟨hstep hil hm (hc i le_rfl hil), c, fun j hj hhi => hc j (by omega) hhi, ?_⟩⟩
      exact (hfirst c hil state) ▸ ha

/-- Backward filtering from layer `i < n` retains the states of layer `i` having an allowed
transition into the live states of layer `i + 1`. -/
theorem liveStates_sub_of_lt {State Choice : Type*} [DecidableEq State] (layer : ℕ → List State)
    (choices : ℕ → List Choice) (step : ℕ → State → Choice → State) (accept : State → Bool)
    {i n : ℕ} (hi : i < n) :
    liveStates layer choices step accept (n - i) i =
      (layer i).filter fun state =>
        (choices i).any fun choice =>
          step i state choice ∈ liveStates layer choices step accept (n - (i + 1)) (i + 1) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega]
  rfl

private theorem stateOf_congr {State Choice : Type*} {step : ℕ → State → Choice → State}
    {init : State} {stateOf : (ℕ → Choice) → ℕ → State}
    (hs0 : ∀ c, stateOf c 0 = init)
    (hss : ∀ c i, stateOf c (i + 1) = step i (stateOf c i) (c i))
    {c d : ℕ → Choice} {i : ℕ} (h : ∀ j < i, c j = d j) : stateOf c i = stateOf d i := by
  induction i with
  | zero => rw [hs0, hs0]
  | succ i ih =>
    rw [hss, hss, ih fun j hj => h j (Nat.lt_succ_of_lt hj), h i (Nat.lt_succ_self i)]

/-- On exact layers generated from `init` by `step` over `choices`, the states of layer `i` are
exactly those reached by allowed choices on `[0, i)`. -/
theorem mem_exactLayer_iff {State Choice : Type*} [Nonempty Choice]
    {layer : ℕ → List State} {choices : ℕ → List Choice}
    {step : ℕ → State → Choice → State} {init : State} {stateOf : (ℕ → Choice) → ℕ → State}
    (h0 : layer 0 = [init])
    (hsucc : ∀ i st, st ∈ layer (i + 1) ↔
      ∃ st₀ ∈ layer i, ∃ b ∈ choices i, step i st₀ b = st)
    (hs0 : ∀ c, stateOf c 0 = init)
    (hss : ∀ c i, stateOf c (i + 1) = step i (stateOf c i) (c i))
    {i : ℕ} {st : State} :
    st ∈ layer i ↔ ∃ c, (∀ j < i, c j ∈ choices j) ∧ stateOf c i = st := by
  induction i generalizing st with
  | zero =>
    rw [h0, List.mem_singleton]
    exact ⟨fun h => ⟨fun _ => Classical.choice inferInstance,
      fun _ hj => absurd hj (Nat.not_lt_zero _), by rw [hs0, h]⟩,
      fun ⟨_, _, h⟩ => by rw [← h, hs0]⟩
  | succ i ih =>
    rw [hsucc]
    constructor
    · rintro ⟨st₀, h₀, b, hb, rfl⟩
      obtain ⟨c, hc, rfl⟩ := ih.1 h₀
      refine ⟨Function.update c i b, fun j hj => ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hne
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hne]
          exact hc j (by omega)
      · rw [hss, Function.update_self,
          stateOf_congr hs0 hss fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨stateOf c i, ih.2 ⟨c, fun j hj => hc j (Nat.lt_succ_of_lt hj), rfl⟩,
        c i, hc i (Nat.lt_succ_self i), (hss c i).symm⟩

private def runFrom {State Choice : Type*} (step : ℕ → State → Choice → State)
    (c : ℕ → Choice) : ℕ → ℕ → State → State
  | 0, _, st => st
  | k + 1, i, st => runFrom step c k (i + 1) (step i st (c i))

private theorem runFrom_stateOf {State Choice : Type*} {step : ℕ → State → Choice → State}
    {stateOf : (ℕ → Choice) → ℕ → State}
    (hss : ∀ c i, stateOf c (i + 1) = step i (stateOf c i) (c i))
    {c : ℕ → Choice} {n : ℕ} :
    ∀ {k i : ℕ}, i + k = n → runFrom step c k i (stateOf c i) = stateOf c n
  | 0, i, hi => by
    simp only [Nat.add_zero] at hi
    subst hi
    rfl
  | k + 1, i, hi => by
    simp only [runFrom, ← hss]
    exact runFrom_stateOf hss (by omega)

private theorem runFrom_congr {State Choice : Type*} {step : ℕ → State → Choice → State}
    {c d : ℕ → Choice} :
    ∀ {k i : ℕ} {st : State}, (∀ x, i ≤ x → x < i + k → c x = d x) →
      runFrom step c k i st = runFrom step d k i st
  | 0, _, _, _ => rfl
  | k + 1, i, st, h => by
    simp only [runFrom, h i le_rfl (by omega)]
    exact runFrom_congr fun x h1 h2 => h x (by omega) (by omega)

/-- On exact layers generated from `init` by `step` over `choices`, no transition by `b` out of
layer `j < n` reaches a live state of layer `j + 1` if and only if no allowed choice sequence
with `c j = b` reaches an accepting state at layer `n`. -/
theorem forall_not_liveStates_iff {State Choice : Type*} [DecidableEq State]
    {layer : ℕ → List State} {choices : ℕ → List Choice} {step : ℕ → State → Choice → State}
    {accept : State → Bool} {n : ℕ} {init : State} {stateOf : (ℕ → Choice) → ℕ → State}
    (h0 : layer 0 = [init])
    (hsucc : ∀ i st, st ∈ layer (i + 1) ↔
      ∃ st₀ ∈ layer i, ∃ b ∈ choices i, step i st₀ b = st)
    (hs0 : ∀ c, stateOf c 0 = init)
    (hss : ∀ c i, stateOf c (i + 1) = step i (stateOf c i) (c i))
    {j : ℕ} (hj : j < n) {b : Choice} (hb : b ∈ choices j) :
    (∀ st ∈ layer j, step j st b ∉ liveStates layer choices step accept (n - (j + 1)) (j + 1)) ↔
      ¬ ∃ c, (∀ x < n, c x ∈ choices x) ∧ c j = b ∧ accept (stateOf c n) = true := by
  have : Nonempty Choice := ⟨b⟩
  have hmem := fun {i st} => mem_exactLayer_iff h0 hsucc hs0 hss (i := i) (st := st)
  have hlive := fun {st} => mem_liveStates_iff (layer := layer) (choices := choices) (step := step)
    (accept := accept) (n := n) (finish := fun c i s => runFrom step c (n - i) i s)
    (fun _ hs hc => (hsucc _ _).2 ⟨_, hs, _, hc, rfl⟩)
    (fun _ _ => by simp [runFrom])
    (fun c i hil s => by
      rw [show n - i = (n - (i + 1)) + 1 by omega]
      rfl)
    (n - (j + 1)) (i := j + 1) (by omega) (state := st)
  constructor
  · rintro hall ⟨c, hc, hcj, hfin⟩
    have hst : stateOf c j ∈ layer j := hmem.2 ⟨c, fun x hx => hc x (by omega), rfl⟩
    refine hall (stateOf c j) hst (hlive.2 ⟨(hsucc _ _).2 ⟨_, hst, b, hb, rfl⟩,
      c, fun x _ hx => hc x hx, ?_⟩)
    rwa [← hcj, ← hss, runFrom_stateOf hss (n := n) (i := j + 1) (k := n - (j + 1)) (by omega)]
  · rintro hns st hst hA
    obtain ⟨c₁, hc₁, rfl⟩ := hmem.1 hst
    obtain ⟨-, c₂, hc₂, hfin⟩ := hlive.1 hA
    let c : ℕ → Choice := fun x => if x < j then c₁ x else if x = j then b else c₂ x
    have h1 : ∀ x < j, c x = c₁ x := fun x hx => by simp [c, hx]
    have h2 : ∀ x, j + 1 ≤ x → x < n → c x = c₂ x := fun x hx _ => by
      simp [c, show ¬ x < j by omega, show x ≠ j by omega]
    have hcj : c j = b := by simp [c]
    refine hns ⟨c, fun x hx => ?_, hcj, ?_⟩
    · by_cases h : x < j
      · rw [h1 x h]
        exact hc₁ x h
      · by_cases h' : x = j
        · subst h'
          rw [hcj]
          exact hb
        · rw [h2 x (by omega) hx]
          exact hc₂ x (by omega) hx
    · rw [← runFrom_stateOf hss (i := j + 1) (k := n - (j + 1)) (by omega), hss, hcj,
        stateOf_congr hs0 hss h1, runFrom_congr fun x hlo hhi => h2 x hlo (by omega)]
      exact hfin

end DynamicProgramming

end Cslib.Logic.PL.VeriPB

end
