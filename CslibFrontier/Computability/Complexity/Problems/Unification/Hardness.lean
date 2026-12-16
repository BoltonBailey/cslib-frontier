/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue
public import CslibFrontier.Computability.Complexity.Problems.Unification.FixedSignature
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange

/-!
# Logspace P-hardness of finite and unrestricted first-order unifiability

The reduction from false monotone circuit value uses one binary constructor and two constants.
Each wire has two endpoint variables. Equality of two terms built with the constructor forces
their corresponding arguments equal. At AND gates the two inputs connect the endpoints through
a middle variable. At OR gates either input connects them directly. A true output forces the
two constants to coincide, even if a variable may stand for an infinite tree. For a false
output, expanding the references to later wires gives a substitution by finite terms.
Thus the reduction never produces an equation with only infinite solutions.

The construction adapts the lower-bound argument of Dwork, Kanellakis and Mitchell.
They use simple DAGs, in which only leaves may be shared. Here a deterministic multitape
machine writes the two terms explicitly in prefix order, using space logarithmic in the
encoded input length. Only the correctness proof expands the substitution. Giving each wire
a slot for every gate argument lets the construction handle arbitrary fan-out.

## Main definitions

* `Cslib.Complexity.Unification.packEquations` combines a list of equations into one.
* `Cslib.Complexity.Unification.mcvToUnification` constructs the equation for a circuit.

## Main results

* `Cslib.Complexity.Unification.isUnifier_packEquations_iff` preserves every unifier.
* `Cslib.Complexity.Unification.mcvToUnification_output_false_of_eval_eq` extends the clash
  argument to evaluations where equal pair values force equal argument values.
* `Cslib.Complexity.Unification.mcvToUnification_mem_iff` proves correctness for every
  language between finite and unrestricted unifiability.
  `Cslib.Complexity.Unification.mcvToUnification_mem_unifiable_iff` is the finite case.
* `Cslib.Complexity.Unification.computableInLogSpace_mcvToUnification` gives the space bound.
* `Cslib.Complexity.Unification.logSpaceHard_of_subset` proves P-hardness for every
  such language.
* `Cslib.Complexity.Unification.logSpaceReducible_compl_monotoneCircuitValue` and
  `Cslib.Complexity.Unification.logSpaceHard` give the finite reduction and P-hardness.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §4, Theorem 2,
  lower-bound argument.
-/

public section

open Cslib.TermRewriting Cslib.Circuits Cslib.Circuits.Boolean
open FirstOrder Turing.MultiTapeTM

namespace Cslib.Complexity.Unification

section

variable {α β : Type*}

private def constant (b : Bool) : language.Term α :=
  if b then .func Symbol.one Fin.elim0 else .func Symbol.zero Fin.elim0

private def pair (l r : language.Term α) : language.Term α := .func Symbol.pair ![l, r]

private def pack : List (language.Term α) → language.Term α
  | [] => constant false
  | t :: ts => pair t (pack ts)

private theorem const_subst (σ : α → language.Term β) (b : Bool) :
    (constant b).subst σ = constant b := by
  cases b <;> simp only [constant, Bool.false_eq_true, ↓reduceIte, Language.Term.subst] <;>
    congr 1 <;> exact Subsingleton.elim _ _

private theorem subst_pair (σ : α → language.Term β) (l r : language.Term α) :
    (pair l r).subst σ = pair (l.subst σ) (r.subst σ) := by
  simp only [pair, Language.Term.subst]
  congr 1
  simp [funext_iff, Fin.forall_fin_two]

private theorem subst_pack (σ : α → language.Term β) (ts : List (language.Term α)) :
    (pack ts).subst σ = pack (ts.map (·.subst σ)) := by
  induction ts with
  | nil => exact const_subst σ false
  | cons t ts ih => simp [pack, subst_pair, ih]

private theorem eval_eq_of_pack_map_eq {γ : Type*} (eval : language.Term β → γ)
    (hpair : ∀ {ts us : Fin 2 → language.Term β},
      eval (.func Symbol.pair ts) = eval (.func Symbol.pair us) →
      ∀ k, eval (ts k) = eval (us k))
    {l : List α} {f g : α → language.Term β}
    (h : eval (pack (l.map f)) = eval (pack (l.map g))) :
    ∀ a ∈ l, eval (f a) = eval (g a) := by
  induction l with
  | nil => simp
  | cons a l ih => exact List.forall_mem_cons.mpr ⟨hpair h 0, ih (hpair h 1)⟩

private theorem subst_pair_inj (σ : α → language.Term β) {ts us : Fin 2 → language.Term α}
    (h : (Language.Term.func Symbol.pair ts).subst σ =
      (Language.Term.func Symbol.pair us).subst σ) (k : Fin 2) :
    (ts k).subst σ = (us k).subst σ :=
  congrFun (eq_of_heq (Language.Term.func.inj h).2.2) k

/-- Combine the two columns of a system of equations into a single equation by
nesting each column under the binary constructor, ending in the first constant. -/
def packEquations (es : List (language.Term α × language.Term α)) :
    UnificationInstance language α :=
  ⟨pack (es.map Prod.fst), pack (es.map Prod.snd)⟩

/-- Packing preserves exactly the substitutions that solve all the equations. -/
theorem isUnifier_packEquations_iff (σ : α → language.Term β)
    (es : List (language.Term α × language.Term α)) :
    IsUnifier σ (packEquations es).lhs (packEquations es).rhs ↔ IsUnifierList σ es := by
  constructor
  · exact eval_eq_of_pack_map_eq (·.subst σ) (subst_pair_inj σ)
  · intro h
    simp only [packEquations, IsUnifier, subst_pack, List.map_map]
    exact congrArg pack (List.map_congr_left h)

end

/-! ### Reading the circuit in wire order -/

open MonotoneCircuitValueInstance

private def gateAt (x : MonotoneCircuitValueInstance) (j : ℕ) : Boolean.Op × List ℕ :=
  x.gateList[j]?.getD (.const false, [])

private def total (x : MonotoneCircuitValueInstance) : ℕ := x.arity + x.gateList.length

private def ports (x : MonotoneCircuitValueInstance) : ℕ := 2 * x.gateList.length + 1

private def arg (g : Boolean.Op × List ℕ) (k : ℕ) : ℕ := g.2[k]?.getD 0

private def codeValue (g : Boolean.Op × List ℕ) (v : ℕ → Bool) : Bool :=
  match g.1 with
  | .const b => b
  | .and => v (arg g 0) && v (arg g 1)
  | .or => v (arg g 0) || v (arg g 1)
  | .not => false

private theorem trace_gateAt (x : MonotoneCircuitValueInstance) (j : ℕ)
    (hj : j < x.gateList.length) :
    x.trace (x.arity + j) = codeValue (gateAt x j) x.trace := by
  let k : Fin x.circuit.size := ⟨j, by simpa [gateList_length] using hj⟩
  change x.trace (Wire.gate k).toNat = codeValue (gateAt x k.val) x.trace
  rw [trace_toNat, Program.trace_gate, gateAt, List.getElem?_eq_getElem hj, x.getElem_gateList k,
    Option.getD_some]
  cases h : x.circuit.program.lines k with
  | mk op ws =>
    cases op <;> simp [codeValue, arg, trace_toNat, Monotone.interpretation] <;> rfl

private theorem gateArg_lt (x : MonotoneCircuitValueInstance) (j k : ℕ)
    (hj : j < x.gateList.length) (hk : k < 2)
    (h : (gateAt x j).1 = .and ∨ (gateAt x j).1 = .or) :
    arg (gateAt x j) k < x.arity + j := by
  have valid : Program.IsCodeFrom Boolean.signature x.arity 0 x.gateList :=
    (x.circuit.mapOp Monotone.toDeMorgan).isCodeFrom_code
  have hg : gateAt x j = x.gateList[j] := by simp [gateAt, hj]
  rw [hg] at h ⊢
  obtain ⟨hlen, hwire⟩ := valid.getElem j hj
  have hidx : k < x.gateList[j].2.length := by
    rw [hlen]
    rcases h with h | h <;> rw [h] <;> exact hk
  rw [arg, List.getElem?_eq_getElem hidx, Option.getD_some]
  exact hwire _ (List.getElem_mem hidx)

private theorem trace_input (x : MonotoneCircuitValueInstance) (i : ℕ) (hi : i < x.arity) :
    x.trace i = (List.ofFn x.input)[i]?.getD false := by
  simp [trace, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]

private def seedTest (x : MonotoneCircuitValueInstance) (i : ℕ) : Bool :=
  if i < x.arity then (List.ofFn x.input)[i]?.getD false
  else decide ((gateAt x (i - x.arity)).1 = .const true)

private theorem seed_true (x : MonotoneCircuitValueInstance) (i : ℕ) (hi : i < total x)
    (hs : seedTest x i = true) : x.trace i = true := by
  by_cases hi₀ : i < x.arity
  · simpa only [seedTest, hi₀, ite_true, trace_input _ _ hi₀] using hs
  · obtain ⟨j, rfl⟩ : ∃ j, i = x.arity + j := ⟨i - x.arity, by omega⟩
    have hj : j < x.gateList.length := Nat.lt_of_add_lt_add_left hi
    simp only [seedTest, hi₀, ↓reduceIte, Nat.add_sub_cancel_left, decide_eq_true_eq] at hs
    simp [trace_gateAt x j hj, codeValue, hs]

/-! ### Equations for the wires -/

private inductive Tag where
  | left
  | right
  | middle

private def endpoint (side : Bool) : Tag := if side then .right else .left

-- AND uses one link of the chain left ≡ middle ≡ right per input. For OR
-- each input spans both endpoints.
private def gateTag (op : Boolean.Op) (k : ℕ) (side : Bool) : Tag :=
  if op = .and then
    if k = 0 then (if side then .middle else .left)
    else (if side then .right else .middle)
  else endpoint side

private def Tag.index : Tag → ℕ
  | .left => 0
  | .right => 1
  | .middle => 2

private def variableId (i : ℕ) (tag : Tag) : ℕ := 3 * i + tag.index

-- A reference always points forward. This makes expansion to a finite term possible.
private inductive Slot (i n : ℕ) where
  | const (b : Bool)
  | ref (j : ℕ) (later : i < j) (valid : j < n) (tag : Tag)

private def Slot.term {i n : ℕ} : Slot i n → Term
  | .const b => constant b
  | .ref j _ _ tag => .var (variableId j tag)

-- Slot k is for argument k % 2 of gate k / 2. It carries a reference only if that
-- argument reads wire i. The last slot compares the output endpoints to distinct constants.
private def port (x : MonotoneCircuitValueInstance) (i k : ℕ) (side : Bool) :
    Slot i (total x) :=
  if k = 2 * x.gateList.length then .const (decide (i = (x.circuit.outputs 0).toNat) && side)
  else
    let j := x.arity + k / 2
    let g := gateAt x (k / 2)
    if h : i < j ∧ j < total x ∧ arg g (k % 2) = i ∧ (g.1 = .and ∨ g.1 = .or) then
      .ref j h.1 h.2.1 (gateTag g.1 (k % 2) side)
    else .const false

private def wireTerm (i : ℕ) (side : Bool) : Term :=
  .var (variableId i (endpoint side))

private def rightSide (x : MonotoneCircuitValueInstance) (i : ℕ) (side : Bool) : Term :=
  pack <| (List.range (ports x)).map fun k => (port x i k side).term

private def wireEqs (x : MonotoneCircuitValueInstance) (i : ℕ) : List (Term × Term) :=
  (wireTerm i false, rightSide x i false) :: (wireTerm i true, rightSide x i true) ::
    if seedTest x i then [(wireTerm i false, wireTerm i true)] else []

private def eqs (x : MonotoneCircuitValueInstance) : List (Term × Term) :=
  (List.range (total x)).flatMap (wireEqs x)

-- A wire contributes two defining equations and, when seeded, equality of its endpoints.
private theorem eval_eqs_iff {β : Type*} (x : MonotoneCircuitValueInstance) (eval : Term → β) :
    (∀ p ∈ eqs x, eval p.1 = eval p.2) ↔ ∀ i < total x,
      (∀ b, eval (wireTerm i b) = eval (rightSide x i b)) ∧
      (seedTest x i = true → eval (wireTerm i false) = eval (wireTerm i true)) := by
  simp only [eqs, List.forall_mem_flatMap, List.mem_range]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  cases hs : seedTest x i <;> simp [wireEqs, hs, Bool.forall_bool, and_assoc]

/-! ### A unifier when the output is false -/

-- True wires use the left value at both endpoints. At an AND gate the middle
-- variable takes the left value if the first input is true and the right value otherwise.
private def valueSide (x : MonotoneCircuitValueInstance) (i : ℕ) : Tag → Bool
  | .left => false
  | .right => !x.trace i
  | .middle => !x.trace (arg (gateAt x (i - x.arity)) 0)

-- Expand each endpoint's defining term, recursing only on later wires.
private def value (x : MonotoneCircuitValueInstance) (i : ℕ) (side : Bool) : Term :=
  pack <| (List.range (ports x)).map fun k =>
    match port x i k side with
    | .const b => constant b
    | .ref j _ _ tag => value x j (valueSide x j tag)
termination_by total x - i
decreasing_by omega

private def witness (x : MonotoneCircuitValueInstance) (v : ℕ) : Term :=
  let tag := match v % 3 with
    | 0 => Tag.left
    | 1 => Tag.right
    | _ => Tag.middle
  value x (v / 3) (valueSide x (v / 3) tag)

private theorem witness_variable (x : MonotoneCircuitValueInstance) (i : ℕ) (tag : Tag) :
    witness x (variableId i tag) = value x i (valueSide x i tag) := by
  cases tag <;> simp [witness, variableId, Tag.index, Nat.mul_add_div (by decide : 3 > 0)]

private theorem witness_wireTerm (x : MonotoneCircuitValueInstance) (i : ℕ) (side : Bool) :
    (wireTerm i side).subst (witness x) = value x i (side && !x.trace i) := by
  change witness x (variableId i (endpoint side)) = _
  rw [witness_variable]
  cases side <;> rfl

private theorem rightSide_witness (x : MonotoneCircuitValueInstance) (i : ℕ) (side : Bool) :
    (rightSide x i side).subst (witness x) = value x i side := by
  rw [rightSide, subst_pack, value, List.map_map]
  refine congrArg pack (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_apply]
  cases port x i k side with
  | const b => exact const_subst _ b
  | ref j _ _ tag => exact witness_variable x j tag

private theorem value_eq_of_true (x : MonotoneCircuitValueInstance)
    (hf : x.trace (x.circuit.outputs 0).toNat = false) (i : ℕ) (hi : x.trace i = true) :
    value x i false = value x i true := by
  rw [value, value]
  refine congrArg pack (List.map_congr_left fun k _ => ?_)
  have hne : i ≠ (x.circuit.outputs 0).toNat := fun he => by simp [he, hf] at hi
  by_cases hlast : k = 2 * x.gateList.length
  · simp [port, hlast, hne]
  -- Only a gate reading this wire needs its trace equation.
  simp only [port, hlast, ↓reduceIte]
  split_ifs with h
  · obtain ⟨_, hvalid, hreads, hop⟩ := h
    have htrace := trace_gateAt x (k / 2) (Nat.lt_of_add_lt_add_left hvalid)
    rcases hop with hg | hg
    · -- The first AND input selects the middle value. If the second is true,
      -- the gate value agrees with the first input.
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> rw [hk] at hreads <;>
        simp [gateTag, valueSide, htrace, codeValue, hg, hk, hreads, hi]
    · -- One true OR input makes the gate true, so its endpoints agree.
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> rw [hk] at hreads <;>
        simp [gateTag, endpoint, valueSide, htrace, codeValue, hg, hreads, hi]
  · rfl

private theorem witness_unifies (x : MonotoneCircuitValueInstance)
    (hf : x.trace (x.circuit.outputs 0).toNat = false) : IsUnifierList (witness x) (eqs x) := by
  refine (eval_eqs_iff x (·.subst (witness x))).mpr ?_
  intro i hi
  simp only [witness_wireTerm, rightSide_witness]
  constructor
  · intro b
    cases ht : x.trace i
    · simp
    · cases b
      · rfl
      · exact value_eq_of_true x hf i ht
  · intro hs
    simp [seed_true x i hi hs]

/-! ### A true output forces a clash -/

section

variable {β : Type*} {x : MonotoneCircuitValueInstance} {eval : Term → β}
  (hpair : ∀ {ts us : Fin 2 → Term},
    eval (.func Symbol.pair ts) = eval (.func Symbol.pair us) →
    ∀ k, eval (ts k) = eval (us k))

include hpair

private theorem eval_port_eq (hsol : ∀ p ∈ eqs x, eval p.1 = eval p.2)
    (i k : ℕ) (hi : i < total x) (hk : k < ports x)
    (he : eval (wireTerm i false) = eval (wireTerm i true)) :
    eval (port x i k false).term = eval (port x i k true).term := by
  have hwire := ((eval_eqs_iff x eval).mp hsol i hi).1
  have hpacked := (hwire false).symm.trans (he.trans (hwire true))
  exact eval_eq_of_pack_map_eq eval hpair hpacked k (List.mem_range.mpr hk)

-- Equality on input k forces equality along its half of the chain for AND,
-- or directly between the endpoints for OR.
private theorem eval_gate_port (hsol : ∀ p ∈ eqs x, eval p.1 = eval p.2)
    (j k : ℕ) (hj : j < x.gateList.length) (hk : k < 2)
    (ho : (gateAt x j).1 = .and ∨ (gateAt x j).1 = .or)
    (hs : eval (wireTerm (arg (gateAt x j) k) false) =
      eval (wireTerm (arg (gateAt x j) k) true)) :
    eval (.var (variableId (x.arity + j) (gateTag (gateAt x j).1 k false))) =
      eval (.var (variableId (x.arity + j) (gateTag (gateAt x j).1 k true))) := by
  have hi := gateArg_lt x j k hj hk ho
  have hw : x.arity + j < total x := Nat.add_lt_add_left hj _
  have hd : (2 * j + k) / 2 = j := by omega
  have hm : (2 * j + k) % 2 = k := by omega
  have hn : 2 * j + k < 2 * x.gateList.length := by omega
  have h := eval_port_eq hpair hsol _ (2 * j + k) (hi.trans hw) (Nat.lt_succ_of_lt hn) hs
  simpa [port, hn.ne, hd, hm, hi, hw, ho, Slot.term] using h

private theorem eval_eq_of_true (hsol : ∀ p ∈ eqs x, eval p.1 = eval p.2)
    (i : ℕ) (hi : i < total x) (ht : x.trace i = true) :
    eval (wireTerm i false) = eval (wireTerm i true) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hseed := ((eval_eqs_iff x eval).mp hsol i hi).2
    by_cases hi₀ : i < x.arity
    · apply hseed
      simpa only [seedTest, hi₀, ite_true, trace_input _ _ hi₀] using ht
    · obtain ⟨j, rfl⟩ : ∃ j, i = x.arity + j := ⟨i - x.arity, by omega⟩
      have hj : j < x.gateList.length := Nat.lt_of_add_lt_add_left hi
      have hgate := (trace_gateAt x j hj).symm.trans ht
      have propagate (k : ℕ) (hk : k < 2)
          (hg : (gateAt x j).1 = .and ∨ (gateAt x j).1 = .or)
          (htr : x.trace (arg (gateAt x j) k) = true) :=
        have hlt := gateArg_lt x j k hj hk hg
        eval_gate_port hpair hsol j k hj hk hg (ih _ hlt (hlt.trans hi) htr)
      cases hg : (gateAt x j).1 with
      | const b =>
        apply hseed
        simpa [seedTest, codeValue, hg] using hgate
      | not => simp [codeValue, hg] at hgate
      | and =>
        -- Both inputs are true, so their equalities meet at the middle variable.
        simp only [codeValue, hg, Bool.and_eq_true] at hgate
        have hleft := propagate 0 (by decide) (.inl hg) hgate.1
        have hright := propagate 1 (by decide) (.inl hg) hgate.2
        simp only [hg, gateTag, ↓reduceIte] at hleft hright
        exact hleft.trans hright
      | or =>
        -- Either input alone identifies the two endpoints.
        simp only [codeValue, hg, Bool.or_eq_true] at hgate
        rcases hgate with hleft | hright
        · simpa [hg, gateTag, wireTerm] using propagate 0 (by decide) (.inr hg) hleft
        · simpa [hg, gateTag, wireTerm] using propagate 1 (by decide) (.inr hg) hright

end

/-- Turn a monotone circuit and its input into one equation between finite terms.
The two columns of the wire equations form the left and right terms. -/
def mcvToUnification (x : MonotoneCircuitValueInstance) : UnificationInstance language ℕ :=
  packEquations (eqs x)

/-- An evaluation that solves the circuit equation forces a false output if it distinguishes
the constants and equal pair values imply equal values of corresponding arguments.
The values can be infinite trees. -/
theorem mcvToUnification_output_false_of_eval_eq {β : Type*} (x : MonotoneCircuitValueInstance)
    (eval : Term → β) (hpair : ∀ {ts us : Fin 2 → Term},
      eval (.func Symbol.pair ts) = eval (.func Symbol.pair us) →
      ∀ k, eval (ts k) = eval (us k))
    (hne : eval (.func Symbol.zero Fin.elim0) ≠ eval (.func Symbol.one Fin.elim0))
    (h : eval (mcvToUnification x).lhs = eval (mcvToUnification x).rhs) :
    x ∉ MonotoneCircuitValue := by
  intro htrue
  have hsol := eval_eq_of_pack_map_eq eval hpair h
  have hi : (x.circuit.outputs 0).toNat < total x := by
    rw [total, gateList_length]
    exact (x.circuit.outputs 0).toNat_lt
  have he := eval_eq_of_true hpair hsol _ hi ((x.trace_toNat _).trans htrue)
  have ha := eval_port_eq hpair hsol _ (2 * x.gateList.length) hi (Nat.lt_succ_self _) he
  apply hne
  simpa [port, Slot.term, constant] using ha

open scoped InfiniteTerm in
/-- A false output gives a finite solution. A true output rules out even an infinite
solution. Thus every language between finite and unrestricted unifiability agrees
on the equations produced by the reduction. -/
theorem mcvToUnification_mem_iff {S : Set (UnificationInstance language ℕ)}
    (hfin : Unifiable language ℕ ⊆ S) (hinf : S ⊆ UnrestrictedUnifiable language ℕ)
    (x : MonotoneCircuitValueInstance) : mcvToUnification x ∈ S ↔ x ∉ MonotoneCircuitValue := by
  constructor
  · intro h
    obtain ⟨σ, eq⟩ := hinf h
    apply mcvToUnification_output_false_of_eval_eq x (·.realize σ) _ _ eq
    · intro _ _ hpair
      obtain ⟨_, _, args⟩ := InfiniteTerm.func_inj hpair
      exact args
    · intro clash
      cases eq_of_heq (InfiniteTerm.func_inj clash).1
  · intro h
    apply hfin
    refine ⟨witness x, (isUnifier_packEquations_iff _ (eqs x)).mpr (witness_unifies x ?_)⟩
    rw [trace_toNat]
    exact Bool.eq_false_iff.mpr h

/-- The equation has a finite unifier exactly when the monotone circuit outputs false. -/
theorem mcvToUnification_mem_unifiable_iff (x : MonotoneCircuitValueInstance) :
    mcvToUnification x ∈ Unifiable language ℕ ↔ x ∉ MonotoneCircuitValue :=
  mcvToUnification_mem_iff (Set.Subset.refl _) unifiable_subset_unrestrictedUnifiable x

/-! ### Prefix encoding -/

attribute [local simp] termCode_var

@[local simp] private theorem termCode_constant (b : Bool) :
    termCode symbolCode (constant b) = [if b then 2 else 1] := by
  cases b <;> rfl

private theorem termCode_pack (l : List Term) :
    termCode symbolCode (pack l) = l.flatMap (fun t => 0 :: termCode symbolCode t) ++ [1] := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp [pack, pair, termCode_pair, ih, List.append_assoc]

private def Slot.code {i n : ℕ} : Slot i n → ℕ
  | .const b => if b then 2 else 1
  | .ref j _ _ tag => variableId j tag + 3

private theorem Slot.termCode_eq {i n : ℕ} (s : Slot i n) :
    termCode symbolCode s.term = [s.code] := by
  cases s <;> simp [Slot.term, Slot.code]

private theorem rightSide_code (x : MonotoneCircuitValueInstance) (i : ℕ) (side : Bool) :
    termCode symbolCode (rightSide x i side) =
      (List.range (ports x)).flatMap (fun k => [0, (port x i k side).code]) ++ [1] := by
  simp only [rightSide, termCode_pack, List.flatMap_map, Slot.termCode_eq]

/-! ### Logspace writing -/

section Space

variable {α : Type} {enc : α ↪ List Bool} {x : α → MonotoneCircuitValueInstance}
  {i j k : α → ℕ}

@[local fun_prop]
private theorem count_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue) :
    ComputableInLogSpace (fun a => (gateList (x a)).length) enc encUnary :=
  ComputableInLogSpace.listLength.comp' (gateList_logSpace hx)

@[local fun_prop]
private theorem outEq_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => decide (i a = ((x a).circuit.outputs 0).toNat)) enc encBool :=
  .equal hi.unaryToBinary (output_logSpace hx)

@[local fun_prop]
private theorem inputBit_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => (List.ofFn (x a).input)[i a]?.getD false) enc encBool :=
  ((ComputableInLogSpace.bitsHeadD false).comp'
    ((input_logSpace hx).bitsDrop' hi)).congr_fun fun _ => by
      simp [List.head?_drop]

private theorem gateAt_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun a => gateAt (x a) (j a)) enc encGate :=
  (ComputableInLogSpace.optionGetD _).comp' ((gateList_logSpace hx).getElem?' hj)

@[local fun_prop]
private theorem opEq_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hj : ComputableInLogSpace j enc encUnary) (c : Boolean.Op) :
    ComputableInLogSpace (fun a => decide ((gateAt (x a) (j a)).1 = c)) enc encBool :=
  .equal (gateAt_logSpace hx hj).fst' (.const c)

@[local fun_prop]
private theorem seedTest_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => seedTest (x a) (i a)) enc encBool := by
  unfold seedTest
  fun_prop

private theorem portCode_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) (hk : ComputableInLogSpace k enc encUnary)
    (side : Bool) :
    ComputableInLogSpace (fun a => (port (x a) (i a) (k a) side).code) enc encNat := by
  apply ComputableInLogSpace.unaryToBinary
  simp only [port, apply_ite Slot.code, apply_dite Slot.code]
  simp only [Slot.code, dite_eq_ite, ite_and, ite_or, total, variableId, gateTag,
    apply_ite Tag.index]
  -- Compare the selected gate argument with the wire number in binary.
  -- Keep this proof local so search need not try it on unrelated equalities.
  have hgate := gateAt_logSpace (j := fun a => k a / 2) hx (by fun_prop)
  have hpos : ComputableInLogSpace (fun a => k a % 2) enc encUnary := by fun_prop
  have harg := ComputableInLogSpace.equal
    ((ComputableInLogSpace.optionGetD 0).comp' (hgate.snd'.getElem?' hpos)) hi.unaryToBinary
  fun_prop

private theorem rightSide_logSpace (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) (side : Bool) :
    ComputableInLogSpace (fun a => termCode symbolCode (rightSide (x a) (i a) side)) enc
      (encList encNat) := by
  simp only [rightSide_code]
  have hcount : ComputableInLogSpace (fun a => ports (x a)) enc encUnary := by
    unfold ports
    fun_prop
  refine .listAppend (hcount.flatMap_range_of_logSpace
    (f := fun p => [0, (port (x p.1) (i p.1) p.2 side).code]) ?_) (.const [1])
  have hfst := ComputableInLogSpace.fst enc encUnary
  have hport := portCode_logSpace (hx.comp' hfst) (hi.comp' hfst)
    (ComputableInLogSpace.snd enc encUnary) side
  exact .listCons (.const 0) (.listCons hport (.const []))

-- Write one column of this wire's equations. Each term is preceded by the
-- constructor from packing. The seed contributes no symbols when it is absent.
private theorem wireEqs_logSpace (right : Bool)
    (hx : ComputableInLogSpace x enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => (wireEqs (x a) (i a)).flatMap fun e =>
      0 :: termCode symbolCode (if right then e.2 else e.1)) enc (encList encNat) := by
  -- Expose each variable's single symbol so proof search can distinguish it
  -- from the prefix code of a packed right-hand side.
  have hvar (side : Bool) :
      ComputableInLogSpace (fun a => variableId (i a) (endpoint side) + 3) enc encNat := by
    apply ComputableInLogSpace.unaryToBinary
    unfold variableId
    fun_prop
  have hright := rightSide_logSpace hx hi
  cases right
  all_goals
    simp only [wireEqs, List.flatMap_cons, apply_ite (List.flatMap _), List.flatMap_nil,
      Bool.false_eq_true, ↓reduceIte, wireTerm, termCode_var]
    fun_prop

private theorem column_logSpace (right : Bool) :
    ComputableInLogSpace (fun x => pack ((eqs x).map (if right then Prod.snd else Prod.fst)))
      encMonotoneCircuitValue (encTerm symbolCode) := by
  have hcount : ComputableInLogSpace total encMonotoneCircuitValue encUnary := by
    unfold total
    fun_prop
  have hcolumn := hcount.flatMap_range_of_logSpace
    (wireEqs_logSpace right (ComputableInLogSpace.fst encMonotoneCircuitValue encUnary)
      (ComputableInLogSpace.snd encMonotoneCircuitValue encUnary))
  refine (hcolumn.listAppend (.const [1])).congr fun x => ?_
  apply congrArg (encList encNat)
  cases right <;> simp only [termCode_pack, eqs, List.flatMap_map, List.flatMap_assoc,
    Bool.false_eq_true, ↓reduceIte]

/-- The reduction writes the two prefix traversals in deterministic logarithmic space. -/
theorem computableInLogSpace_mcvToUnification :
    ComputableInLogSpace mcvToUnification encMonotoneCircuitValue
      (encUnificationInstance language ℕ symbolCode) :=
  (ComputableInLogSpace.pair (column_logSpace false) (column_logSpace true)).congr fun _ => rfl

end Space

private theorem reduction {S : Set (UnificationInstance language ℕ)}
    (hfin : Unifiable language ℕ ⊆ S) (hinf : S ⊆ UnrestrictedUnifiable language ℕ) :
    LogSpaceReducible encMonotoneCircuitValue (encUnificationInstance language ℕ symbolCode)
      MonotoneCircuitValueᶜ S :=
  ⟨mcvToUnification, computableInLogSpace_mcvToUnification,
    fun x => (mcvToUnification_mem_iff hfin hinf x).symm⟩

/-- Monotone circuits with false output reduce to unifiability of finite terms. -/
theorem logSpaceReducible_compl_monotoneCircuitValue :
    LogSpaceReducible encMonotoneCircuitValue (encUnificationInstance language ℕ symbolCode)
      MonotoneCircuitValueᶜ (Unifiable language ℕ) :=
  reduction (Set.Subset.refl _) unifiable_subset_unrestrictedUnifiable

/-- Any language that accepts every finitely solvable equation and rejects every
equation with no solution even in infinite trees is P-hard. It may answer either way
when all solutions require an infinite tree. As in [DworkKanellakisMitchell1984],
Theorem 2, p. 45, one construction serves both problems. -/
theorem logSpaceHard_of_subset {S : Set (UnificationInstance language ℕ)}
    (hfin : Unifiable language ℕ ⊆ S) (hinf : S ⊆ UnrestrictedUnifiable language ℕ) :
    LogSpaceHard @P (encUnificationInstance language ℕ symbolCode) S :=
  LogSpaceHard.trans
    (HardUnder.compl (fun _ _ h => h.compl) (fun _ _ hA => compl_mem_P hA)
      MonotoneCircuitValue.logSpaceHard) (reduction hfin hinf)

/-- Finite first-order unifiability is P-hard under deterministic logspace many-one
reductions, even with just one binary constructor and two constants. -/
theorem logSpaceHard :
    LogSpaceHard @P (encUnificationInstance language ℕ symbolCode) (Unifiable language ℕ) :=
  logSpaceHard_of_subset (Set.Subset.refl _) unifiable_subset_unrestrictedUnifiable

/-- A variable can be unified with a constant. -/
private example : ⟨.var 0, constant true⟩ ∈ Unifiable language ℕ :=
  ⟨fun _ => constant true, (const_subst _ _).symm⟩

/-- Identifying two different variables is allowed. -/
private example : ⟨.var 0, .var 1⟩ ∈ Unifiable language ℕ :=
  ⟨fun _ => constant false, rfl⟩

/-- A substitution cannot identify distinct constants. -/
private example : ⟨constant false, constant true⟩ ∉ Unifiable language ℕ := by
  rintro ⟨σ, hσ⟩
  change (constant false).subst σ = (constant true).subst σ at hσ
  rw [const_subst, const_subst] at hσ
  cases (Language.Term.func.inj hσ).2.1

/-- The occurs check rules out `x = pair x x`, which the full infinite binary tree solves.
Thus the two bounds in `logSpaceHard_of_subset` differ even for this signature. -/
private example : ⟨.var 0, pair (.var 0) (.var 0)⟩ ∈
    UnrestrictedUnifiable language ℕ \ Unifiable language ℕ := by
  simpa only [pair, Matrix.vec_single_eq_const, Matrix.vecCons_const] using
    cyclic_mem_unrestrictedUnifiable_diff_unifiable (L := language) Symbol.pair 0

end Cslib.Complexity.Unification
