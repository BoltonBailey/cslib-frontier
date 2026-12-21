/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Tropical.Recession
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Program
public import Cslib.Computability.Circuit.Signature
public import Cslib.Computability.Circuit.Simulation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Topology.Order.Lattice

/-!
# Scalar tropical circuits, recession homogenization, and balanced descent

This module instantiates the canonical `Cslib.Circuits` straight-line circuit framework with the
**scalar tropical circuit (STC)** basis over `ℝ` with optional extremum identity (`-∞` for `max`,
`+∞` for `min`), following [HertrichStargalla2026].

An STC allows:
* arbitrary real additive constant leaves `c : ℝ`;
* the optional extremum identity leaf `extId` (`-∞` for `.max`, `+∞` for `.min`);
* binary addition gates `g₁ + g₂` (including self-addition `g₁ = g₂`);
* nonnegative real scalar multiplication gates `λ · g₁` (`λ ≥ 0`), under either convention for
  `0 · extId` (`ZeroIdRule.toZero` gives `0`; `ZeroIdRule.toId` preserves `extId`);
* arbitrary finite nonempty fan-in extremum gates `ext (r)` taking `r + 1` arguments (`max` or
  `min`, matching `ExtMode`).

We establish the circuit-side core of [HertrichStargalla2026] (specific combinatorial lower bounds
such as directed spanning trees or bipartite matchings are not yet formalized here and are tracked
in issue #12171):
1. **Pruning & recession homogenization (`recession_eq_target`):** dead `extId` branches are
   eliminated syntactically by `genInterp`, and any STC computing a positively homogeneous target
   `target` on `ℝ_{≥ 0}^N` up to raywise sublinear additive error `Tropical.ApproxRaywise`
   (including exact computation, bounded additive error, and `o(‖x‖₁)` additive error) produces a
   nonempty finite generator set `S_out ⊆ ℝ_{≥ 0}^N` whose exact extremum of linear forms equals
   `target` on `ℝ_{≥ 0}^N`.
2. **Generic `ℓ₀`-support balanced `+`-gate descent (`exists_balancedAddGate`):** for any vector
   `v₀ ∈ S_out` with `k = |supp(v₀)| ≥ 3`, descending through the DAG reaches a binary addition
   gate `j ∈ addGateSet` (counted by `Program.cost addCost` via `card_addGateSet`) with positive
   cross-path multiplier `lam > 0`, generator `vec`, and nonnegative remainder `rem` satisfying
   `lam * vec + rem = v₀`, `k < 3 * |supp(vec)| ≤ 2 * k`, and closure
   `∀ a ∈ S_j, lam * a + rem ∈ S_out`.

## Main definitions

* `Cslib.Circuits.ScalarTropical.ExtMode`, `Cslib.Circuits.ScalarTropical.ZeroIdRule`
* `Cslib.Circuits.ScalarTropical.Op`, `Cslib.Circuits.ScalarTropical.signature`
* `Cslib.Circuits.ScalarTropical.interpretation`, `Cslib.Circuits.ScalarTropical.evalCircuit`
* `Cslib.Circuits.ScalarTropical.addCost`, `Cslib.Circuits.ScalarTropical.addGateSet`
* `Cslib.Circuits.ScalarTropical.NonemptyVecs`, `Cslib.Circuits.ScalarTropical.genInterp`,
  `Cslib.Circuits.ScalarTropical.wireGen`
* `Cslib.Circuits.ScalarTropical.vecSupport`, `Cslib.Circuits.ScalarTropical.BalancedAssignment`

## Main results

* `Cslib.Circuits.ScalarTropical.card_addGateSet`
* `Cslib.Circuits.ScalarTropical.trace_recession_tendsto`,
  `Cslib.Circuits.ScalarTropical.recession_eq_target`
* `Cslib.Circuits.ScalarTropical.exists_balancedAddGate`

## References

* [C. Hertrich and M. Stargalla, *Tropical Circuits with Scalar Multiplication
  Gates*][HertrichStargalla2026]
-/

public section

namespace Cslib.Circuits.ScalarTropical

open Finset Filter Topology

/-! ### Extremum modes and helper lemmas -/

/-- Choice of tropical extremum operation: `max` or `min`. -/
inductive ExtMode where
  /-- Maximum-plus scalar tropical circuit `(max, +, ·_{≥ 0}, ℝ ∪ {-∞})`. -/
  | max
  /-- Minimum-plus scalar tropical circuit `(min, +, ·_{≥ 0}, ℝ ∪ {+∞})`. -/
  | min
  deriving DecidableEq, Repr

/-- Convention for scaling the extremum identity (`-∞` for `max`, `+∞` for `min`) by `0`. -/
inductive ZeroIdRule where
  /-- `0 · ι = 0` (turns the gate into the finite constant `0`). -/
  | toZero
  /-- `0 · ι = ι` (propagates the dead identity branch). -/
  | toId
  deriving DecidableEq, Repr

/-- Evaluate `max` or `min` of a real-valued function over a nonempty `Finset`. -/
@[expose] def ExtMode.evalFinset {α : Type*} (mode : ExtMode)
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) : ℝ :=
  match mode with
  | .max => s.sup' hs f
  | .min => s.inf' hs f

@[simp]
theorem ExtMode.evalFinset_singleton {α : Type*} (mode : ExtMode) (a : α) (f : α → ℝ) :
    mode.evalFinset {a} (Finset.singleton_nonempty a) f = f a := by
  cases mode <;> simp [ExtMode.evalFinset]

theorem ExtMode.evalFinset_congr {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) :
    mode.evalFinset s hs f = mode.evalFinset s hs g := by
  cases mode with
  | max => exact Finset.sup'_congr hs rfl h
  | min => exact Finset.inf'_congr hs rfl h

theorem ExtMode.evalFinset_mul_nonneg {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mode.evalFinset s hs (fun a => c * f a) = c * mode.evalFinset s hs f := by
  rcases hc.eq_or_lt with rfl | hcpos
  · cases mode <;> simp [ExtMode.evalFinset]
  · cases mode with
    | max => exact (map_finset_sup' (OrderIso.mulLeft₀ c hcpos) hs f).symm
    | min => exact (map_finset_inf' (OrderIso.mulLeft₀ c hcpos) hs f).symm

theorem ExtMode.evalFinset_div_pos {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    mode.evalFinset s hs (fun a => f a / c) = mode.evalFinset s hs f / c := by
  simpa only [div_eq_inv_mul] using mode.evalFinset_mul_nonneg hs f (le_of_lt (inv_pos.mpr hc))

private theorem ExtMode.evalFinset_min_eq_neg_max {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) :
    ExtMode.min.evalFinset s hs f = -ExtMode.max.evalFinset s hs (fun a => -f a) :=
  le_antisymm
    (le_neg.mpr (Finset.sup'_le hs _ fun _ ha => neg_le_neg (Finset.inf'_le f ha)))
    (Finset.le_inf' hs _ fun _ ha => neg_le.mp (Finset.le_sup' (fun b => -f b) ha))

private theorem ExtMode.evalFinset_add {α β : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) {t : Finset β} (ht : t.Nonempty)
    (f : α → ℝ) (g : β → ℝ) :
    mode.evalFinset (s ×ˢ t) (hs.product ht) (fun p => f p.1 + g p.2) =
      mode.evalFinset s hs f + mode.evalFinset t ht g := by
  have hmax (f : α → ℝ) (g : β → ℝ) :
      (s ×ˢ t).sup' (hs.product ht) (fun p => f p.1 + g p.2) = s.sup' hs f + t.sup' ht g := by
    obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hs f
    obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_sup' ht g
    exact le_antisymm
      (Finset.sup'_le _ _ fun _ hp => add_le_add (Finset.le_sup' f (Finset.mem_product.mp hp).1)
        (Finset.le_sup' g (Finset.mem_product.mp hp).2))
      (hfa ▸ hgb ▸ Finset.le_sup' (fun p : α × β => f p.1 + g p.2) (Finset.mk_mem_product ha hb))
  cases mode with
  | max => exact hmax f g
  | min =>
    rw [ExtMode.evalFinset_min_eq_neg_max, ExtMode.evalFinset_min_eq_neg_max,
      ExtMode.evalFinset_min_eq_neg_max]
    simpa only [ExtMode.evalFinset, neg_add] using
      congrArg Neg.neg (hmax (fun a => -f a) (fun b => -g b))

theorem ExtMode.evalFinset_image {α β : Type*} [DecidableEq β] (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (g : α → β) (f : β → ℝ) :
    mode.evalFinset (s.image g) (hs.image g) f = mode.evalFinset s hs (fun a => f (g a)) := by
  cases mode with
  | max => exact Finset.sup'_image (hs.image g) _
  | min => exact Finset.inf'_image (hs.image g) _

private theorem ExtMode.evalFinset_biUnion {α β : Type*} [DecidableEq β] (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) {t : α → Finset β} (ht : ∀ a ∈ s, (t a).Nonempty)
    (hU : (s.biUnion t).Nonempty) (f : β → ℝ) (g : α → ℝ)
    (hg : ∀ a (ha : a ∈ s), g a = mode.evalFinset (t a) (ht a ha) f) :
    mode.evalFinset (s.biUnion t) hU f = mode.evalFinset s hs g := by
  have hmax (f : β → ℝ) (g : α → ℝ) (hg : ∀ a (ha : a ∈ s), g a = (t a).sup' (ht a ha) f) :
      (s.biUnion t).sup' hU f = s.sup' hs g :=
    le_antisymm
      (Finset.sup'_le hU _ fun _ hy =>
        let ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
        ((Finset.le_sup' f hya).trans_eq (hg a ha).symm).trans (Finset.le_sup' g ha))
      (Finset.sup'_le hs _ fun a ha => (hg a ha).symm ▸ Finset.sup'_le (ht a ha) _ fun _ hy =>
        Finset.le_sup' f (Finset.mem_biUnion.mpr ⟨a, ha, hy⟩))
  cases mode with
  | max => exact hmax f g hg
  | min =>
    rw [ExtMode.evalFinset_min_eq_neg_max, ExtMode.evalFinset_min_eq_neg_max]
    exact congrArg Neg.neg <| hmax (fun b => -f b) (fun a => -g a) fun a ha => by
      rw [hg a ha, ExtMode.evalFinset_min_eq_neg_max, neg_neg, ExtMode.evalFinset]

/-! ### Scalar tropical circuit signature, semantics, and gate counts -/

/-- Operations of the scalar tropical circuit basis over `ℝ` with optional extremum identity. -/
inductive Op where
  /-- Arbitrary finite real additive constant leaf `c ∈ ℝ`. -/
  | const (c : ℝ)
  /-- Extremum identity leaf (`-∞` for `.max`, `+∞` for `.min`). -/
  | extId
  /-- Binary addition gate `g₁ + g₂` (self-addition `g₁ = g₂` allowed). -/
  | add
  /-- Nonnegative scalar multiplication gate `coeff · g₁` (`0 ≤ coeff`). -/
  | scale (coeff : ℝ) (hcoeff : 0 ≤ coeff)
  /-- Arbitrary finite nonempty fan-in extremum gate of arity `fanInPred + 1 ≥ 1`. -/
  | ext (fanInPred : ℕ)

/-- Signature of scalar tropical circuits: constants (`0`-ary), `extId` (`0`-ary), binary `+`,
nonnegative real scaling (`1`-ary), and unbounded finite fan-in `ext` (`r + 1`-ary). -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .extId => 0
    | .add => 2
    | .scale _ _ => 1
    | .ext r => r + 1

/-- Scale an `Option ℝ` value (where `none` represents the extremum identity) by `c`. -/
@[expose] noncomputable def evalScale (rule : ZeroIdRule) (c : ℝ) (v : Option ℝ) : Option ℝ :=
  match v with
  | some a => some (c * a)
  | none =>
    match rule with
    | .toZero => if c = 0 then some 0 else none
    | .toId => none

/-- Evaluate an `(r + 1)`-ary extremum gate over `Option ℝ`, dropping `none` identity arguments. -/
@[expose] noncomputable def evalExt (mode : ExtMode) {r : ℕ}
    (args : Fin (r + 1) → Option ℝ) : Option ℝ :=
  let live : Finset (Fin (r + 1)) := Finset.univ.filter fun i => (args i).isSome
  if h : live.Nonempty then
    some (mode.evalFinset live h fun i => (args i).getD 0)
  else
    none

/-- Standard `Option ℝ` interpretation of `signature`, where `none` represents `-∞` for `.max` and
`+∞` for `.min`. -/
@[expose] noncomputable def interpretation (mode : ExtMode) (rule : ZeroIdRule) :
    Interpretation signature (Option ℝ)
  | .const c, _ => some c
  | .extId, _ => none
  | .add, args =>
    match args 0, args 1 with
    | some a, some b => some (a + b)
    | _, _ => none
  | .scale c _, args => evalScale rule c (args 0)
  | .ext _, args => evalExt mode args

/-- Evaluate a single-output scalar tropical circuit on a real input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def evalCircuit (mode : ExtMode) (rule : ZeroIdRule) {N : ℕ}
    (C : Circuit signature N 1) (x : Fin N → ℝ) : Option ℝ :=
  C.eval (interpretation mode rule) (fun i => some (x i)) 0

/-- Count binary addition gates, with all other operations free (for `Program.cost`). -/
@[expose] def addCost : Op → ℕ
  | .add => 1
  | _ => 0

@[simp] theorem addCost_add : addCost .add = 1 := rfl
@[simp] theorem addCost_const (c : ℝ) : addCost (.const c) = 0 := rfl
@[simp] theorem addCost_extId : addCost .extId = 0 := rfl
@[simp] theorem addCost_scale (c : ℝ) (hc : 0 ≤ c) : addCost (.scale c hc) = 0 := rfl
@[simp] theorem addCost_ext (r : ℕ) : addCost (.ext r) = 0 := rfl

/-- Indices of binary addition gates in a scalar tropical program. -/
@[expose] def addGateSet {N g : ℕ} (P : Program signature N g) : Finset (Fin g) :=
  Finset.univ.filter fun j => addCost (P.lines j).op = 1

theorem mem_addGateSet_iff {N g : ℕ} (P : Program signature N g) (j : Fin g) :
    j ∈ addGateSet P ↔ (P.lines j).op = .add := by
  simp only [addGateSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases (P.lines j).op <;> simp [addCost]

/-- The number of binary addition gates in `addGateSet P` equals `P.cost addCost`. -/
theorem card_addGateSet {N g : ℕ} (P : Program signature N g) :
    #(addGateSet P) = P.cost addCost := by
  rw [Program.cost_eq_sum, addGateSet, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases (P.lines j).op <;> rfl

/-! ### Finite generator-set semantics and recession homogenization -/

/-- Nonempty finite sets of coefficient vectors in `ℝ^N`. -/
abbrev NonemptyVecs (N : ℕ) :=
  { S : Finset (Fin N → ℝ) // S.Nonempty }

/-- Input generator assignment mapping wire `i` to the singleton `{e_i}`. -/
@[expose] def inputGen (N : ℕ) (i : Fin N) : Option (NonemptyVecs N) :=
  some ⟨{Pi.single i (1 : ℝ)}, Finset.singleton_nonempty _⟩

/-- Syntactic recession generator interpretation over `Option (NonemptyVecs N)`.
Replaces every finite additive constant by `{0}`, eliminates dead `extId` branches, and turns
`0`-scaling into `{0}` (respecting `rule` on `none`). -/
@[expose] noncomputable def genInterp (rule : ZeroIdRule) (N : ℕ) :
    Interpretation signature (Option (NonemptyVecs N))
  | .const _, _ => some ⟨{0}, Finset.singleton_nonempty _⟩
  | .extId, _ => none
  | .add, args =>
    match args 0, args 1 with
    | some S₀, some S₁ =>
      some ⟨(S₀.val ×ˢ S₁.val).image (fun p => p.1 + p.2),
          (S₀.property.product S₁.property).image _⟩
    | _, _ => none
  | .scale c _, args =>
    match args 0 with
    | some S =>
      if c = 0 then some ⟨{0}, Finset.singleton_nonempty _⟩
      else some ⟨S.val.image (fun v i => c * v i), S.property.image _⟩
    | none =>
      match rule with
      | .toZero => if c = 0 then some ⟨{0}, Finset.singleton_nonempty _⟩ else none
      | .toId => none
  | .ext r, args =>
    let live : Finset (Fin (r + 1)) := Finset.univ.filter fun i => (args i).isSome
    if h : live.Nonempty then
      let U : Finset (Fin N → ℝ) :=
        live.biUnion fun i =>
          match args i with
          | some S => S.val
          | none => ∅
      have hU : U.Nonempty := by
        obtain ⟨i, hi⟩ := h
        have his : (args i).isSome = true := (Finset.mem_filter.mp hi).2
        cases harg : args i with
        | none => simp [harg] at his
        | some S =>
          obtain ⟨v, hv⟩ := S.property
          exact ⟨v, Finset.mem_biUnion.mpr ⟨i, hi, by simp [harg, hv]⟩⟩
      some ⟨U, hU⟩
    else
      none

/-- The recession generator set attached to wire `w` of program `P` (`none` iff dead). -/
@[expose] noncomputable def wireGen (rule : ZeroIdRule) {N g : ℕ}
    (P : Program signature N g) (w : Wire N g) : Option (NonemptyVecs N) :=
  P.trace (genInterp rule N) (inputGen N) w

private theorem genInterp_add_eq_some_iff {rule : ZeroIdRule} {N : ℕ}
    {args : Fin 2 → Option (NonemptyVecs N)} {S : NonemptyVecs N} :
    genInterp rule N .add args = some S ↔
      ∃ S₀ S₁ : NonemptyVecs N,
        args 0 = some S₀ ∧ args 1 = some S₁ ∧
        S = ⟨(S₀.val ×ˢ S₁.val).image fun q => q.1 + q.2,
          (S₀.property.product S₁.property).image _⟩ := by
  classical
  simp only [genInterp]
  cases args 0 <;> cases args 1 <;> simp [eq_comm]

private theorem genInterp_scale_eq_some_iff {rule : ZeroIdRule} {N : ℕ} {c : ℝ} {hc : 0 ≤ c}
    {args : Fin 1 → Option (NonemptyVecs N)} {S : NonemptyVecs N} :
    genInterp rule N (.scale c hc) args = some S ↔
      (c = 0 ∧ (args 0 = none → rule = .toZero) ∧ S = ⟨{0}, Finset.singleton_nonempty _⟩) ∨
      (0 < c ∧ ∃ S₀ : NonemptyVecs N, args 0 = some S₀ ∧
        S = ⟨S₀.val.image fun v i => c * v i, S₀.property.image _⟩) := by
  classical
  simp only [genInterp]
  rcases hc.eq_or_lt with rfl | hcpos
  · cases args 0 <;> cases rule <;> simp [eq_comm]
  · cases args 0 <;> cases rule <;> simp [hcpos, hcpos.ne', eq_comm]

private theorem mem_of_genInterp_ext_eq_some {rule : ZeroIdRule} {N r : ℕ}
    {args : Fin (r + 1) → Option (NonemptyVecs N)} {S : NonemptyVecs N}
    (hS : genInterp rule N (.ext r) args = some S) {v : Fin N → ℝ} (hv : v ∈ S.val) :
    ∃ (idx : Fin (r + 1)) (Si : NonemptyVecs N),
      args idx = some Si ∧ v ∈ Si.val ∧ Si.val ⊆ S.val := by
  classical
  simp only [genInterp] at hS
  split_ifs at hS with hne
  rcases Option.some.inj hS with rfl
  obtain ⟨idx, hidx, hvidx⟩ := Finset.mem_biUnion.mp hv
  cases harg : args idx with
  | none => simp [harg] at hvidx
  | some Si =>
    exact ⟨idx, Si, harg, by simpa only [harg] using hvidx, fun a ha =>
      Finset.mem_biUnion.mpr ⟨idx, hidx, by simp [harg, ha]⟩⟩

/-- Every generator vector in `wireGen` has nonnegative coordinates. -/
theorem wireGen_nonneg (rule : ZeroIdRule) {N g : ℕ} (P : Program signature N g)
    (w : Wire N g) (S : NonemptyVecs N) (hS : wireGen rule P w = some S)
    (v : Fin N → ℝ) (hv : v ∈ S.val) (i : Fin N) : 0 ≤ v i := by
  induction P generalizing S v with
  | empty =>
    cases w with
    | input j =>
      rcases Option.some.inj hS with rfl
      rcases eq_or_ne i j with rfl | hij <;> simp [Finset.mem_singleton.mp hv, *]
    | gate j => exact j.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      exact ih w S (by simpa only [wireGen, Program.trace_gate_castSucc] using hS) v hv
    | last =>
      have hS' : genInterp rule N line.op (fun a => wireGen rule p (line.wires a)) = some S :=
        (congrFun (p.gateFunction_gate_last line _) (inputGen N)).symm.trans hS
      rcases line with ⟨op, wires⟩
      cases op with
      | const _ => exact (Finset.mem_singleton.mp (Option.some.inj hS' ▸ hv)).symm ▸ le_rfl
      | extId => simp [genInterp] at hS'
      | add =>
        obtain ⟨S₀, S₁, h0, h1, rfl⟩ := genInterp_add_eq_some_iff.mp hS'
        obtain ⟨⟨v₀, v₁⟩, hp, rfl⟩ := Finset.mem_image.mp hv
        exact add_nonneg (ih (wires 0) S₀ h0 v₀ (Finset.mem_product.mp hp).1)
          (ih (wires 1) S₁ h1 v₁ (Finset.mem_product.mp hp).2)
      | scale c hc =>
        rcases genInterp_scale_eq_some_iff.mp hS' with ⟨_, _, rfl⟩ | ⟨_, S₀, h0, rfl⟩
        · exact (Finset.mem_singleton.mp hv).symm ▸ le_rfl
        · obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
          exact mul_nonneg hc (ih (wires 0) S₀ h0 v₀ hv₀)
      | ext r =>
        obtain ⟨idx, Sidx, harg, hvidx, _⟩ := mem_of_genInterp_ext_eq_some hS' hv
        exact ih (wires idx) Sidx harg v hvidx

/-- Logical relation connecting a ray-evaluated wire `v : ℝ → Option ℝ` along direction `x` to its
syntactic recession generator set `g : Option (NonemptyVecs N)`: liveness matches for every scaling
factor `M`, and when `g = some S`, `v(M) / M → ext_{y ∈ S} ⟨y, x⟩` as `M → +∞`. -/
private def HasRecession (mode : ExtMode) {N : ℕ} (x : Fin N → ℝ)
    (v : ℝ → Option ℝ) (g : Option (NonemptyVecs N)) : Prop :=
  (∀ M : ℝ, (v M).isSome = g.isSome) ∧
  ∀ S : NonemptyVecs N, g = some S →
    Tendsto (fun M : ℝ => (v M).getD 0 / M) atTop
      (nhds (mode.evalFinset S.val S.property fun y => ∑ i : Fin N, y i * x i))

private theorem hasRecession_input (mode : ExtMode) {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    HasRecession mode x (fun M => some (M * x j)) (inputGen N j) := by
  refine ⟨fun _ => rfl, fun S hS => ?_⟩
  rcases Option.some.inj hS with rfl
  rw [ExtMode.evalFinset_singleton, show ∑ i, (Pi.single j (1 : ℝ) : Fin N → ℝ) i * x i = x j
    by simp [Pi.single_apply]]
  exact tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun M hM => by
    simp [mul_div_cancel_left₀ _ hM.ne']

/-- Tropical binary addition preserves `HasRecession`. -/
private theorem hasRecession_add (mode : ExtMode) (rule : ZeroIdRule) {N : ℕ} (x : Fin N → ℝ)
    {v : Fin 2 → ℝ → Option ℝ} {g : Fin 2 → Option (NonemptyVecs N)}
    (hv : ∀ a, HasRecession mode x (v a) (g a)) :
    HasRecession mode x (fun M => interpretation mode rule .add fun a => v a M)
      (genInterp rule N .add g) := by
  classical
  refine ⟨fun M => ?_, fun S hS => ?_⟩
  · have h0 := (hv 0).1 M
    have h1 := (hv 1).1 M
    simp only [interpretation, genInterp]
    cases h0v : v 0 M <;> cases h0g : g 0 <;> cases h1v : v 1 M <;> cases h1g : g 1 <;> simp_all
  · obtain ⟨S₀, S₁, h0, h1, rfl⟩ := genInterp_add_eq_some_iff.mp hS
    rw [ExtMode.evalFinset_image mode (S₀.property.product S₁.property),
      ExtMode.evalFinset_congr mode (S₀.property.product S₁.property)
        (g := fun q => (∑ i : Fin N, q.1 i * x i) + ∑ i : Fin N, q.2 i * x i)
        (fun q _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]),
      ExtMode.evalFinset_add mode S₀.property S₁.property
        (fun y => ∑ i : Fin N, y i * x i) (fun y => ∑ i : Fin N, y i * x i)]
    refine (((hv 0).2 S₀ h0).add ((hv 1).2 S₁ h1)).congr fun M => ?_
    have := (hv 0).1 M
    have := (hv 1).1 M
    cases h0v : v 0 M <;> cases h1v : v 1 M <;> simp_all [interpretation, add_div]

/-- Nonnegative scalar multiplication preserves `HasRecession`. -/
private theorem hasRecession_scale (mode : ExtMode) (rule : ZeroIdRule) {N : ℕ} (x : Fin N → ℝ)
    (c : ℝ) (hc : 0 ≤ c) {v : Fin 1 → ℝ → Option ℝ} {g : Fin 1 → Option (NonemptyVecs N)}
    (hv : HasRecession mode x (v 0) (g 0)) :
    HasRecession mode x (fun M => interpretation mode rule (.scale c hc) fun a => v a M)
      (genInterp rule N (.scale c hc) g) := by
  classical
  refine ⟨fun M => ?_, fun S hS => ?_⟩
  · have h0 := hv.1 M
    simp only [interpretation, genInterp, evalScale]
    cases h0v : v 0 M <;> cases h0g : g 0 <;> cases rule <;> by_cases hc0 : c = 0 <;> simp_all
  · rcases genInterp_scale_eq_some_iff.mp hS with ⟨rfl, hr, rfl⟩ | ⟨hcpos, S₀, h0, rfl⟩
    · simp only [ExtMode.evalFinset_singleton, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      refine tendsto_const_nhds.congr fun M => ?_
      have := hv.1 M
      cases h0v : v 0 M <;> cases h0g : g 0 <;> simp_all [interpretation, evalScale]
    · rw [ExtMode.evalFinset_image mode S₀.property,
        ExtMode.evalFinset_congr mode S₀.property
          (g := fun u => c * ∑ i : Fin N, u i * x i)
          (fun u _ => by simp only [mul_assoc, ← Finset.mul_sum]),
        ExtMode.evalFinset_mul_nonneg _ S₀.property _ hcpos.le]
      refine ((hv.2 S₀ h0).const_mul c).congr fun M => ?_
      have := hv.1 M
      cases h0v : v 0 M <;> simp_all [interpretation, evalScale, mul_div_assoc]

/-- Finite fan-in extremum gates preserve `HasRecession`. -/
private theorem hasRecession_ext (mode : ExtMode) (rule : ZeroIdRule) {N r : ℕ} (x : Fin N → ℝ)
    {v : Fin (r + 1) → ℝ → Option ℝ} {g : Fin (r + 1) → Option (NonemptyVecs N)}
    (hv : ∀ a, HasRecession mode x (v a) (g a)) :
    HasRecession mode x (fun M => interpretation mode rule (.ext r) fun a => v a M)
      (genInterp rule N (.ext r) g) := by
  have hfilt (M : ℝ) : (Finset.univ.filter fun i : Fin (r + 1) => (v i M).isSome) =
      Finset.univ.filter fun i : Fin (r + 1) => (g i).isSome :=
    Finset.filter_congr fun i _ => by simp [(hv i).1 M]
  refine ⟨fun M => ?_, fun S hS => ?_⟩
  · simp only [interpretation, genInterp, evalExt, hfilt M]
    split_ifs <;> rfl
  · simp only [genInterp] at hS
    split_ifs at hS with hne
    rcases Option.some.inj hS with rfl
    set live := Finset.univ.filter fun j : Fin (r + 1) => (g j).isSome
    let f : Fin (r + 1) → ℝ := fun i => match g i with
      | some Si => mode.evalFinset Si.val Si.property fun y => ∑ k, y k * x k
      | none => 0
    have hsome (i : Fin (r + 1)) (hi : i ∈ live) :=
      Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    rw [ExtMode.evalFinset_biUnion mode hne
      (fun i hi => match hsome i hi with | ⟨Si, hwi⟩ => by simpa only [hwi] using Si.property) _ _ f
      (fun i hi => match hsome i hi with | ⟨Si, hwi⟩ => by simp only [f, hwi])]
    have hli : ∀ i ∈ live, Tendsto (fun M => (v i M).getD 0 / M) atTop (nhds (f i)) :=
      fun i hi => match hsome i hi with | ⟨Si, hwi⟩ => by simpa only [f, hwi] using (hv i).2 Si hwi
    refine Tendsto.congr' (f₁ := fun M => mode.evalFinset live hne fun i => (v i M).getD 0 / M)
      ((eventually_gt_atTop (0 : ℝ)).mono fun M hM => by
        simp only [interpretation, evalExt, hfilt M, live, hne, ↓reduceDIte, Option.getD_some]
        exact mode.evalFinset_div_pos hne _ hM) ?_
    cases mode with
    | max => exact Tendsto.finset_sup'_nhds_apply hne hli
    | min => exact Tendsto.finset_inf'_nhds_apply hne hli

private theorem hasRecession_trace (mode : ExtMode) (rule : ZeroIdRule) {N g : ℕ}
    (P : Program signature N g) (w : Wire N g) (x : Fin N → ℝ) :
    HasRecession mode x
      (fun M => P.trace (interpretation mode rule) (fun i => some (M * x i)) w)
      (wireGen rule P w) := by
  induction P with
  | empty =>
    cases w with
    | input j => exact hasRecession_input mode x j
    | gate j => exact j.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w => simpa only [wireGen, Program.trace_gate_castSucc] using ih w
    | last =>
      rcases line with ⟨op, wires⟩
      simp only [wireGen, Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
      cases op with
      | const c =>
        refine ⟨fun _ => rfl, fun S hS => ?_⟩
        rcases Option.some.inj hS with rfl
        simpa only [interpretation, Option.getD_some, ExtMode.evalFinset_singleton,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, div_eq_mul_inv, mul_zero] using
          (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
      | extId => exact ⟨fun _ => rfl, fun _ h => by simp [genInterp] at h⟩
      | add => exact hasRecession_add mode rule x fun a => ih (wires a)
      | scale c hc => exact hasRecession_scale mode rule x c hc (ih (wires 0))
      | ext r => exact hasRecession_ext mode rule x fun a => ih (wires a)

/-- Joint pruning and recession limit theorem ([HertrichStargalla2026]):
1. A wire evaluates to `some _` iff its syntactic generator set `wireGen` is `some _`.
2. For every live wire with `wireGen = some S` and every input `x : Fin N → ℝ`,
   `f_w(M · x) / M → ext_{y ∈ S} ⟨y, x⟩` as `M → +∞`. -/
theorem trace_recession_tendsto (mode : ExtMode) (rule : ZeroIdRule) {N g : ℕ}
    (P : Program signature N g) (w : Wire N g) :
    (∀ x : Fin N → ℝ,
      (P.trace (interpretation mode rule) (fun i => some (x i)) w).isSome =
        (wireGen rule P w).isSome) ∧
    (∀ (S : NonemptyVecs N), wireGen rule P w = some S →
      ∀ x : Fin N → ℝ,
        Tendsto
          (fun M : ℝ =>
            (P.trace (interpretation mode rule) (fun i => some (M * x i)) w).getD 0 / M)
          atTop
          (nhds (mode.evalFinset S.val S.property fun y => ∑ i : Fin N, y i * x i))) :=
  ⟨fun x => by simpa only [one_mul] using (hasRecession_trace mode rule P w x).1 1,
    fun S hS x => (hasRecession_trace mode rule P w x).2 S hS⟩

/-- **Recession Homogenization ([HertrichStargalla2026]):**
If `C` approximates a positively homogeneous function `target` on `ℝ_{≥ 0}^N` up to raywise
sublinear error, then the output wire has a nonempty finite generator set `S_out ⊆ ℝ_{≥ 0}^N`
computing `target` **exactly** on all `x ≥ 0`. -/
theorem recession_eq_target {mode : ExtMode} {rule : ZeroIdRule} {N : ℕ}
    {C : Circuit signature N 1} {target : (Fin N → ℝ) → ℝ}
    (hhom : ∀ M : ℝ, 0 < M → ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
      target (fun i => M * x i) = M * target x)
    (hfin : ∀ x ∈ Tropical.nonnegCone N, (evalCircuit mode rule C x).isSome)
    (happrox : Tropical.ApproxRaywise (Tropical.nonnegCone N)
      (fun x => (evalCircuit mode rule C x).getD 0) target) :
    ∃ S : NonemptyVecs N, wireGen rule C.program (C.outputs 0) = some S ∧
      ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
        mode.evalFinset S.val S.property (fun y => ∑ i : Fin N, y i * x i) = target x := by
  have ⟨his, htend⟩ := trace_recession_tendsto mode rule C.program (C.outputs 0)
  obtain ⟨S, hgen⟩ := Option.isSome_iff_exists.mp <|
    (his 0).symm.trans (hfin 0 fun _ => le_refl 0)
  exact ⟨S, hgen, happrox.eq_of_tendsto (fun x hx M hM => hhom M hM x hx)
    fun x _ => htend S hgen x⟩

/-! ### Support and generic `ℓ₀`-support balanced `+`-gate descent -/

/-- The finite support `{i : Fin N | v i ≠ 0}` of a real vector `v : Fin N → ℝ`. -/
@[expose] noncomputable def vecSupport {N : ℕ} (v : Fin N → ℝ) : Finset (Fin N) :=
  letI := Classical.decEq ℝ
  Finset.univ.filter fun i => v i ≠ 0

theorem mem_vecSupport_iff {N : ℕ} {v : Fin N → ℝ} {i : Fin N} :
    i ∈ vecSupport v ↔ v i ≠ 0 := by
  classical
  simp [vecSupport]

theorem vecSupport_zero {N : ℕ} : vecSupport (0 : Fin N → ℝ) = ∅ := by
  ext i
  simp [mem_vecSupport_iff]

theorem vecSupport_single_one {N : ℕ} (j : Fin N) :
    vecSupport (Pi.single j (1 : ℝ) : Fin N → ℝ) = {j} := by
  ext i
  rcases eq_or_ne i j with rfl | hij <;> simp [mem_vecSupport_iff, *]

theorem vecSupport_smul_ne_zero {N : ℕ} {c : ℝ} (hc : c ≠ 0) (v : Fin N → ℝ) :
    vecSupport (fun i => c * v i) = vecSupport v := by
  ext i
  simp [mem_vecSupport_iff, hc]

theorem vecSupport_add_subset {N : ℕ} (u v : Fin N → ℝ) :
    vecSupport (u + v) ⊆ vecSupport u ∪ vecSupport v := by
  intro i hi
  simp only [mem_vecSupport_iff, Pi.add_apply, Finset.mem_union] at hi ⊢
  exact not_and_or.mp fun ⟨h1, h2⟩ => hi (by simp [h1, h2])

/-- Output of the `ℓ₀`-support balanced descent ([HertrichStargalla2026]) for a vector `v₀` of
support size `k` in a program `P` with output generator set `S_out`. -/
structure BalancedAssignment (rule : ZeroIdRule) {N g : ℕ} (P : Program signature N g)
    (S_out : NonemptyVecs N) (v₀ : Fin N → ℝ) (k : ℕ) where
  /-- Index of the assigned binary addition gate. -/
  gate : Fin g
  /-- `gate` is a binary addition gate. -/
  gate_mem : gate ∈ addGateSet P
  /-- Generator set at `gate`. -/
  gateGen : NonemptyVecs N
  /-- `gateGen` matches `wireGen` at `gate`. -/
  gateGen_eq : wireGen rule P (.gate gate) = some gateGen
  /-- Positive accumulated cross-path scalar multiplier `Λ > 0`. -/
  lam : ℝ
  /-- Positivity of `lam`. -/
  lam_pos : 0 < lam
  /-- Generator vector `a ∈ S_{gate}`. -/
  vec : Fin N → ℝ
  /-- Membership `vec ∈ gateGen`. -/
  vec_mem : vec ∈ gateGen.val
  /-- Nonnegative complementary vector `w ∈ ℝ_{≥ 0}^N`. -/
  rem : Fin N → ℝ
  /-- Nonnegativity of `rem`. -/
  rem_nonneg : ∀ i, 0 ≤ rem i
  /-- Exact decomposition `lam * vec + rem = v₀`. -/
  decomp : ∀ i, lam * vec i + rem i = v₀ i
  /-- Lower support balance `k / 3 < |supp(vec)|`. -/
  supp_gt : k < 3 * (vecSupport vec).card
  /-- Upper support balance `|supp(vec)| ≤ 2k / 3`. -/
  supp_le : 3 * (vecSupport vec).card ≤ 2 * k
  /-- Substitution closure into the output generator set. -/
  closed : ∀ a ∈ gateGen.val, (fun i => lam * a i + rem i) ∈ S_out.val

private def BalancedAssignment.liftGate {rule : ZeroIdRule} {N g : ℕ}
    {p : Program signature N g} {line : Line signature N g}
    {S_out : NonemptyVecs N} {v₀ : Fin N → ℝ} {k : ℕ}
    (B : BalancedAssignment rule p S_out v₀ k) :
    BalancedAssignment rule (p.gate line) S_out v₀ k where
  gate := B.gate.castSucc
  gate_mem := (mem_addGateSet_iff _ _).mpr <| by
    simpa [Program.lines] using (mem_addGateSet_iff p B.gate).mp B.gate_mem
  gateGen := B.gateGen
  gateGen_eq := by
    simpa only [wireGen, Program.trace, Wire.elim_gate, Program.eval_gate_castSucc] using
      B.gateGen_eq
  lam := B.lam
  lam_pos := B.lam_pos
  vec := B.vec
  vec_mem := B.vec_mem
  rem := B.rem
  rem_nonneg := B.rem_nonneg
  decomp := B.decomp
  supp_gt := B.supp_gt
  supp_le := B.supp_le
  closed := B.closed

/-- Phase 1 + Phase 2 unified induction on `P`: given any invariant tuple with
`k < 3 * |supp(v)|` (and `3 ≤ k`), descend to a binary addition gate with
`k < 3 * |supp(a)| ≤ 2 * k`. -/
private theorem descent_aux {rule : ZeroIdRule} {N g : ℕ} (P : Program signature N g)
    {S_out : NonemptyVecs N} {v₀ : Fin N → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (w : Wire N g) (S : NonemptyVecs N) (hS : wireGen rule P w = some S)
    (v : Fin N → ℝ) (hv : v ∈ S.val)
    (lam : ℝ) (hlam : 0 < lam)
    (rem : Fin N → ℝ) (hrem : ∀ i, 0 ≤ rem i)
    (hdec : ∀ i, lam * v i + rem i = v₀ i)
    (hgt : k < 3 * (vecSupport v).card)
    (hclosed : ∀ a ∈ S.val, (fun i => lam * a i + rem i) ∈ S_out.val) :
    Nonempty (BalancedAssignment rule P S_out v₀ k) := by
  induction P generalizing S v lam rem with
  | empty => cases w with
    | input j =>
      rcases Option.some.inj hS with rfl
      rw [Finset.mem_singleton.mp hv, vecSupport_single_one, Finset.card_singleton] at hgt
      omega
    | gate j => exact j.elim0
  | gate p line ih =>
    rcases line with ⟨op, wires⟩
    induction w using Wire.lastCases with
    | castSucc w =>
      exact (ih w S (by simpa only [wireGen, Program.trace_gate_castSucc] using hS)
        v hv lam hlam rem hrem hdec hgt hclosed).map BalancedAssignment.liftGate
    | last =>
      have hlast' : genInterp rule N op (fun a => wireGen rule p (wires a)) = some S :=
        (congrFun (p.gateFunction_gate_last ⟨op, wires⟩ _) (inputGen N)).symm.trans hS
      cases op with
      | const _ =>
        simp [Finset.mem_singleton.mp (Option.some.inj hlast' ▸ hv), vecSupport_zero] at hgt
      | extId => simp [genInterp] at hlast'
      | scale c hc =>
        rcases genInterp_scale_eq_some_iff.mp hlast' with ⟨_, _, rfl⟩ | ⟨hcpos, S₀, h0, rfl⟩
        · simp [Finset.mem_singleton.mp hv, vecSupport_zero] at hgt
        · obtain ⟨v₀', hv₀', rfl⟩ := Finset.mem_image.mp hv
          exact (ih (wires 0) S₀ h0 v₀' hv₀' (lam * c) (mul_pos hlam hcpos) rem hrem
            (fun i => (mul_assoc lam c (v₀' i)).symm ▸ hdec i)
            (vecSupport_smul_ne_zero hcpos.ne' v₀' ▸ hgt)
            fun a ha => by simpa only [mul_assoc] using hclosed _ (mem_image_of_mem _ ha)).map
              BalancedAssignment.liftGate
      | ext r =>
        obtain ⟨idx, Sidx, harg, hvidx, hsub⟩ := mem_of_genInterp_ext_eq_some hlast' hv
        exact (ih (wires idx) Sidx harg v hvidx lam hlam rem hrem hdec hgt
          fun a ha => hclosed a (hsub ha)).map BalancedAssignment.liftGate
      | add =>
        by_cases hbal : 3 * (vecSupport v).card ≤ 2 * k
        · exact ⟨⟨Fin.last _, (mem_addGateSet_iff _ _).mpr (by simp [Program.lines]), S, hS,
            lam, hlam, v, hv, rem, hrem, hdec, hgt, hbal, hclosed⟩⟩
        · classical
          obtain ⟨S₀, S₁, h0, h1, rfl⟩ := genInterp_add_eq_some_iff.mp hlast'
          obtain ⟨⟨u, u'⟩, hmem, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hu, hu'⟩ := Finset.mem_product.mp hmem
          dsimp only at hdec hgt hbal hu hu'
          have hsub := (card_le_card (vecSupport_add_subset u u')).trans (card_union_le _ _)
          have hrew (x y z : ℝ) : lam * x + (z + lam * y) = lam * (x + y) + z := by ring
          have step {w' T a b} (hw : wireGen rule p w' = some T) (ha : a ∈ T.val)
              (hb : ∀ i, 0 ≤ b i) (hsum : a + b = u + u') (hgt' : k < 3 * (vecSupport a).card)
              (hpair : ∀ c ∈ T.val, c + b ∈ (S₀.val ×ˢ S₁.val).image fun q => q.1 + q.2) :
              Nonempty (BalancedAssignment rule (p.gate ⟨.add, wires⟩) S_out v₀ k) :=
            (ih w' T hw a ha lam hlam (fun i => rem i + lam * b i)
              (fun i => add_nonneg (hrem i) (mul_nonneg hlam.le (hb i)))
              (fun i => (hrew (a i) (b i) (rem i)).trans
                ((congrArg (fun t => lam * t + rem i) (congrFun hsum i)).trans (hdec i)))
              hgt' fun c hc => (funext fun i => hrew (c i) (b i) (rem i)).symm ▸
                hclosed _ (hpair c hc)).map BalancedAssignment.liftGate
          exact if hcmp : (vecSupport u').card ≤ (vecSupport u).card then
            step h0 hu (wireGen_nonneg rule p (wires 1) S₁ h1 u' hu') rfl (by omega)
              fun c hc => Finset.mem_image.mpr ⟨(c, u'), Finset.mk_mem_product hc hu', rfl⟩
          else step h1 hu' (wireGen_nonneg rule p (wires 0) S₀ h0 u hu) (add_comm _ _) (by omega)
              fun c hc => Finset.mem_image.mpr ⟨(u, c), Finset.mk_mem_product hu hc, add_comm _ _⟩

/-- **`ℓ₀`-Support Balanced `+`-Gate Assignment ([HertrichStargalla2026]):**
Given any generator vector `v₀ ∈ S_out` of support cardinality `k ≥ 3`, there exists a binary
addition gate assignment `B` with `lam > 0`, `lam * vec + rem = v₀`,
`k < 3 * |supp(vec)| ≤ 2 * k`, and `∀ a ∈ S_{gate}, lam * a + rem ∈ S_out`. -/
theorem exists_balancedAddGate {rule : ZeroIdRule} {N g : ℕ}
    (P : Program signature N g) (out : Wire N g)
    {S_out : NonemptyVecs N} (hout : wireGen rule P out = some S_out)
    {v₀ : Fin N → ℝ} (hv₀ : v₀ ∈ S_out.val)
    {k : ℕ} (hk : 3 ≤ k) (hsupp : (vecSupport v₀).card = k) :
    Nonempty (BalancedAssignment rule P S_out v₀ k) :=
  descent_aux P hk out S_out hout v₀ hv₀ 1 zero_lt_one 0 (fun _ => le_refl 0)
    (fun i => by simp) (by omega)
    (fun a ha => by simpa only [one_mul, Pi.zero_apply, add_zero] using ha)

end Cslib.Circuits.ScalarTropical
