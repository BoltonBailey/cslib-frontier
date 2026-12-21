/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Fusion.DeMorgan
public import CslibFrontier.Logics.Propositional.CliqueColoring
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Computability.Circuit.Fusion.Encoding
import CslibFrontier.Computability.Circuit.Fusion.Pullback

/-!
# Proof-Complexity Fusion: Resolution Pair-Cover Interpolation and `MonRealDAG` Sublevel Fusion

Bridges the semifilter pair-cover framework (`Cslib.Circuits.Fusion`; [Wigderson1993],
[CavalarOliveira2025]) with propositional feasible interpolation
(`Cslib.Logic.PL.CNF.IsInterpolant`, Resolution `CNF.IsProof`, `IsSemanticRefutation`;
[Krajicek1997], [Pudlak1997]) and polymorphic monotone ordered-value circuits
(`Cslib.Logic.PL.CuttingPlanes.MonRealDAG`; [Pudlak1997], [Rosenbloom1997]):

1. **Promise pullback semifilter fusion (`sepTarget`, `sepSources`,
   `PairCover.ofSeparatingMonotoneCircuit`, `pairCoverComplexity_sep_le_binaryCost`):** restricts
   the carrier to the promise union `↥(U_yes ∪ V_no)` without introducing parallel cover types. Any
   monotone circuit separating `U_yes` from `V_no` over supplied Boolean `sources` yields a
   `PairCover` of exact length `c.program.cost Monotone.andCost`; any separating De Morgan circuit
   bounds literal `pairCoverComplexity` by `c.program.cost Boolean.binaryCost`. Conversely, an
   unrestricted `PairCover` compiles via `PairCover.toCircuit` to a separating monotone circuit
   when `Disjoint U_yes V_no`.
2. **Factor-1 Resolution-to-Fusion interpolation
   (`CNF.IsProof.exists_monotone_pairCover_of_positive`,
   `CNF.IsProof.exists_monotone_pairCover_of_negative`, `CNF.IsProof.exists_literal_pairCover`):**
   because `Monotone.andCost` charges `0` for constants, OR gates, and supplied literals
   `Boolean.AltFormula.literals`, the conjunctive multiplexer identity
   `(!xᵢ && f₁) || (xᵢ && f₂) = (!xᵢ || f₂) && (xᵢ || f₁)` compiles every Resolution line using at
   most `1` AND gate (`0` for axioms and `A`-private resolutions, `1` for shared or `B`-private
   resolutions), improving the `2 * ls.length` monotone and `4 * ls.length` De Morgan size bounds to
   factor `1` (`cover.pairs.length ≤ ls.length`).
3. **`MonRealDAG` ordered-value sublevel fusion (`monRealSublevelPred`,
   `MonRealDAG.exists_bin_not_preservesPair`, `MonRealDAG.exists_pairCover_of_image_card_le`):**
   over any `[Preorder Val]`, constants, monotone variables, and arbitrary monotone unary gates
   (including Chvátal–Gomory division) preserve the sublevel candidate invariant
   `w.filter {x | Φ u ≤ Φ x}` at `0` cost, forcing every semifilter witness to fail `PreservesPair`
   at some `.bin` gate. When every wire takes at most `L` values on `U_yes`, this collapses to a
   static Boolean `PairCover` of length at most `D.binCount * L ^ 2`.
4. **Necessity of wire-range bounds (`rosenbloomSliceDAG`,
   `exists_monotone_slice_monRealDAG_linear_and_lt_pairCoverComplexity`):** Rosenbloom's
   [Rosenbloom1997] explicit `(2 * n - 1)`-binary-gate `MonRealDAG n ℤ` computes every monotone
   slice function, whereas `Cslib.Circuits.Fusion.card_small_covers_le` [CavalarOliveira2025] forces
   literal `pairCoverComplexity > t` whenever `(2 * t + 1) * (2 * n + t + 1) < n.choose (n / 2)`
   (already `29 > 27` at `n = 14`, and `Ω(2^(n/2) / √n)` asymptotically).

## Main definitions

* `Cslib.Circuits.Fusion.sepTarget`, `Cslib.Circuits.Fusion.sepSources`: promise-union target and
  source sets for separating `U_yes` from `V_no`.
* `Cslib.Circuits.Fusion.PairCover.ofSeparatingMonotoneCircuit`: exact-AND-cost pullback cover from
  a separating monotone circuit.
* `Cslib.Logic.PL.CNF.sharedProj`: projection of shared assignments extendible to a model of `A`.
* `Cslib.Logic.PL.CuttingPlanes.monRealSublevelPred`: ordered-value sublevel candidate invariant.
* `Cslib.Logic.PL.CuttingPlanes.rosenbloomSliceDAG`: explicit `(2 * n - 1)`-binary-gate integer
  `MonRealDAG` computing an arbitrary slice function.

## Main results

* `Cslib.Circuits.Fusion.PairCover.length_ofSeparatingMonotoneCircuit`,
  `Cslib.Circuits.Fusion.pairCoverComplexity_sep_le_andCost`,
  `Cslib.Circuits.Fusion.pairCoverComplexity_sep_le_binaryCost`,
  `Cslib.Circuits.Fusion.PairCover.separates_toCircuit`: two-way promise pullback fusion bounds.
* `Cslib.Logic.PL.CNF.isInterpolant_iff_sharedProj`: equivalence between `CNF.IsInterpolant` and
  separating `CNF.sharedProj` projections.
* `Cslib.Logic.PL.CNF.IsProof.exists_monotone_andCost_interpolant_of_positive`,
  `Cslib.Logic.PL.CNF.IsProof.exists_monotone_andCost_interpolant_of_negative`,
  `Cslib.Logic.PL.CNF.IsProof.exists_literal_andCost_interpolant`: factor-1 AND-cost monotone and
  literal Resolution interpolation.
* `Cslib.Logic.PL.CNF.IsProof.exists_monotone_pairCover_of_positive`,
  `Cslib.Logic.PL.CNF.IsProof.exists_monotone_pairCover_of_negative`,
  `Cslib.Logic.PL.CNF.IsProof.exists_literal_pairCover`,
  `Cslib.Logic.PL.CNF.RefutableInSize.pairCoverComplexity_cliqueColoring_le`: factor-1 Resolution
  to Fusion `PairCover` theorems.
* `Cslib.Logic.PL.IsSemanticRefutation.pairCoverComplexity_le`,
  `Cslib.Logic.PL.IsSemanticRefutation.monotone_pairCoverComplexity_le`: semantic-refutation
  bridges into Fusion `pairCoverComplexity`.
* `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.exists_bin_not_preservesPair`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.exists_pairCover_of_image_card_le`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.pairCoverComplexity_le_of_image_card_le`: ordered-value
  sublevel fusion and bounded-range `L ^ 2` static `PairCover` collapse.
* `Cslib.Logic.PL.CuttingPlanes.rosenbloomSliceDAG_binCount`,
  `Cslib.Logic.PL.CuttingPlanes.rosenbloomSliceDAG_eval`,
  `Cslib.Logic.PL.CuttingPlanes.exists_monotone_slice_monRealDAG_linear_and_lt_pairCoverComplexity`:
  unconditional exponential separation showing wire-range bounds are necessary.

## References

* [B. P. Cavalar and I. C. Oliveira, *Boolean Circuit Complexity and Two-Dimensional Cover
  Problems*][CavalarOliveira2025]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *On the method of approximations*][Razborov1989]
* [A. Rosenbloom, *Monotone real circuits are more powerful than monotone boolean
  circuits*][Rosenbloom1997]
* [A. Wigderson, *The Fusion Method for Lower Bounds in Circuit Complexity*][Wigderson1993]
-/

public section

/-! ### Part 1: Promise Pullback Semifilter Fusion -/

namespace Cslib.Circuits.Fusion

/-- Positive promise slice inside the promise union `↥(U_yes ∪ V_no)`. -/
abbrev sepTarget {V : Type*} (U_yes V_no : Set V) : Set ↥(U_yes ∪ V_no) :=
  {x | x.val ∈ U_yes}

/-- Supplied Boolean source sets restricted to the promise union `↥(U_yes ∪ V_no)`. -/
abbrev sepSources {V : Type*} {k : ℕ} (U_yes V_no : Set V)
    (sources : V → Fin k → Bool) : Fin k → Set ↥(U_yes ∪ V_no) :=
  fun i => {x | sources x.val i = true}

/-- Pull a monotone circuit separating `U_yes` from `V_no` back to an exact-AND-cost `PairCover`
over the promise union `↥(U_yes ∪ V_no)`. Existence of a separator implies disjointness, so no
separate `Disjoint U_yes V_no` hypothesis is required. -/
def PairCover.ofSeparatingMonotoneCircuit {V : Type*} {k : ℕ}
    (U_yes V_no : Set V) (sources : V → Fin k → Bool)
    (admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop := fun _ => True)
    (c : Circuit Monotone.signature k 1)
    (hU : ∀ u ∈ U_yes, c.eval Monotone.interpretation (sources u) 0 = true)
    (hV : ∀ v ∈ V_no, c.eval Monotone.interpretation (sources v) 0 = false) :
    PairCover (sepTarget U_yes V_no) (sepSources U_yes V_no sources) admissible :=
  PairCover.ofCircuitPullback c
    (fun i => {x : V | sources x i = true})
    0
    (congrFun
      ((Monotone.eval_setOf_iff_computesFrom c sources
        (fun x => c.eval Monotone.interpretation (sources x))).mpr (fun _ => rfl))
      0)
    (fun x => x.val.val)
    (fun w => ⟨w.point.val.val, hU w.point.val.val w.point.property⟩)
    (fun w i hi => w.above i hi)
    (fun x hx => by
      have hv : x.val.val ∈ V_no := x.val.property.resolve_left x.property
      have hfalse : c.eval Monotone.interpretation (sources x.val.val) 0 = false := hV _ hv
      have htrue : c.eval Monotone.interpretation (sources x.val.val) 0 = true := hx
      exact Bool.noConfusion (htrue.symm.trans hfalse))

/-- Pulling back a separating monotone circuit preserves its exact AND-gate count. -/
@[simp] theorem PairCover.length_ofSeparatingMonotoneCircuit {V : Type*} {k : ℕ}
    (U_yes V_no : Set V) (sources : V → Fin k → Bool)
    (admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop)
    (c : Circuit Monotone.signature k 1)
    (hU : ∀ u ∈ U_yes, c.eval Monotone.interpretation (sources u) 0 = true)
    (hV : ∀ v ∈ V_no, c.eval Monotone.interpretation (sources v) 0 = false) :
    (PairCover.ofSeparatingMonotoneCircuit U_yes V_no sources admissible c hU hV).pairs.length =
      c.program.cost Monotone.andCost :=
  PairCover.length_ofCircuitPullback c _ 0 _ _ _ _ _

/-- Any monotone circuit over `sources` separating `U_yes` from `V_no` pays at least
`pairCoverComplexity` in AND gates. -/
theorem pairCoverComplexity_sep_le_andCost {V : Type*} {k : ℕ}
    (U_yes V_no : Set V) (sources : V → Fin k → Bool)
    (admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop := fun _ => True)
    (c : Circuit Monotone.signature k 1)
    (hU : ∀ u ∈ U_yes, c.eval Monotone.interpretation (sources u) 0 = true)
    (hV : ∀ v ∈ V_no, c.eval Monotone.interpretation (sources v) 0 = false) :
    pairCoverComplexity (sepTarget U_yes V_no) (sepSources U_yes V_no sources) admissible ≤
      (c.program.cost Monotone.andCost : ℕ) := by
  simpa only [PairCover.length_ofSeparatingMonotoneCircuit] using pairCoverComplexity_le
    (PairCover.ofSeparatingMonotoneCircuit U_yes V_no sources admissible c hU hV)

/-- Any De Morgan circuit separating `U_yes` from `V_no` pays at least literal
`pairCoverComplexity` in binary gates (and hence in total size). -/
theorem pairCoverComplexity_sep_le_binaryCost {n : ℕ}
    (U_yes V_no : Set (BitString n))
    (admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop := fun _ => True)
    (c : Circuit Boolean.signature n 1)
    (hU : ∀ u ∈ U_yes, c.eval Boolean.interpretation u 0 = true)
    (hV : ∀ v ∈ V_no, c.eval Boolean.interpretation v 0 = false) :
    pairCoverComplexity (sepTarget U_yes V_no)
      (sepSources U_yes V_no Boolean.AltFormula.literals) admissible ≤
      (c.program.cost Boolean.binaryCost : ℕ) := by
  simpa only [Circuit.cost_program_comp, Monotone.cost_literalsRailCircuit, zero_add,
    Monotone.cost_dualRail] using pairCoverComplexity_sep_le_andCost U_yes V_no
    Boolean.AltFormula.literals admissible
    ((Monotone.dualRail c).comp (Monotone.literalsRailCircuit n))
    (fun u hu => by
      simp [Circuit.eval_comp, Monotone.eval_literalsRailCircuit, Monotone.eval_dualRail, hU u hu])
    (fun v hv => by
      simp [Circuit.eval_comp, Monotone.eval_literalsRailCircuit, Monotone.eval_dualRail, hV v hv])

/-- Converse completeness for promise pair covers: when `U_yes` and `V_no` are disjoint, any
unrestricted `PairCover` on `(sepTarget U_yes V_no, sepSources U_yes V_no sources)` compiles via
`PairCover.toCircuit` to a monotone circuit over `sources` separating `U_yes` from `V_no` with
AND cost `cover.pairs.length ^ 2`. -/
theorem PairCover.separates_toCircuit {V : Type*} {k : ℕ}
    {U_yes V_no : Set V} {sources : V → Fin k → Bool}
    (hdisj : Disjoint U_yes V_no)
    (cover : PairCover (sepTarget U_yes V_no) (sepSources U_yes V_no sources)) :
    (∀ u ∈ U_yes, cover.toCircuit.eval Monotone.interpretation (sources u) 0 = true) ∧
      (∀ v ∈ V_no, cover.toCircuit.eval Monotone.interpretation (sources v) 0 = false) := by
  have heval (x : ↥(U_yes ∪ V_no)) :
      cover.toCircuit.eval Monotone.interpretation (sources x.val) 0 =
        (sepTarget U_yes V_no).boolIndicator x := by
    simpa only [show (fun i => (sepSources U_yes V_no sources i).boolIndicator x) = sources x.val
      from funext fun i => Bool.eq_iff_iff.2 (Set.mem_iff_boolIndicator _ _).symm] using
      congrFun (((Monotone.eval_set_iff_computesFrom cover.toCircuit (sepSources U_yes V_no sources)
        (fun _ => sepTarget U_yes V_no)).mp cover.eval_toCircuit) x) 0
  exact ⟨fun u hu => (heval ⟨u, Or.inl hu⟩).trans ((Set.mem_iff_boolIndicator _ _).1 hu),
    fun v hv => (heval ⟨v, Or.inr hv⟩).trans (Bool.eq_false_iff.2 fun ht =>
      Set.disjoint_right.1 hdisj hv ((Set.mem_iff_boolIndicator _ _).2 ht))⟩

end Cslib.Circuits.Fusion

/-! ### Part 2: Factor-1 Resolution-to-Fusion Interpolation -/

namespace Cslib.Logic.PL

open Cslib.Circuits

/-- Projection of shared assignments extendible to a satisfying assignment of `A`. -/
@[expose] def CNF.sharedProj {X Y : Type*} (A : CNF (X ⊕ Y)) : Set (X → Bool) :=
  {a | ∃ y, A.eval (Sum.elim a y) = true}

/-- `A.IsInterpolant B f` is equivalent to separating `A.sharedProj` from `B.sharedProj`. -/
theorem CNF.isInterpolant_iff_sharedProj {X Y Z : Type*}
    {A : CNF (X ⊕ Y)} {B : CNF (X ⊕ Z)} {f : (X → Bool) → Bool} :
    A.IsInterpolant B f ↔
      (∀ u ∈ A.sharedProj, f u = true) ∧ (∀ v ∈ B.sharedProj, f v = false) :=
  ⟨fun ⟨hA, hB⟩ => ⟨fun u ⟨y, hy⟩ => hA u y hy, fun v ⟨z, hz⟩ => hB v z hz⟩,
   fun ⟨hA, hB⟩ => ⟨fun u y hy => hA u ⟨y, hy⟩, fun v z hz => hB v ⟨z, hz⟩⟩⟩

section ResolutionAndCost

/-- Conjunctive multiplexer identity: `(!x && f₁) || (x && f₂) = (!x || f₂) && (x || f₁)`.
In Wigderson's Fusion basis [Wigderson1993] where OR gates and input literals cost `0`, the
right-hand side uses exactly `1` AND gate. -/
private theorem mux_eq_and_or (x f₁ f₂ : Bool) :
    ((!x && f₁) || (x && f₂)) = ((!x || f₂) && (x || f₁)) := by
  cases x <;> cases f₁ <;> cases f₂ <;> rfl

private theorem isProof_exists_monotone_andCost_circuit {n k : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    (sources : BitString n → Fin k → Bool)
    (Inv : Clause (Fin n ⊕ (Y ⊕ Z)) → (BitString n → Bool) → Prop)
    (hA : ∀ d ∈ A, Inv (d.relabel (Sum.map id Sum.inl)) (fun _ => false))
    (hB : ∀ d ∈ B, Inv (d.relabel (Sum.map id Sum.inr)) (fun _ => true))
    (hOr : ∀ {c₁ c₂ f₁ f₂} (j : Y), Inv c₁ f₁ → Inv c₂ f₂ →
      Inv (c₁.resolvent c₂ (.inr (.inl j))) (fun a => f₁ a || f₂ a))
    (hAnd : ∀ {c₁ c₂ f₁ f₂} (m : Z), Inv c₁ f₁ → Inv c₂ f₂ →
      Inv (c₁.resolvent c₂ (.inr (.inr m))) (fun a => f₁ a && f₂ a))
    (hShared : ∀ {g : ℕ} {c₁ c₂ : Clause (Fin n ⊕ (Y ⊕ Z))}
      (p : Program Monotone.signature k g) (i : Fin n) (w₁ w₂ : Wire k g),
      Inv c₁ (fun a => p.trace Monotone.interpretation (sources a) w₁) →
      Inv c₂ (fun a => p.trace Monotone.interpretation (sources a) w₂) →
      ∃ (g' : ℕ) (p' : Program Monotone.signature k g') (w : Wire k g'),
        p'.cost Monotone.andCost ≤ p.cost Monotone.andCost + 1 ∧
        (∀ c (u : Wire k g),
          Inv c (fun a => p.trace Monotone.interpretation (sources a) u) →
          ∃ u' : Wire k g',
            Inv c (fun a => p'.trace Monotone.interpretation (sources a) u')) ∧
        Inv (c₁.resolvent c₂ (.inl i))
          (fun a => p'.trace Monotone.interpretation (sources a) w))
    (hEmpty : ∀ {f}, Inv [] f → A.IsInterpolant B f)
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))} (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls) :
    ∃ C : Circuit Monotone.signature k 1,
      C.program.cost Monotone.andCost ≤ ls.length ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation (sources a) 0 := by
  let P (ls' : List _) := ∃ (g : ℕ) (p : Program Monotone.signature k g),
    p.cost Monotone.andCost ≤ ls'.length ∧
    ∀ c ∈ ls', ∃ w : Wire k g, Inv c (fun a => p.trace Monotone.interpretation (sources a) w)
  have hgate {g ls' c} {p : Program Monotone.signature k g} (line : Line Monotone.signature k g)
      (hadd : Monotone.andCost line.op ≤ 1) (hcost : p.cost Monotone.andCost ≤ ls'.length)
      (hinv : ∀ e ∈ ls', ∃ w : Wire k g,
        Inv e (fun a => p.trace Monotone.interpretation (sources a) w))
      (hc : Inv c fun a => Monotone.interpretation line.op fun i =>
        p.trace Monotone.interpretation (sources a) (line.wires i)) : P (c :: ls') :=
    ⟨g + 1, p.gate line, by simp only [Program.cost_gate, List.length_cons]; omega,
      List.forall_mem_cons.2 ⟨⟨.gate (Fin.last g),
          (funext fun _ => Program.trace_gate_last _ _ _ _).symm ▸ hc⟩, fun e hm =>
        let ⟨w, hw⟩ := hinv e hm
        ⟨w.castSucc, by simpa only [Program.trace_gate_castSucc] using hw⟩⟩⟩
  have hprog : P ls := by
    clear hnil
    induction h with
    | nil => exact ⟨0, Program.empty, by simp, by simp⟩
    | @mem _ _ _ hc ih =>
      obtain ⟨g, p, hcost, hinv⟩ := ih
      rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exacts [hgate ⟨.const false, Fin.elim0⟩ (by simp) hcost hinv (hA d hd),
        hgate ⟨.const true, Fin.elim0⟩ (by simp) hcost hinv (hB d hd)]
    | @resolvent _ c₁ c₂ v _ h₁ h₂ _ _ ih =>
      obtain ⟨g, p, hcost, hinv⟩ := ih
      obtain ⟨w₁, hw₁⟩ := hinv c₁ h₁
      obtain ⟨w₂, hw₂⟩ := hinv c₂ h₂
      rcases v with i | j | m
      · obtain ⟨g', p', w, hcost', hpres, hw⟩ := hShared p i w₁ w₂ hw₁ hw₂
        exact ⟨g', p', by simp only [List.length_cons]; omega,
          List.forall_mem_cons.2 ⟨⟨w, hw⟩, fun c hm => let ⟨u, hu⟩ := hinv c hm; hpres c u hu⟩⟩
      · exact hgate ⟨.or, ![w₁, w₂]⟩ (by simp) hcost hinv (hOr j hw₁ hw₂)
      · exact hgate ⟨.and, ![w₁, w₂]⟩ (by simp) hcost hinv (hAnd m hw₁ hw₂)
  obtain ⟨_, p, hcost, hinv⟩ := hprog
  obtain ⟨w, hw⟩ := hinv [] hnil
  exact ⟨⟨p, fun _ => w⟩, hcost, hEmpty hw⟩

private theorem twoGate_andCost_step {n g : ℕ} {Y Z : Type*}
    {Inv : Clause (Fin n ⊕ (Y ⊕ Z)) → (BitString n → Bool) → Prop}
    (orFirst : Bool) (p : Program Monotone.signature n g) (i : Fin n) (u₁ u₂ : Wire n g)
    {cnew : Clause (Fin n ⊕ (Y ⊕ Z))}
    (hnew : Inv cnew fun a =>
      if orFirst then
        (a i || p.trace Monotone.interpretation a u₁) && p.trace Monotone.interpretation a u₂
      else
        (a i && p.trace Monotone.interpretation a u₁) || p.trace Monotone.interpretation a u₂) :
    ∃ (g' : ℕ) (p' : Program Monotone.signature n g') (w : Wire n g'),
      p'.cost Monotone.andCost ≤ p.cost Monotone.andCost + 1 ∧
      (∀ c (u : Wire n g),
        Inv c (fun a => p.trace Monotone.interpretation a u) →
        ∃ u' : Wire n g', Inv c (fun a => p'.trace Monotone.interpretation a u')) ∧
      Inv cnew (fun a => p'.trace Monotone.interpretation a w) := by
  let l₁ : Line Monotone.signature n g :=
    if orFirst then ⟨.or, ![.input i, u₁]⟩ else ⟨.and, ![.input i, u₁]⟩
  let l₂ : Line Monotone.signature n (g + 1) :=
    if orFirst then ⟨.and, ![.gate (Fin.last g), u₂.castSucc]⟩
    else ⟨.or, ![.gate (Fin.last g), u₂.castSucc]⟩
  let p' := (p.gate l₁).gate l₂
  refine ⟨g + 2, p', .gate (Fin.last (g + 1)), by cases orFirst <;> simp [p', l₁, l₂],
    fun _ u hu =>
      ⟨u.castSucc.castSucc, by simpa only [p', Program.trace_gate_castSucc] using hu⟩, ?_⟩
  convert hnew using 1
  funext a
  cases orFirst <;> simp only [p', l₁, l₂, Program.trace_gate_last, Program.trace_gate_castSucc,
    Program.trace_input, ↓reduceIte, Bool.false_eq_true, Monotone.interpretation_and,
    Monotone.interpretation_or, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Factor-1 AND-cost monotone Resolution interpolation (positive `A`):** every Resolution
refutation `ls` of `A.appendShared B` with `A` positive in shared variables yields a monotone
interpolant circuit using at most `ls.length` AND gates (with OR gates and constants free). -/
theorem CNF.IsProof.exists_monotone_andCost_interpolant_of_positive {n : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hpos : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → b = true) :
    ∃ C : Circuit Monotone.signature n 1,
      C.program.cost Monotone.andCost ≤ ls.length ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation a 0 :=
  isProof_exists_monotone_andCost_circuit (fun x i => x i) (A.IsMonotoneInterpolantAt B true)
    (fun _ hd => CNF.isMonotoneInterpolantAt_relabel_inl (pos := true) (fun _ => hpos) hd)
    (fun _ hd => CNF.isMonotoneInterpolantAt_relabel_inr (pos := true) nofun hd)
    (fun j h₁ h₂ => h₁.resolvent_inr_inl j h₂) (fun m h₁ h₂ => h₁.resolvent_inr_inr m h₂)
    (fun p i w₁ w₂ hw₁ hw₂ => twoGate_andCost_step true p i w₁ w₂ (hw₁.resolvent_inl_true i hw₂))
    (fun hw => hw.isInterpolant) h hnil

/-- **Factor-1 AND-cost monotone Resolution interpolation (negative `B`):** dual to
`exists_monotone_andCost_interpolant_of_positive` when shared variables occur only negatively in
`B`. -/
theorem CNF.IsProof.exists_monotone_andCost_interpolant_of_negative {n : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hneg : ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → b = false) :
    ∃ C : Circuit Monotone.signature n 1,
      C.program.cost Monotone.andCost ≤ ls.length ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation a 0 :=
  isProof_exists_monotone_andCost_circuit (fun x i => x i) (A.IsMonotoneInterpolantAt B false)
    (fun _ hd => CNF.isMonotoneInterpolantAt_relabel_inl (pos := false) nofun hd)
    (fun _ hd => CNF.isMonotoneInterpolantAt_relabel_inr (pos := false) (fun _ => hneg) hd)
    (fun j h₁ h₂ => h₁.resolvent_inr_inl j h₂) (fun m h₁ h₂ => h₁.resolvent_inr_inr m h₂)
    (fun p i w₁ w₂ hw₁ hw₂ => twoGate_andCost_step false p i w₂ w₁ (hw₁.resolvent_inl_false i hw₂))
    (fun hw => hw.isInterpolant) h hnil

/-- **Factor-1 AND-cost literal Resolution interpolation:** for an arbitrary split CNF
`A.appendShared B` (without polarity assumptions), the conjunctive multiplexer identity
`(!xᵢ && f₁) || (xᵢ && f₂) = (!xᵢ || f₂) && (xᵢ || f₁)` compiles a Resolution refutation `ls` into
a monotone circuit reading `Boolean.AltFormula.literals` with at most `ls.length` AND gates. -/
theorem CNF.IsProof.exists_literal_andCost_interpolant {n : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls) :
    ∃ C : Circuit Monotone.signature (n + n) 1,
      C.program.cost Monotone.andCost ≤ ls.length ∧
      A.IsInterpolant B fun a =>
        C.eval Monotone.interpretation (Boolean.AltFormula.literals a) 0 := by
  refine isProof_exists_monotone_andCost_circuit Boolean.AltFormula.literals (A.IsInterpolantAt B)
    (fun _ hd => CNF.isInterpolantAt_relabel_inl hd)
    (fun _ hd => CNF.isInterpolantAt_relabel_inr hd)
    (fun j h₁ h₂ => h₁.resolvent_inr_inl j h₂) (fun m h₁ h₂ => h₁.resolvent_inr_inr m h₂)
    (fun {g _ _} p i w₁ w₂ hw₁ hw₂ => ?_) (fun hw => hw.isInterpolant) h hnil
  let p' := ((p.gate ⟨.or, ![.input (Fin.natAdd n i), w₂]⟩).gate
    ⟨.or, ![.input (Fin.castAdd n i), w₁.castSucc]⟩).gate
    ⟨.and, ![Wire.castSucc (.gate (Fin.last g)), .gate (Fin.last (g + 1))]⟩
  refine ⟨g + 3, p', .gate (Fin.last (g + 2)), by simp [p'],
    fun _ u hu =>
      ⟨u.castSucc.castSucc.castSucc, by simpa only [p', Program.trace_gate_castSucc] using hu⟩, ?_⟩
  convert hw₁.resolvent_inl i hw₂ using 1
  funext a
  simp only [p', Program.trace_gate_last, Program.trace_gate_castSucc, Program.trace_input,
    Monotone.interpretation_and, Monotone.interpretation_or, Matrix.cons_val_zero,
    Matrix.cons_val_one, Boolean.AltFormula.literals, Fin.append_left, Fin.append_right,
    ← mux_eq_and_or]

private theorem exists_pairCover_of_andCost_interpolant {n k b : ℕ} {Y Z : Type*}
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    (sources : BitString n → Fin k → Bool)
    (admissible : Cslib.Circuits.Fusion.Semifilter
      ↥((Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)ᶜ) → Prop)
    (hC : ∃ C : Circuit Monotone.signature k 1,
      C.program.cost Monotone.andCost ≤ b ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation (sources a) 0) :
    ∃ cover : Cslib.Circuits.Fusion.PairCover
      (Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)
      (Cslib.Circuits.Fusion.sepSources A.sharedProj B.sharedProj sources) admissible,
      cover.pairs.length ≤ b :=
  let ⟨C, hcost, hI⟩ := hC
  let ⟨hU, hV⟩ := CNF.isInterpolant_iff_sharedProj.mp hI
  ⟨Cslib.Circuits.Fusion.PairCover.ofSeparatingMonotoneCircuit A.sharedProj B.sharedProj sources
      admissible C hU hV,
    by simpa only [Cslib.Circuits.Fusion.PairCover.length_ofSeparatingMonotoneCircuit] using hcost⟩

/-- **Factor-1 Monotone Resolution Fusion (positive `A`):** a Resolution refutation `ls` of
`A.appendShared B` with `A` positive in shared variables yields a monotone `PairCover` of length at
most `ls.length` (charging `0` for axioms and `A`-private resolutions, `1` for shared or `B`-private
resolutions). -/
theorem CNF.IsProof.exists_monotone_pairCover_of_positive {n : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hpos : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → b = true)
    (admissible : Cslib.Circuits.Fusion.Semifilter
      ↥((Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)ᶜ) → Prop := fun _ => True) :
    ∃ cover : Cslib.Circuits.Fusion.PairCover
      (Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)
      (Cslib.Circuits.Fusion.sepSources A.sharedProj B.sharedProj fun x i => x i) admissible,
      cover.pairs.length ≤ ls.length :=
  exists_pairCover_of_andCost_interpolant (fun x i => x i) admissible
    (h.exists_monotone_andCost_interpolant_of_positive hnil hpos)

/-- **Factor-1 Monotone Resolution Fusion (negative `B`):** dual to
`exists_monotone_pairCover_of_positive` when shared variables occur only negatively in `B`. -/
theorem CNF.IsProof.exists_monotone_pairCover_of_negative {n : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hneg : ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → b = false)
    (admissible : Cslib.Circuits.Fusion.Semifilter
      ↥((Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)ᶜ) → Prop := fun _ => True) :
    ∃ cover : Cslib.Circuits.Fusion.PairCover
      (Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)
      (Cslib.Circuits.Fusion.sepSources A.sharedProj B.sharedProj fun x i => x i) admissible,
      cover.pairs.length ≤ ls.length :=
  exists_pairCover_of_andCost_interpolant (fun x i => x i) admissible
    (h.exists_monotone_andCost_interpolant_of_negative hnil hneg)

/-- **Factor-1 Non-Monotone Resolution Fusion:** via the conjunctive multiplexer identity
`(!xᵢ && f₁) || (xᵢ && f₂) = (!xᵢ || f₂) && (xᵢ || f₁)`, any Resolution refutation `ls` of
`A.appendShared B` yields a literal `PairCover` over `Boolean.AltFormula.literals` of length at most
`ls.length` (sharpening the `4 * ls.length` De Morgan size bound by a factor of `4`). -/
theorem CNF.IsProof.exists_literal_pairCover {n : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z]
    {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (admissible : Cslib.Circuits.Fusion.Semifilter
      ↥((Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)ᶜ) → Prop := fun _ => True) :
    ∃ cover : Cslib.Circuits.Fusion.PairCover
      (Cslib.Circuits.Fusion.sepTarget A.sharedProj B.sharedProj)
      (Cslib.Circuits.Fusion.sepSources A.sharedProj B.sharedProj
        Cslib.Circuits.Boolean.AltFormula.literals) admissible,
      cover.pairs.length ≤ ls.length :=
  exists_pairCover_of_andCost_interpolant Cslib.Circuits.Boolean.AltFormula.literals admissible
    (h.exists_literal_andCost_interpolant hnil)

/-- **Factor-1 Clique–Coloring Resolution-to-Fusion transfer:** any `s`-line Resolution refutation
of `CNF.cliqueColoring n k r` bounds the monotone `pairCoverComplexity` separating `k`-clique graphs
from `r`-colorable graphs by `s` (without losing a factor of `2`). -/
theorem CNF.RefutableInSize.pairCoverComplexity_cliqueColoring_le {n k r s : ℕ}
    (h : (CNF.cliqueColoring n k r).RefutableInSize s)
    (admissible : Cslib.Circuits.Fusion.Semifilter
      ↥((Cslib.Circuits.Fusion.sepTarget
        {x : BitString (Cslib.BitString.Graph.edgeCount n) | Cslib.Circuits.clique n k x = true}
        {x : BitString (Cslib.BitString.Graph.edgeCount n) |
          (Cslib.BitString.Graph.graph x).Colorable r})ᶜ) → Prop := fun _ => True) :
    Cslib.Circuits.Fusion.pairCoverComplexity
      (Cslib.Circuits.Fusion.sepTarget
        {x : BitString (Cslib.BitString.Graph.edgeCount n) | Cslib.Circuits.clique n k x = true}
        {x : BitString (Cslib.BitString.Graph.edgeCount n) |
          (Cslib.BitString.Graph.graph x).Colorable r})
      (Cslib.Circuits.Fusion.sepSources
        {x : BitString (Cslib.BitString.Graph.edgeCount n) | Cslib.Circuits.clique n k x = true}
        {x : BitString (Cslib.BitString.Graph.edgeCount n) |
          (Cslib.BitString.Graph.graph x).Colorable r}
        fun x i => x i)
      admissible ≤ s := by
  obtain ⟨ls, hls, hnil, hlen⟩ := h
  obtain ⟨C, hcost, hI⟩ := hls.exists_monotone_andCost_interpolant_of_positive hnil
    fun _ hd _ _ hl => CNF.eq_true_of_mem_clique hd hl
  obtain ⟨hU, hV⟩ := CNF.isInterpolant_clique_coloring_iff.mp hI
  exact (Cslib.Circuits.Fusion.pairCoverComplexity_sep_le_andCost _ _ (fun x i => x i) admissible C
    hU hV).trans (ENat.natCast_le_natCast.2 (hcost.trans hlen))

end ResolutionAndCost

section SemanticFusion

open SemanticDerivation

/-- **Semantic refutation to literal Fusion `pairCoverComplexity`:** any `k`-line semantic
refutation with per-line communication `≤ t` bounds the literal `pairCoverComplexity` separating
shared projections of `Models 𝒜` and `Models ℬ` by `(k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)`. -/
theorem IsSemanticRefutation.pairCoverComplexity_le {n k t : ℕ} {Y Z : Type*}
    {𝒜 : Set (Set (Fin n ⊕ Y → Bool))} {ℬ : Set (Set (Fin n ⊕ Z → Bool))}
    {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Cslib.Communication.Protocol.ecomplexity
      (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ 𝒜, leftCylinder S = D j →
      Cslib.Communication.Protocol.ecomplexity
        (Search S Cslib.Communication.DiffersAt) (Models 𝒜) (Models ℬ) ≤ t)
    (admissible : Cslib.Circuits.Fusion.Semifilter
      ↥((Cslib.Circuits.Fusion.sepTarget
        {u : BitString n | ∃ q, (u, q) ∈ Models 𝒜}
        {v : BitString n | ∃ r, (v, r) ∈ Models ℬ})ᶜ) → Prop := fun _ => True) :
    Cslib.Circuits.Fusion.pairCoverComplexity
      (Cslib.Circuits.Fusion.sepTarget
        {u : BitString n | ∃ q, (u, q) ∈ Models 𝒜}
        {v : BitString n | ∃ r, (v, r) ∈ Models ℬ})
      (Cslib.Circuits.Fusion.sepSources
        {u : BitString n | ∃ q, (u, q) ∈ Models 𝒜}
        {v : BitString n | ∃ r, (v, r) ∈ Models ℬ}
        Cslib.Circuits.Boolean.AltFormula.literals)
      admissible ≤ ((k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) : ℕ) := by
  obtain ⟨C, hsize, hU, hV⟩ := hD.exists_circuit hmem hsearch
  exact (Cslib.Circuits.Fusion.pairCoverComplexity_sep_le_binaryCost _ _ admissible C
    (fun u ⟨q, hq⟩ => hU u q hq) (fun v ⟨r, hr⟩ => hV v r hr)).trans
    (by exact_mod_cast C.program.cost_binaryCost_le.trans hsize)

/-- **Semantic refutation to monotone Fusion `pairCoverComplexity`:** monotone companion of
`IsSemanticRefutation.pairCoverComplexity_le` using `ExceedsAt` protocols. -/
theorem IsSemanticRefutation.monotone_pairCoverComplexity_le {n k t : ℕ} {Y Z : Type*}
    {𝒜 : Set (Set (Fin n ⊕ Y → Bool))} {ℬ : Set (Set (Fin n ⊕ Z → Bool))}
    {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Cslib.Communication.Protocol.ecomplexity
      (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ 𝒜, leftCylinder S = D j →
      Cslib.Communication.Protocol.ecomplexity
        (Search S Cslib.Communication.ExceedsAt) (Models 𝒜) (Models ℬ) ≤ t)
    (admissible : Cslib.Circuits.Fusion.Semifilter
      ↥((Cslib.Circuits.Fusion.sepTarget
        {u : BitString n | ∃ q, (u, q) ∈ Models 𝒜}
        {v : BitString n | ∃ r, (v, r) ∈ Models ℬ})ᶜ) → Prop := fun _ => True) :
    Cslib.Circuits.Fusion.pairCoverComplexity
      (Cslib.Circuits.Fusion.sepTarget
        {u : BitString n | ∃ q, (u, q) ∈ Models 𝒜}
        {v : BitString n | ∃ r, (v, r) ∈ Models ℬ})
      (Cslib.Circuits.Fusion.sepSources
        {u : BitString n | ∃ q, (u, q) ∈ Models 𝒜}
        {v : BitString n | ∃ r, (v, r) ∈ Models ℬ}
        fun x i => x i)
      admissible ≤ ((k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) : ℕ) := by
  obtain ⟨C, hsize, hU, hV⟩ := hD.exists_monotone_circuit hmem hsearch
  have hand_le : C.program.cost Monotone.andCost ≤ C.size := by
    simpa only [Program.cost_const, one_mul] using
      C.program.cost_mono (cost := Monotone.andCost) (cost' := fun _ => 1) fun op => by
        cases op <;> simp only [Monotone.andCost] <;> omega
  exact (Cslib.Circuits.Fusion.pairCoverComplexity_sep_le_andCost _ _ (fun x i => x i) admissible C
    (fun u ⟨q, hq⟩ => hU u q hq) (fun v ⟨r, hr⟩ => hV v r hr)).trans
    (by exact_mod_cast hand_le.trans hsize)

end SemanticFusion

/-! ### Part 3: Ordered-Value Sublevel Fusion on `MonRealDAG` -/

namespace CuttingPlanes

open Cslib.Circuits.Fusion

/-- Sublevel candidate invariant of an ordered-value wire function `Φ : BitString n → Val` at a
monotone `SemifilterWitness` `(u, F)`: `F` accepts `{v ∈ V_no | Φ u ≤ Φ v}`. -/
@[expose] def monRealSublevelPred {n : ℕ} {Val : Type*} [Preorder Val]
    {U_yes V_no : Set (BitString n)}
    {admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop}
    (w : SemifilterWitness (sepTarget U_yes V_no)
      (sepSources U_yes V_no fun x i => x i) admissible)
    (Φ : BitString n → Val) : Prop :=
  w.filter {x | Φ w.point.val.val ≤ Φ x.val.val}

/-- **Ordered-Value Wigderson Sublevel Fusion on `MonRealDAG`** ([Wigderson1993], [Pudlak1997]):
over any `[Preorder Val]`, constants, monotone variable wires, and arbitrary monotone unary gates
(including Chvátal–Gomory rounded division) preserve `monRealSublevelPred` unconditionally at `0`
cost. Consequently, if `D : MonRealDAG n Val` separates `U_yes` (`τ ≤ D.eval u`) from `V_no`
(`¬ τ ≤ D.eval v`), then every monotone semifilter witness `(u, F)` fails `F.PreservesPair` at the
sublevel pair of some `.bin` gate of `D`. -/
theorem MonRealDAG.exists_bin_not_preservesPair {n : ℕ} {Val : Type*} [Preorder Val]
    {U_yes V_no : Set (BitString n)} (D : MonRealDAG n Val) (τ : Val)
    (hU : ∀ u ∈ U_yes, τ ≤ D.eval u) (hV : ∀ v ∈ V_no, ¬ τ ≤ D.eval v)
    {admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop}
    (w : SemifilterWitness (sepTarget U_yes V_no)
      (sepSources U_yes V_no fun x i => x i) admissible) :
    ∃ (t : Fin D.size) (i j : Fin t.val) (g : Val → Val → Val)
      (hm : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂),
      D.gates t = .bin i j g hm ∧
      ¬ w.filter.PreservesPair
        ({x | D.evalWire w.point.val.val ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ ≤
            D.evalWire x.val.val ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩},
         {x | D.evalWire w.point.val.val ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ ≤
            D.evalWire x.val.val ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩}) := by
  by_contra hAll
  have hwire : ∀ (t : ℕ) (ht : t < D.size),
      w.filter {x | D.evalWire w.point.val.val ⟨t, ht⟩ ≤ D.evalWire x.val.val ⟨t, ht⟩} :=
    fun t => by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      cases hg : D.gates ⟨t, ht⟩ with
      | const c =>
        exact w.filter.monotone (fun _ _ => by simp [D.evalWire_const _ _ c hg]) w.filter.apply_univ
      | var e v₀ v₁ hle =>
        cases hu : w.point.val.val e with
        | false =>
          exact w.filter.monotone (fun x _ => by
            cases hx : x.val.val e <;> simp [D.evalWire_var _ _ e v₀ v₁ hle hg, hu, hx, hle])
            w.filter.apply_univ
        | true =>
          exact w.filter.monotone (fun x hx => by
            simp only [Set.mem_ofPred_eq, D.evalWire_var _ _ e v₀ v₁ hle hg, hu,
              show x.val.val e = true from hx, ↓reduceIte, le_rfl]) (w.above e hu)
      | unary i f hm =>
        exact w.filter.monotone (fun x hx => by
          simpa only [Set.mem_ofPred_eq, D.evalWire_unary _ _ i f hm hg] using hm hx)
          (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
      | bin i j g hm =>
        exact w.filter.monotone (fun x hx => by
          simpa only [Set.mem_ofPred_eq, D.evalWire_bin _ _ i j g hm hg] using hm hx.1 hx.2)
          ((Classical.byContradiction fun hnot => hAll ⟨⟨t, ht⟩, i, j, g, hm, hg, hnot⟩)
            (ih i.val i.isLt (Nat.lt_trans i.isLt ht)) (ih j.val j.isLt (Nat.lt_trans j.isLt ht)))
  exact w.filter.not_apply_empty <| w.filter.monotone
    (fun x hx => hV x.val.val (x.val.property.resolve_left x.property)
      ((hU w.point.val.val w.point.property).trans hx))
    (hwire (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one))

private noncomputable def wireSublevelPairs {n : ℕ} {Val : Type*} [Preorder Val]
    {U_yes V_no : Set (BitString n)} (D : MonRealDAG n Val) (S : Fin D.size → Finset Val)
    (t : Fin D.size) :
    List (Set ↥((sepTarget U_yes V_no)ᶜ) × Set ↥((sepTarget U_yes V_no)ᶜ)) :=
  match D.gates t with
  | .bin i j _ _ =>
      (S ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩).toList.flatMap fun a =>
        (S ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩).toList.map fun b =>
          ({x | a ≤ D.evalWire x.val.val ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩},
           {x | b ≤ D.evalWire x.val.val ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩})
  | _ => []

private theorem length_wireSublevelPairs_le {n L : ℕ} {Val : Type*} [Preorder Val]
    {U_yes V_no : Set (BitString n)} (D : MonRealDAG n Val) (S : Fin D.size → Finset Val)
    (hcard : ∀ t, (S t).card ≤ L) (t : Fin D.size) :
    (wireSublevelPairs (U_yes := U_yes) (V_no := V_no) D S t).length ≤
      if (D.gates t).isBin then L ^ 2 else 0 := by
  unfold wireSublevelPairs
  cases D.gates t <;>
    simp only [MonRealGate.isBin, Bool.false_eq_true, ↓reduceIte, List.length_nil, le_refl,
      List.length_flatMap, List.length_map, Finset.length_toList, List.map_const',
      List.sum_replicate, smul_eq_mul, pow_two]
  exact Nat.mul_le_mul (hcard _) (hcard _)

private theorem sum_ite_isBin_eq_binCount_mul {α : Type*} (l : List α) (p : α → Bool) (c : ℕ) :
    (l.map fun x => if p x then c else 0).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : p a <;> simp [h, ih, Nat.add_mul, Nat.add_comm]

/-- **Bounded-Range Static `PairCover` Collapse:** if every wire of `D : MonRealDAG n Val` (over
any `[Preorder Val]`) attains at most `L` values on `U_yes`, then `D` induces a static Boolean
`PairCover` of length at most `D.binCount * L ^ 2`. -/
theorem MonRealDAG.exists_pairCover_of_image_card_le {n L : ℕ} {Val : Type*} [Preorder Val]
    {U_yes V_no : Set (BitString n)} (D : MonRealDAG n Val) (τ : Val)
    (hU : ∀ u ∈ U_yes, τ ≤ D.eval u) (hV : ∀ v ∈ V_no, ¬ τ ≤ D.eval v)
    (hrange : ∀ t : Fin D.size, ∃ S : Finset Val, S.card ≤ L ∧
      ∀ u ∈ U_yes, D.evalWire u t ∈ S)
    (admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop := fun _ => True) :
    ∃ cover : PairCover (sepTarget U_yes V_no)
      (sepSources U_yes V_no fun x i => x i) admissible,
      cover.pairs.length ≤ D.binCount * L ^ 2 := by
  choose S hScard hSmem using hrange
  refine ⟨⟨(List.finRange D.size).flatMap (wireSublevelPairs D S), fun w hp => ?_⟩, ?_⟩
  · obtain ⟨t, i, j, g, hm, hgt, hnot⟩ := D.exists_bin_not_preservesPair τ hU hV w
    refine hnot (hp _ (List.mem_flatMap.2 ⟨t, List.mem_finRange t, ?_⟩))
    simp only [wireSublevelPairs, hgt, List.mem_flatMap, List.mem_map, Finset.mem_toList]
    exact ⟨_, hSmem _ _ w.point.property, _, hSmem _ _ w.point.property, rfl⟩
  · rw [List.length_flatMap]
    exact (List.sum_le_sum fun t _ => length_wireSublevelPairs_le D S hScard t).trans_eq
      (sum_ite_isBin_eq_binCount_mul (List.finRange D.size) (fun t => (D.gates t).isBin) (L ^ 2))

/-- Bounded-range `pairCoverComplexity` bound for `MonRealDAG`. -/
theorem MonRealDAG.pairCoverComplexity_le_of_image_card_le {n L : ℕ} {Val : Type*} [Preorder Val]
    {U_yes V_no : Set (BitString n)} (D : MonRealDAG n Val) (τ : Val)
    (hU : ∀ u ∈ U_yes, τ ≤ D.eval u) (hV : ∀ v ∈ V_no, ¬ τ ≤ D.eval v)
    (hrange : ∀ t : Fin D.size, ∃ S : Finset Val, S.card ≤ L ∧
      ∀ u ∈ U_yes, D.evalWire u t ∈ S)
    (admissible : Semifilter ↥((sepTarget U_yes V_no)ᶜ) → Prop := fun _ => True) :
    pairCoverComplexity (sepTarget U_yes V_no)
      (sepSources U_yes V_no fun x i => x i) admissible ≤ (D.binCount * L ^ 2 : ℕ) := by
  obtain ⟨cover, hlen⟩ := D.exists_pairCover_of_image_card_le τ hU hV hrange admissible
  exact (pairCoverComplexity_le cover).trans (by exact_mod_cast hlen)

/-! ### Part 4: Rosenbloom Slice Barrier (Necessity of Wire-Range Bounds) -/

private def binWeightNat {n : ℕ} (x : BitString n) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

private theorem binWeightNat_lt_two_pow {n : ℕ} (x : BitString n) :
    binWeightNat x < 2 ^ n := by
  induction n with
  | zero => simp [binWeightNat]
  | succ m ih =>
    have := ih (fun i : Fin m => x i.castSucc)
    rw [binWeightNat, Fin.sum_univ_castSucc, Fin.val_last, pow_succ']
    change binWeightNat (fun i : Fin m => x i.castSucc) + _ < _
    split_ifs <;> omega

private theorem binWeightNat_div_mod_two {n : ℕ} (x : BitString n) (i : Fin n) :
    (binWeightNat x / 2 ^ i.val) % 2 = if x i then 1 else 0 := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rw [binWeightNat, Fin.sum_univ_castSucc, Fin.val_last]
    change (binWeightNat (fun j : Fin m => x j.castSucc) + _) / 2 ^ i.val % 2 = _
    have hlt := binWeightNat_lt_two_pow (fun j : Fin m => x j.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases x (Fin.last m) <;>
        simp [Nat.add_div_of_dvd_left dvd_rfl, Nat.div_eq_of_lt hlt,
          Nat.div_self (Nat.two_pow_pos m)]
    · cases x (Fin.last m)
      · simpa using ih (fun k => x k.castSucc) j
      · simp only [Fin.val_castSucc, ↓reduceIte]
        rw [Nat.add_div_of_dvd_left (Nat.pow_dvd_pow 2 j.isLt.le), Nat.pow_div j.isLt.le (by omega),
          show m - j.val = (m - j.val - 1) + 1 by omega, pow_succ', Nat.add_mul_mod_self_left]
        exact ih (fun k => x k.castSucc) j

private def rosenbloomSliceGate (n s : ℕ) (S : BitString n → Bool) (a b : ℤ) : ℤ :=
  if a + b < (s : ℤ) * (2 : ℤ) ^ n then 0
  else if (s : ℤ) * (2 : ℤ) ^ n < a + b then 1
  else if S (fun i => decide ((a.toNat / 2 ^ i.val) % 2 = 1)) then 1 else 0

private theorem rosenbloomSliceGate_mono (n s : ℕ) (S : BitString n → Bool) :
    ∀ ⦃a₁ a₂ b₁ b₂ : ℤ⦄, a₁ ≤ a₂ → b₁ ≤ b₂ →
      rosenbloomSliceGate n s S a₁ b₁ ≤ rosenbloomSliceGate n s S a₂ b₂ := by
  intro a₁ a₂ b₁ b₂ ha hb
  unfold rosenbloomSliceGate
  split_ifs <;> grind

private def rosenbloomWireA (n : ℕ) : ℕ :=
  if n = 1 then 0 else 3 * n - 2

private def rosenbloomWireB (n : ℕ) : ℕ :=
  if n = 1 then 1 else 4 * n - 3

/-- **Rosenbloom's `(2 * n - 1)`-binary-gate slice compiler** [Rosenbloom1997]: for every `n ≥ 1`,
Hamming weight `s`, and arbitrary slice predicate `S : BitString n → Bool`, builds a
`MonRealDAG n ℤ` with `2 * n - 1` binary gates computing the monotone slice function
`s < wt x ∨ (wt x = s ∧ S x = true)`. -/
def rosenbloomSliceDAG (n : ℕ) (hn : 1 ≤ n) (s : ℕ) (S : BitString n → Bool) :
    MonRealDAG n ℤ where
  size := 4 * n - 1
  hPos := by omega
  gates t :=
    if h1 : t.val < n then
      .var ⟨t.val, h1⟩ 0 ((2 : ℤ) ^ t.val) (by positivity)
    else if h2 : t.val < 2 * n then
      .var ⟨t.val - n, by omega⟩ 0 ((2 : ℤ) ^ n - (2 : ℤ) ^ (t.val - n))
        (sub_nonneg.mpr (pow_le_pow_right₀ (by omega) (by omega)))
    else if h3 : t.val < 3 * n - 1 then
      let k := t.val - 2 * n
      if hk : k = 0 then
        .bin ⟨0, by omega⟩ ⟨1, by omega⟩ (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb)
      else
        .bin ⟨2 * n + k - 1, by omega⟩ ⟨k + 1, by omega⟩ (· + ·)
          (fun _ _ _ _ ha hb => add_le_add ha hb)
    else if h4 : t.val < 4 * n - 2 then
      let k := t.val - (3 * n - 1)
      if hk : k = 0 then
        .bin ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb)
      else
        .bin ⟨(3 * n - 1) + k - 1, by omega⟩ ⟨n + k + 1, by omega⟩ (· + ·)
          (fun _ _ _ _ ha hb => add_le_add ha hb)
    else
      .bin ⟨rosenbloomWireA n, by
          unfold rosenbloomWireA
          split_ifs <;> omega⟩
        ⟨rosenbloomWireB n, by
          unfold rosenbloomWireB
          split_ifs <;> omega⟩
        (rosenbloomSliceGate n s S) (rosenbloomSliceGate_mono n s S)

private theorem countP_finRange_le (m k : ℕ) (hk : k ≤ m) :
    ((List.finRange m).countP fun t : Fin m => decide (k ≤ t.val)) = m - k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_singleton]
    change ((List.finRange m).countP fun t : Fin m => decide (k ≤ t.val)) + _ = _
    by_cases hkm : k ≤ m
    · simp [ih hkm, hkm]; omega
    · rw [Fin.val_last, List.countP_eq_zero.2 fun t _ => mt of_decide_eq_true (by omega),
        decide_eq_false hkm]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- `rosenbloomSliceDAG n hn s S` uses exactly `2 * n - 1` binary gates. -/
theorem rosenbloomSliceDAG_binCount (n : ℕ) (hn : 1 ≤ n) (s : ℕ) (S : BitString n → Bool) :
    (rosenbloomSliceDAG n hn s S).binCount = 2 * n - 1 := by
  rw [MonRealDAG.binCount]
  rw [List.countP_congr (q := fun t => decide (2 * n ≤ t.val)) fun t _ => by
      dsimp only [rosenbloomSliceDAG]
      split_ifs <;> simp only [MonRealGate.isBin, decide_eq_true_eq, Bool.false_eq_true,
        true_iff, false_iff] <;> omega]
  exact (countP_finRange_le (4 * n - 1) (2 * n) (by omega)).trans (by omega)

private theorem rosenbloomSliceDAG_evalWire_varA (n : ℕ) (hn : 1 ≤ n) (s : ℕ)
    (S : BitString n → Bool) (x : BitString n) (j : Fin n) :
    (rosenbloomSliceDAG n hn s S).evalWire x ⟨j.val, by
        dsimp only [rosenbloomSliceDAG]
        omega⟩ =
      if x j then (2 : ℤ) ^ j.val else 0 :=
  MonRealDAG.evalWire_var _ _ _ j 0 ((2 : ℤ) ^ j.val) (by positivity)
    (by simp only [rosenbloomSliceDAG, j.isLt, ↓reduceDIte])

private theorem rosenbloomSliceDAG_evalWire_varB (n : ℕ) (hn : 1 ≤ n) (s : ℕ)
    (S : BitString n → Bool) (x : BitString n) (j : Fin n) :
    (rosenbloomSliceDAG n hn s S).evalWire x ⟨n + j.val, by
        dsimp only [rosenbloomSliceDAG]
        omega⟩ =
      if x j then (2 : ℤ) ^ n - (2 : ℤ) ^ j.val else 0 :=
  MonRealDAG.evalWire_var _ _ _ j 0 _
    (sub_nonneg.mpr (pow_le_pow_right₀ (by omega) j.isLt.le)) <| by
    dsimp only [rosenbloomSliceDAG]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]

private theorem evalWire_addChain_total {n : ℕ} (hn : 1 ≤ n) (D : MonRealDAG n ℤ) (x : BitString n)
    (vBase sBase outWire : ℕ) (f : Fin n → ℤ)
    (hbounds : vBase + n ≤ sBase ∧ sBase + (n - 1) ≤ D.size) (hout : outWire < D.size)
    (hout_eq : outWire = if n = 1 then vBase else sBase + (n - 2))
    (hvar : ∀ j : Fin n, D.evalWire x ⟨vBase + j.val, by omega⟩ = f j)
    (hbin0 : ∀ (_ : 1 < n), D.gates ⟨sBase, by omega⟩ =
      .bin ⟨vBase, by
          dsimp only
          omega⟩
        ⟨vBase + 1, by
          dsimp only
          omega⟩ (· + ·)
        (fun _ _ _ _ ha hb => add_le_add ha hb))
    (hbinS : ∀ k (_ : k + 2 < n), D.gates ⟨sBase + (k + 1), by omega⟩ =
      .bin ⟨sBase + k, by
          dsimp only
          omega⟩
        ⟨vBase + (k + 2), by
          dsimp only
          omega⟩ (· + ·)
        (fun _ _ _ _ ha hb => add_le_add ha hb)) :
    D.evalWire x ⟨outWire, hout⟩ = ∑ j : Fin n, f j := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · simpa only [show (⟨outWire, hout⟩ : Fin D.size) = ⟨vBase + (0 : Fin 1).val, by omega⟩ from
      Fin.ext (by simpa only [Fin.val_zero, add_zero, ↓reduceIte] using hout_eq),
      Fin.sum_univ_one] using hvar 0
  · have hchain : ∀ k (hk : k + 1 < n),
        D.evalWire x ⟨sBase + k, by omega⟩ = ∑ j : Fin (k + 2), f ⟨j.val, by omega⟩ := fun k => by
      induction k with
      | zero =>
        intro hk
        rw [show (⟨sBase + 0, by omega⟩ : Fin D.size) = ⟨sBase, by omega⟩ from Fin.ext (add_zero _),
          MonRealDAG.evalWire_bin _ _ _ _ _ _ _ (hbin0 hk), Fin.sum_univ_two]
        simpa only [Fin.val_zero, Fin.val_one, add_zero] using
          congrArg₂ (· + ·) (hvar ⟨0, by omega⟩) (hvar ⟨1, by omega⟩)
      | succ k ih =>
        intro hk
        rw [MonRealDAG.evalWire_bin _ _ _ _ _ _ _ (hbinS k hk), ih (by omega),
          hvar ⟨k + 2, by omega⟩]
        exact (Fin.sum_univ_castSucc (fun j : Fin (k + 1 + 2) => f ⟨j.val, by omega⟩)).symm
    rw [show (⟨outWire, hout⟩ : Fin D.size) = ⟨sBase + (n - 2), by omega⟩ from
        Fin.ext (by simpa only [show n ≠ 1 by omega, ↓reduceIte] using hout_eq),
      hchain (n - 2) (by omega)]
    exact Fintype.sum_equiv (M := ℤ) (finCongr (show n - 2 + 2 = n by omega))
      (fun j => f ⟨j.val, by omega⟩) f fun _ => rfl

private theorem binWeightNat_cast_int {n : ℕ} (x : BitString n) :
    (binWeightNat x : ℤ) = ∑ j : Fin n, if x j then (2 : ℤ) ^ j.val else 0 := by
  simp only [binWeightNat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by cases x j <;> simp

private theorem rosenbloomSliceDAG_eval_wireA (n : ℕ) (hn : 1 ≤ n) (s : ℕ)
    (S : BitString n → Bool) (x : BitString n) :
    (rosenbloomSliceDAG n hn s S).evalWire x
        ⟨rosenbloomWireA n, by
          dsimp only [rosenbloomSliceDAG, rosenbloomWireA]
          split_ifs <;> omega⟩ =
      (binWeightNat x : ℤ) := by
  rw [binWeightNat_cast_int]
  refine evalWire_addChain_total hn (rosenbloomSliceDAG n hn s S) x 0 (2 * n) (rosenbloomWireA n)
    (fun j => if x j then (2 : ℤ) ^ j.val else 0) (by dsimp only [rosenbloomSliceDAG]; omega) _
    (by unfold rosenbloomWireA; split_ifs <;> omega)
    (fun j => by simpa only [zero_add] using rosenbloomSliceDAG_evalWire_varA n hn s S x j)
    (fun hk => ?_) (fun k hk => ?_)
  · dsimp only [rosenbloomSliceDAG]
    split_ifs <;> first | omega | rfl
  · dsimp only [rosenbloomSliceDAG]
    split_ifs <;> try omega
    congr! 1 <;> exact Fin.ext (by dsimp only; omega)

private theorem rosenbloomSliceDAG_eval_wireB (n : ℕ) (hn : 1 ≤ n) (s : ℕ)
    (S : BitString n → Bool) (x : BitString n) :
    (rosenbloomSliceDAG n hn s S).evalWire x
        ⟨rosenbloomWireB n, by
          dsimp only [rosenbloomSliceDAG, rosenbloomWireB]
          split_ifs <;> omega⟩ =
      ∑ j : Fin n, if x j then (2 : ℤ) ^ n - (2 : ℤ) ^ j.val else 0 := by
  refine evalWire_addChain_total hn (rosenbloomSliceDAG n hn s S) x n (3 * n - 1)
    (rosenbloomWireB n) (fun j => if x j then (2 : ℤ) ^ n - (2 : ℤ) ^ j.val else 0)
    (by dsimp only [rosenbloomSliceDAG]; omega) _
    (by unfold rosenbloomWireB; split_ifs <;> omega)
    (rosenbloomSliceDAG_evalWire_varB n hn s S x) (fun hk => ?_) (fun k hk => ?_)
  · dsimp only [rosenbloomSliceDAG]
    split_ifs <;> first | omega | rfl
  · dsimp only [rosenbloomSliceDAG]
    split_ifs <;> try omega
    congr! 1 <;> exact Fin.ext (by dsimp only; omega)

private theorem rosenbloomSliceDAG_sumAB {n : ℕ} (x : BitString n) :
    (binWeightNat x : ℤ) + (∑ j : Fin n, if x j then (2 : ℤ) ^ n - (2 : ℤ) ^ j.val else 0) =
      ((Finset.univ.filter fun i => x i = true).card : ℤ) * (2 : ℤ) ^ n := by
  rw [binWeightNat_cast_int, ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by cases x j <;> simp

private theorem rosenbloomSliceGate_ge_one_iff {n s : ℕ} (S : BitString n → Bool)
    (x : BitString n) {b : ℤ}
    (hsum : (binWeightNat x : ℤ) + b =
      ((Finset.univ.filter fun i => x i = true).card : ℤ) * (2 : ℤ) ^ n) :
    (1 : ℤ) ≤ rosenbloomSliceGate n s S (binWeightNat x) b ↔
      (s < (Finset.univ.filter fun i => x i = true).card ∨
        ((Finset.univ.filter fun i => x i = true).card = s ∧ S x = true)) := by
  have hdec : (fun i : Fin n => decide (((binWeightNat x : ℤ).toNat / 2 ^ i.val) % 2 = 1)) = x :=
    funext fun i => by
      rw [Int.toNat_natCast, binWeightNat_div_mod_two x i]
      cases x i <;> decide
  have hlt_iff (a c : ℕ) : (a : ℤ) * (2 : ℤ) ^ n < (c : ℤ) * (2 : ℤ) ^ n ↔ a < c := by
    rw [mul_lt_mul_iff_left₀ (by positivity : (0 : ℤ) < (2 : ℤ) ^ n), Int.ofNat_lt]
  unfold rosenbloomSliceGate
  rw [hsum, hdec]
  simp only [hlt_iff]
  split_ifs <;> grind

/-- Evaluation of `rosenbloomSliceDAG n hn s S`: the output is at least `1` iff the Hamming weight
exceeds `s`, or equals `s` and `S x = true`. -/
theorem rosenbloomSliceDAG_eval (n : ℕ) (hn : 1 ≤ n) (s : ℕ) (S : BitString n → Bool)
    (x : BitString n) :
    (1 : ℤ) ≤ (rosenbloomSliceDAG n hn s S).eval x ↔
      (s < (Finset.univ.filter fun i => x i = true).card ∨
        ((Finset.univ.filter fun i => x i = true).card = s ∧ S x = true)) := by
  rw [MonRealDAG.eval, MonRealDAG.evalWire_bin _ _ _ _ _ _ _ (by
      dsimp only [rosenbloomSliceDAG]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      rfl),
    rosenbloomSliceDAG_eval_wireA, rosenbloomSliceDAG_eval_wireB]
  exact rosenbloomSliceGate_ge_one_iff S x (rosenbloomSliceDAG_sumAB x)

private theorem bitString_eq_of_filter_eq {n : ℕ} {x y : BitString n}
    (h : (Finset.univ.filter fun i => x i = true) = (Finset.univ.filter fun i => y i = true)) :
    x = y :=
  funext fun i => Bool.eq_iff_iff.2 (by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.1 h i)

private theorem card_middle_slice (n : ℕ) :
    (Finset.univ.filter fun x : BitString n =>
      (Finset.univ.filter fun i : Fin n => x i = true).card = n / 2).card =
      n.choose (n / 2) :=
  (Finset.card_bij (t := Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n)))
    (fun x _ => Finset.univ.filter fun i => x i = true)
    (fun _ hx => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hx).2⟩)
    (fun _ _ _ _ => bitString_eq_of_filter_eq) fun A hA =>
    have hA' : (Finset.univ.filter fun i => decide (i ∈ A) = true) = A :=
      Finset.ext fun i => by simp
    ⟨fun i => decide (i ∈ A), Finset.mem_filter.2
      ⟨Finset.mem_univ _, hA'.symm ▸ (Finset.mem_powersetCard.1 hA).2⟩, hA'⟩).trans
    (by simp)

private def sliceFn {n : ℕ} (s : ℕ) (T : Finset (BitString n)) (x : BitString n) : Bool :=
  decide (s < (Finset.univ.filter fun i => x i = true).card ∨
    ((Finset.univ.filter fun i => x i = true).card = s ∧ x ∈ T))

private theorem sliceFn_monotone {n : ℕ} (s : ℕ) (T : Finset (BitString n)) :
    Monotone (sliceFn s T) := fun x y hxy =>
  Bool.le_iff_imp.2 fun hx => decide_eq_true <|
    have hsub : (Finset.univ.filter fun i => x i = true) ⊆
        (Finset.univ.filter fun i => y i = true) := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Bool.eq_true_of_true_le ((Finset.mem_filter.1 hi).2 ▸ hxy i)⟩
    (of_decide_eq_true hx).elim (fun hgt => Or.inl (lt_of_lt_of_le hgt (Finset.card_le_card hsub)))
      fun ⟨heq, hxT⟩ => (lt_or_eq_of_le (Finset.card_le_card hsub)).elim
        (fun hlt => Or.inl (heq ▸ hlt)) fun hceq =>
        bitString_eq_of_filter_eq (Finset.eq_of_subset_of_card_le hsub hceq.ge) ▸ Or.inr ⟨heq, hxT⟩

/-- **Unconditional Exponential Barrier Between `MonRealDAG` and Non-Monotone Boolean `PairCover`**
(combining Rosenbloom's `(2 * n - 1)`-binary-gate slice compiler [Rosenbloom1997] with
`Cslib.Circuits.Fusion.card_small_covers_le` [CavalarOliveira2025]): whenever
`(2 * t + 1) * (2 * n + t + 1) < n.choose (n / 2)` (which holds already at `n = 14, t = 28 > 27`
and for `t = Ω(2 ^ (n / 2) / √n)`), there exists a monotone slice function `f : BitString n → Bool`
computed by a `MonRealDAG n ℤ` with `2 * n - 1` binary gates whose non-monotone literal
`pairCoverComplexity` strictly exceeds `t`. Hence wire-range hypotheses are strictly necessary in
`MonRealDAG.exists_pairCover_of_image_card_le`. -/
theorem exists_monotone_slice_monRealDAG_linear_and_lt_pairCoverComplexity {n t : ℕ}
    (hn : 1 ≤ n) (hcount : (2 * t + 1) * (2 * n + t + 1) < n.choose (n / 2)) :
    ∃ (f : Cslib.BitString n → Bool) (D : MonRealDAG n ℤ),
      Monotone f ∧ D.binCount = 2 * n - 1 ∧
      (∀ x, (1 : ℤ) ≤ D.eval x ↔ f x = true) ∧
      (t : ℕ∞) < Cslib.Circuits.Fusion.pairCoverComplexity {x | f x = true}
        (fun i => {x | Cslib.Circuits.Boolean.AltFormula.literals x i = true}) := by
  classical
  let SL : Finset (BitString n) :=
    Finset.univ.filter fun x => (Finset.univ.filter fun i => x i = true).card = n / 2
  let sliceSet (T : Finset (BitString n)) : Set (BitString n) := {x | sliceFn (n / 2) T x = true}
  have hinj : Set.InjOn sliceSet (SL.powerset : Set (Finset (BitString n))) :=
    fun T₁ hT₁ T₂ hT₂ hEq =>
    Finset.ext fun x => by
      have hiff := Set.ext_iff.1 hEq x
      simp only [sliceSet, sliceFn, Set.mem_ofPred_eq, decide_eq_true_eq] at hiff
      by_cases hc : (Finset.univ.filter fun i => x i = true).card = n / 2
      · simpa only [hc, lt_self_iff_false, false_or, true_and] using hiff
      · exact iff_of_false (fun hx => hc (Finset.mem_filter.1 (Finset.mem_powerset.1 hT₁ hx)).2)
          (fun hx => hc (Finset.mem_filter.1 (Finset.mem_powerset.1 hT₂ hx)).2)
  obtain ⟨target, htargetMem, htargetNotSmall⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.filter fun target =>
      pairCoverComplexity target (fun i => {x | Boolean.AltFormula.literals x i = true}) ≤ t)
    (t := SL.powerset.image sliceSet)
    (by
      rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, card_middle_slice n]
      exact lt_of_le_of_lt (by simpa only [two_mul] using card_small_covers_le _ t)
        (Nat.pow_lt_pow_right (by omega) hcount))
  obtain ⟨T, _, rfl⟩ := Finset.mem_image.1 htargetMem
  exact ⟨sliceFn (n / 2) T, rosenbloomSliceDAG n hn (n / 2) (fun x => decide (x ∈ T)),
    sliceFn_monotone (n / 2) T, rosenbloomSliceDAG_binCount n hn (n / 2) _,
    fun x => by
      simpa only [sliceFn, decide_eq_true_eq] using
        rosenbloomSliceDAG_eval n hn (n / 2) (fun x => decide (x ∈ T)) x,
    lt_of_not_ge fun hle => htargetNotSmall (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)⟩

end CuttingPlanes

end Cslib.Logic.PL
