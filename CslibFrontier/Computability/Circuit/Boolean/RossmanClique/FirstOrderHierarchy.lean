/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.FiniteVariable
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.LowerBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Strict variable hierarchy for `FO^v[arb]` via the `k`-clique `AC⁰` lower bound

Combining the unconditional `AC⁰` size lower bound `clique_size_lower_bound` for `k`-clique
(`ω(n ^ ((k + 1) / 4 - η))` for `k ≥ 3`; after [Rossman2008]) with the
variable-count-aware DAG compiler
`exists_circuit_graphExpansion_computes` (`O_φ(n ^ v)` size and `n`-independent AND/OR depth for
every `v`-variable formula over arbitrary built-in numerical relations), we obtain:

1. `HasClique k` is definable in `FO^k[arb]` (`hasClique_foVarDefinableArb`), witnessed by the
   pure-graph sentence `cliqueFormula k`.
2. Whenever `3 ≤ k` and `4 * v < k + 1`, `HasClique k` is not definable by any `v`-variable
   first-order formula even with arbitrary `n`-dependent numerical relations and assignments
   (`not_realize_hasClique_of_four_mul_lt`, `clique_not_foVarDefinable_arb`).
3. The finite-variable first-order hierarchy with arbitrary numerical predicates is strict:
   `FO^v[arb] ⊂ FO^{max 3 (4 * v)}[arb]` for every `v : ℕ` (`foVar_arb_ssubset`), in particular
   `FO^v[arb] ⊂ FO^{4 * v}[arb]` for `v ≥ 1` (`foVar_arb_ssubset_four_mul`) and
   `∀ v, ∃ w > v, FO^v[arb] ⊂ FO^w[arb]` (`foVar_arb_strict_hierarchy`).

## Source → Lean mapping

Formalization after [Rossman2008] (background references [Immerman1999], [Libkin2004]):

* **`FO^v[arb]` definability**: `FOVarDefinableArb v P` is modeled over
  `Cslib.Logic.FO.FiniteVariable.Formula L v` (`φ.freeVars = ∅`) evaluated in
  `GraphExpansion E (numStruct n) G`
  (`CslibFrontier/Computability/Circuit/Boolean/FirstOrder/FiniteVariable.lean`) with arbitrary
  `n`-dependent numerical `L`-structures `numStruct n` on nonempty `Fin n`.
* **Circuit model, depth, & graph encoding**: `exists_circuit_graphExpansion_computes`
  (`CslibFrontier/Computability/Circuit/Boolean/FirstOrder/FiniteVariable.lean`) compiles any
  `v`-variable formula on graphs encoded via `graph` / `toBitString_edgeEquiv` (`edgeCount n`
  inputs) into a canonical `Circuit Unbounded.signature (edgeCount n) 1` of AND/OR gate count
  `≤ formulaSize φ * n ^ v` and `n`-independent `andOrCost` depth `≤ andOrDepth φ`.
* **Explicit constants**: pairing the `formulaSize φ * n ^ v` AND/OR gate-count upper bound with
  `clique_size_lower_bound` at slack `η = ((k + 1) / 4 - v) / 2 > 0` rules out `FO^v[arb]`
  definability of `HasClique k` whenever `3 ≤ k` and `4 * v < k + 1`, separating `FO^v[arb]` from
  `FO^{max 3 (4 * v)}[arb]` (`FO^{4 * v}[arb]` for `v ≥ 1`).

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.HasClique`: the `k`-clique property on finite simple
  graphs `SimpleGraph (Fin n)`.
* `Cslib.Circuits.Boolean.RossmanClique.FOVarDefinableArb`: definability of a graph property by a
  closed `v`-variable first-order sentence with arbitrary `n`-dependent numerical relations
  (`FO^v[arb]`).

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.foVarDefinableArb_mono`: monotonicity of `FO^v[arb]` in
  the variable bound `v`.
* `Cslib.Circuits.Boolean.RossmanClique.hasClique_foVarDefinableArb`: `HasClique k` lies in
  `FO^k[arb]`.
* `Cslib.Circuits.Boolean.RossmanClique.not_realize_hasClique_of_four_mul_lt`: no `FO^v[arb]`
  formula (even with free variables and `n`-dependent assignments) realizes `HasClique k` when
  `3 ≤ k` and `4 * v < k + 1`.
* `Cslib.Circuits.Boolean.RossmanClique.clique_not_foVarDefinable_arb`: `HasClique k` is not in
  `FO^v[arb]` when `3 ≤ k` and `4 * v < k + 1`.
* `Cslib.Circuits.Boolean.RossmanClique.foVar_arb_ssubset`: `FO^v[arb] ⊂ FO^{max 3 (4 * v)}[arb]`
  for every `v : ℕ`.
* `Cslib.Circuits.Boolean.RossmanClique.foVar_arb_ssubset_four_mul`: `FO^v[arb] ⊂ FO^{4 * v}[arb]`
  for every `v ≥ 1`.
* `Cslib.Circuits.Boolean.RossmanClique.foVar_arb_strict_hierarchy`: the `FO^v[arb]` variable
  hierarchy does not collapse at any finite variable bound.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]
  (background reference for `FO^v[arb]`)
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004]
  (background reference for finite-variable first-order logic)
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Filter FirstOrder FirstOrder.Language
open Cslib.BitString.Graph (edgeCount graph)
open Cslib.Circuits.Boolean.ModelChecking.FiniteVariable

/-! ### Graph properties and `FO^v[arb]` definability -/

/-- The `k`-clique property on `n`-vertex simple graphs. -/
@[expose] def HasClique (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ s : Finset (Fin n), G.IsNClique k s

/-- A property `P` of finite simple graphs is definable in `FO^v[arb]` if there exist a first-order
language `L` with a binary edge relation symbol `E`, a closed `v`-variable formula
`φ : FO^v(L)` (`φ.freeVars = ∅`), and for each `n` an arbitrary numerical `L`-structure
`numStruct n` on `Fin n` such that for every nonempty `Fin n`, every simple graph `G` on `Fin n`,
and every assignment `a : Fin v → Fin n`, `φ` holds in `GraphExpansion E (numStruct n) G` iff
`P n G`. -/
@[expose] def FOVarDefinableArb (v : ℕ) (P : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ (L : FirstOrder.Language.{0, 0}) (E : L.Relations 2)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v)
    (numStruct : ∀ n, L.Structure (Fin n)),
    φ.freeVars = ∅ ∧
    ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) (a : Fin v → Fin n),
      φ.Realize (M := GraphExpansion E (numStruct n) G) a ↔ P n G

/-! ### Variable-count monotonicity -/

/-- Lift a `v`-variable formula to `w ≥ v` variables along `Fin.castLE`. -/
private def liftFormula {L : FirstOrder.Language.{0, 0}} {v w : ℕ} (hvw : v ≤ w) :
    Cslib.Logic.FO.FiniteVariable.Formula L v → Cslib.Logic.FO.FiniteVariable.Formula L w
  | .falsum => .falsum
  | .equal i j => .equal (Fin.castLE hvw i) (Fin.castLE hvw j)
  | .rel R f => .rel R (fun t => Fin.castLE hvw (f t))
  | .imp φ ψ => .imp (liftFormula hvw φ) (liftFormula hvw ψ)
  | .quant q i φ => .quant q (Fin.castLE hvw i) (liftFormula hvw φ)

private theorem freeVars_liftFormula {L : FirstOrder.Language.{0, 0}} {v w : ℕ} (hvw : v ≤ w)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) :
    (liftFormula hvw φ).freeVars = φ.freeVars.image (Fin.castLE hvw) := by
  induction φ with
  | falsum | equal _ _ => simp [liftFormula]
  | rel _ _ =>
    simp only [liftFormula, Cslib.Logic.FO.FiniteVariable.GenFormula.freeVars_rel,
      Finset.image_image]
    rfl
  | imp _ _ ihφ ihψ => simp [liftFormula, ihφ, ihψ, Finset.image_union]
  | quant _ _ _ ih => simp [liftFormula, ih, Finset.image_erase (Fin.castLE_injective hvw)]

private theorem realize_liftFormula {L : FirstOrder.Language.{0, 0}} {v w : ℕ} (hvw : v ≤ w)
    {M : Type*} [L.Structure M] (φ : Cslib.Logic.FO.FiniteVariable.Formula L v)
    (a : Fin w → M) :
    (liftFormula hvw φ).Realize a ↔ φ.Realize (a ∘ Fin.castLE hvw) := by
  induction φ generalizing a with
  | falsum | equal _ _ => simp [liftFormula]
  | rel _ _ =>
    simp only [liftFormula, Cslib.Logic.FO.FiniteVariable.GenFormula.realize_rel]
    rfl
  | imp _ _ ihφ ihψ =>
    simp only [liftFormula, Cslib.Logic.FO.FiniteVariable.GenFormula.realize_imp, ihφ, ihψ]
  | quant q i _ ih =>
    cases q
    simp only [liftFormula, Cslib.Logic.FO.FiniteVariable.GenFormula.realize_quant,
      Cslib.Logic.FO.FiniteVariable.ExistentialQuant.eval_ex]
    refine exists_congr fun c => (ih _).trans (Eq.to_iff <| congrArg _ <| funext fun j => ?_)
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, (Fin.castLE_injective hvw).ne hj]

/-- Increasing the variable budget preserves `FO^v[arb]` definability. -/
theorem foVarDefinableArb_mono {v w : ℕ} (hvw : v ≤ w)
    {P : ∀ n, SimpleGraph (Fin n) → Prop} :
    FOVarDefinableArb v P → FOVarDefinableArb w P
  | ⟨L, E, φ, numStruct, hfree, hdef⟩ =>
    ⟨L, E, liftFormula hvw φ, numStruct, by rw [freeVars_liftFormula, hfree, Finset.image_empty],
      fun n hn G a => (realize_liftFormula (M := GraphExpansion E (numStruct n) G) hvw φ a).trans
        (hdef n hn G (a ∘ Fin.castLE hvw))⟩

/-! ### `k`-Clique lies in `FO^k[arb]` -/

private theorem freeVars_finFoldr_ex {L : FirstOrder.Language.{0, 0}} {v : ℕ} :
    ∀ (m : ℕ) (f : Fin m → Fin v) (φ : Cslib.Logic.FO.FiniteVariable.Formula L v) (j : Fin v),
      j ∈ (Fin.foldr m (fun i acc => .quant .ex (f i) acc) φ).freeVars ↔
        j ∈ φ.freeVars ∧ j ∉ Set.range f
  | 0, _, _, _ => by simp
  | m + 1, f, φ, j => by
    rw [Fin.foldr_succ, Cslib.Logic.FO.FiniteVariable.GenFormula.freeVars_quant,
      Finset.mem_erase, freeVars_finFoldr_ex m (fun i => f i.succ) φ j]
    exact ⟨fun ⟨hne, hjφ, hnot⟩ => ⟨hjφ, fun ⟨i, hi⟩ =>
        Fin.cases (fun h => hne h.symm) (fun i' h => hnot ⟨i', h⟩) i hi⟩,
      fun ⟨hjφ, hnot⟩ => ⟨fun h => hnot ⟨0, h.symm⟩, hjφ, fun ⟨i', hi'⟩ => hnot ⟨i'.succ, hi'⟩⟩⟩

private theorem freeVars_cliqueFormula (k : ℕ) : (cliqueFormula k).freeVars = ∅ :=
  Finset.ext fun j => by
    rw [cliqueFormula, freeVars_finFoldr_ex k (fun i => i)]
    exact ⟨fun h => absurd ⟨j, rfl⟩ h.2, fun h => absurd h (Finset.notMem_empty _)⟩

/-- `HasClique k` is definable in `FO^k[arb]` (in fact, in pure `FO^k` via `cliqueFormula k`). -/
theorem hasClique_foVarDefinableArb (k : ℕ) : FOVarDefinableArb k (HasClique k) :=
  ⟨Language.graph, Language.adj, cliqueFormula k, fun n => (⊥ : SimpleGraph (Fin n)).structure,
    freeVars_cliqueFormula k, fun _ _ G a =>
      (realize_graphExpansion_graph_iff _ G (cliqueFormula k) a).trans
        (realize_cliqueFormula_iff G k a)⟩

/-! ### Non-definability of `k`-clique in `FO^v[arb]` and strict variable hierarchy -/

/-- No `v`-variable first-order formula — even with arbitrary `n`-dependent numerical relations and
arbitrary `n`-dependent variable assignments — can define `k`-clique when `3 ≤ k` and
`4 * v < k + 1` (after [Rossman2008]). -/
theorem not_realize_hasClique_of_four_mul_lt {k v : ℕ} (hk : 3 ≤ k) (hv : 4 * v < k + 1)
    {L : FirstOrder.Language.{0, 0}} (E : L.Relations 2)
    (φ : Cslib.Logic.FO.FiniteVariable.Formula L v)
    (numStruct : ∀ n, L.Structure (Fin n)) (a : ∀ n, 0 < n → Fin v → Fin n) :
    ¬∀ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)),
      φ.Realize (M := GraphExpansion E (numStruct n) G) (a n hn) ↔ HasClique k n G := by
  intro hreal
  set η : ℝ := (((k : ℝ) + 1) / 4 - (v : ℝ)) / 2
  have hη : 0 < η := by
    dsimp only [η]
    cast_linarith
  obtain ⟨n, hn1, hdom, hlower⟩ := ((eventually_ge_atTop 1).and
    ((((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (formulaSize φ : ℝ)).and
      (clique_size_lower_bound (k := k) (d := andOrDepth φ) (η := η) hk hη))).exists
  obtain ⟨C, hComp, -, hDepth, -, hCost⟩ := exists_circuit_graphExpansion_computes E (numStruct n)
    φ (a n hn1) fun x => (hreal n hn1 (graph x)).trans clique_eq_true_iff.symm
  have hpow : (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) = (n : ℝ) ^ η * (n : ℝ) ^ v := by
    rw [show ((k : ℝ) + 1) / 4 - η = (v : ℝ) + η by
        dsimp only [η]
        ring,
      Real.rpow_add (Nat.cast_pos.mpr hn1), Real.rpow_natCast, mul_comm]
  have hCostR : (C.program.cost Unbounded.andOrCost : ℝ) ≤ (formulaSize φ : ℝ) * (n : ℝ) ^ v := by
    exact_mod_cast hCost
  linarith [hlower C hComp hDepth,
    hCostR.trans ((mul_le_mul_of_nonneg_right hdom (by positivity)).trans_eq hpow.symm)]

/-- `HasClique k` is not definable in `FO^v[arb]` whenever `3 ≤ k` and `4 * v < k + 1`
(after [Rossman2008]). -/
theorem clique_not_foVarDefinable_arb {k v : ℕ} (hk : 3 ≤ k) (hv : 4 * v < k + 1) :
    ¬FOVarDefinableArb v (HasClique k) :=
  fun ⟨_, E, φ, numStruct, _, hdef⟩ => not_realize_hasClique_of_four_mul_lt hk hv E φ numStruct
    (fun _ hn _ => ⟨0, hn⟩) fun n hn G => hdef n hn G (fun _ => ⟨0, hn⟩)

/-- Strict variable hierarchy for `FO^v[arb]` (after [Rossman2008]): for every `v : ℕ`, the class of
graph properties definable in `FO^v[arb]` is strictly contained in `FO^{max 3 (4 * v)}[arb]`,
separated by `HasClique (max 3 (4 * v))`. -/
theorem foVar_arb_ssubset (v : ℕ) :
    {P | FOVarDefinableArb v P} ⊂ {P | FOVarDefinableArb (max 3 (4 * v)) P} :=
  Set.ssubset_iff_subset_ne.mpr ⟨fun _ => foVarDefinableArb_mono (by omega), fun heq =>
    clique_not_foVarDefinable_arb (k := max 3 (4 * v)) (v := v) (by omega) (by omega)
      ((Set.ext_iff.mp heq (HasClique (max 3 (4 * v)))).mpr (hasClique_foVarDefinableArb _))⟩

/-- For every `v ≥ 1`, `FO^v[arb] ⊂ FO^{4 * v}[arb]`, separated by `HasClique (4 * v)`
(after [Rossman2008]). -/
theorem foVar_arb_ssubset_four_mul {v : ℕ} (hv : 1 ≤ v) :
    {P | FOVarDefinableArb v P} ⊂ {P | FOVarDefinableArb (4 * v) P} := by
  simpa only [show max 3 (4 * v) = 4 * v by omega] using foVar_arb_ssubset v

/-- The finite-variable first-order hierarchy with arbitrary numerical relations is infinite and
strict: for every variable bound `v : ℕ`, some strictly larger `w > v` defines strictly more graph
properties (after [Rossman2008]). -/
theorem foVar_arb_strict_hierarchy (v : ℕ) :
    ∃ w : ℕ, v < w ∧ {P | FOVarDefinableArb v P} ⊂ {P | FOVarDefinableArb w P} :=
  ⟨max 3 (4 * v), by omega, foVar_arb_ssubset v⟩

end Cslib.Circuits.Boolean.RossmanClique
