/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Bounds, Composition, Completeness, and Boundaries for String OT

This module equips the unconditional dynamic-SID bit-OT-to-string-OT protocol `stringOTProtocol len`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/Realize.lean`) realizing
`fotFixedLen len` via `stringOTSim len` with explicit concrete security bounds across all four
static corruption patterns (`∅`, `{0}`, `{0, 1}`, `{1}`), honest-run completeness call budgets,
and a corrupted-receiver zero-error impossibility witness:

1. **Exact call budgets (`isBounded_stringOTSim`, `isBounded_stringOTProtocol`):**
   `stringOTSim len` makes at most `8` calls per activation, `(fotFixedLen len).toProtocol` makes
   `0` calls per activation (`fotFixedLen_polyBounded`), and `stringOTProtocol len` makes at most
   `8 * len κ + 3 * κ + 6` calls per activation for an arbitrary length schedule `len`.
2. **Exact `0`-error vs. statistical `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` regimes:**
   Whenever `0 ∈ C ∨ 1 ∉ C` (covering `BothHonest`, `CorruptSender`, and
   `BothCorrupt`), simulation and single/dynamic multi-session composition hold with `0` error.
   Unconditionally across all static corruptions `C` (including `CorruptReceiver` `{1}`), dummy,
   general-adversary (`compSim` call budget `ucCompSimBound 8 (qA κ) = 9 * qA κ + 8`),
   single-session `UC.compose`, and dynamic multi-session `UC.composeDyn` transfers hold with
   explicit `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` and `((b + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` error surfaces.
3. **Call-bounded `Computational.ConcreteWitness` and `ConcreteEmulates`:**
   `Computational.ConcreteProfile.ofCalls`-indexed concrete witnesses and emulation statements
   carrying exact simulator overhead `ucCompSimBound 8 (qA κ)`.
4. **Honest-run completeness non-vacuity & corrupted-receiver `0`-error refutation:**
   `stringOTHonestEnv` achieves success probability `1` in exactly `stringOTCount len κ + 4` queries
   (and fails `stringOTCount len κ + 3`). At `C = {1}` and `len := fun _ => 1`, the `4`-call check
   `stringOTDisjointCheckEnv` and `(9 * κ + 37)`-call recovery test `stringOTDisjointExtractEnv`
   force distinguishing advantage at least `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` against every
   simulator `S`, refuting `0`-error concrete, `EmulatesDummyWithin`, and `RealizesWithin` bounds
   when `C = {1}`.

## Model and scope

All bounds live in this library's statistical, unbounded-local-computation, call-bounded,
static-corruption, pull-only UC port model (`#6043`, `#11047`). Both `ucWithinCalls` and
`Machine.IsBounded` charge `1` per oracle query and private sample along every execution
path. `stringOTSim` is `noncomputable` (sampling from linear fibers and deciding surjectivity
via `Classical.propDecidable`), so no ITM polynomial-time equivalence to `[Canetti2020]` is
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stringOTHonestTest`: `(stringOTCount len κ + 4)`-call honest
  completeness distinguisher.
* `Cslib.Crypto.Protocols.UC.stringOTDisjointCheckEnv`,
  `Cslib.Crypto.Protocols.UC.stringOTDisjointCheckTest`,
  `Cslib.Crypto.Protocols.UC.stringOTDisjointExtractEnv`,
  `Cslib.Crypto.Protocols.UC.stringOTDisjointExtractTest`: `4`-call and `(9 * κ + 37)`-call
  corrupted-receiver witnesses refuting `0`-error simulation at `C = {1}`.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_stringOTSim`,
  `Cslib.Crypto.Protocols.UC.isBounded_stringOTProtocol`: pointwise call-budget bounds.
* `Cslib.Crypto.Protocols.UC.stringOT_exact_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_composeDyn_dummy_indistinguishableWithin`: exact
  `0`-error concrete UC bounds and compositions when `0 ∈ C ∨ 1 ∉ C`.
* `Cslib.Crypto.Protocols.UC.stringOT_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.stringOT_composeDyn_indistinguishableWithin_of_routerBound`,
  `Cslib.Crypto.Protocols.UC.stringOT_composeDyn_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.stringOT_composeDyn_indistinguishableWithin`: unconditional concrete
  `Game.IndistinguishableWithin` realization and composition across all static corruptions.
* `Cslib.Crypto.Protocols.UC.stringOT_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.stringOT_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.stringOT_exact_concreteEmulates`: `Computational.ConcreteWitness` and
  `ConcreteEmulates` packaging.
* `Cslib.Crypto.Protocols.UC.ucWithinCalls_stringOTHonestTest`,
  `Cslib.Crypto.Protocols.UC.not_ucWithinCalls_stringOTHonestTest`,
  `Cslib.Crypto.Protocols.UC.succProbability_stringOTHonestTest_real_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_stringOTHonestTest_ideal_eq_one`: honest completeness
  non-vacuity and query sharpness.
* `Cslib.Crypto.Protocols.UC.exists_corruptReceiver_disjoint_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_indistinguishableWithin_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_realizesWithin_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_stringOT_corruptReceiver_concreteEmulates_of_lt`: universal
  `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` lower bound and `0`-error impossibility for `C = {1}`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987] and
  [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation context; all concrete
  bounds and separations here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.BitString Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped NNReal ENNReal Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.StringOT

/-! ### 1. Pointwise concrete call budgets -/

/-- Exact constant per-activation call budget `8` for `stringOTSim len`. -/
theorem isBounded_stringOTSim (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ((stringOTSim len) κ C).IsBounded 8 := by
  simpa only [Polynomial.eval_ofNat] using stringOTSim_polyBounded len κ C

/-- Pointwise per-activation call budget `8 * len κ + 3 * κ + 6` for `stringOTProtocol len`,
holding for an arbitrary length schedule `len : ℕ → ℕ`. -/
theorem isBounded_stringOTProtocol (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTProtocol len κ C).IsBounded (8 * len κ + 3 * κ + 6) := by
  have hhyb : stringOTHybrid (fun _ => len κ) κ C = stringOTHybrid len κ C := rfl
  have hbound : ((stringOTProtocol (fun _ => len κ)) κ C).IsBounded (8 * len κ + 3 * κ + 6) := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat] using
      stringOTProtocol_polyBounded (len := fun _ => len κ) (pLen := Polynomial.C (len κ))
        (fun _ => by simp) κ C
  simpa only [stringOTProtocol, composeDyn, hhyb] using hbound

/-! ### 2. Two-regime concrete UC security (`Game.IndistinguishableWithin`) -/

/-- Exact `0`-error dummy concrete realization over any resource predicate restricting
`test.corrupted` to `(0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted` (covering
`C = ∅`, `{0}`, and `{0, 1}`). -/
theorem stringOT_exact_dummy_indistinguishableWithin (len : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (stringOTProtocol len))
      (ucGame (fotFixedLen len).toProtocol (stringOTSim len))
      Within (fun _ _ => 0) := by
  intro κ r test htest
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (hC κ r test htest)
    test.env κ test.aux, Game.advantage_self]

/-- Exact `0`-error general-adversary concrete realization over any `Within` enforcing
`0 ∈ C ∨ 1 ∉ C`, for any adversary `A` of call budget `qA κ` and simulator
`compSim (stringOTSim len) A` of call budget `ucCompSimBound 8 (qA κ) = qA κ * 9 + 8`. -/
theorem stringOT_exact_indistinguishableWithin (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR →
      Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    (∀ κ C, ((compSim (stringOTSim len) A) κ C).IsBounded (ucCompSimBound 8 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (stringOTProtocol len) A)
        (ucGame (fotFixedLen len).toProtocol (compSim (stringOTSim len) A))
        Within (fun _ _ => 0) :=
  ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A hC
      (stringOT_exact_dummy_indistinguishableWithin len
        (Within := fun _ (_ : Resource) test =>
          (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
        fun _ _ _ h => h)⟩

/-- Exact `0`-error single-session dummy `UC.compose` transfer over any `Within` enforcing
`0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_compose_dummy_indistinguishableWithin {In Out NetQ NetR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ (stringOTProtocol len)))
      (ucGame (UC.compose ρ (fotFixedLen len).toProtocol) (hybridSim (stringOTSim len)))
      Within (fun _ _ => 0) :=
  compose_dummy_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) hC
    (stringOT_exact_dummy_indistinguishableWithin len
      (Within := fun _ (_ : Resource) test =>
        (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
      fun _ _ _ h => h)

/-- Exact `0`-error single-session general-adversary `UC.compose` transfer over any `Within`
enforcing `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_compose_indistinguishableWithin {In Out NetQ NetR AdvQ AdvR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop}
    (hC : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) :
    (∀ κ C, ((compSim (hybridSim (stringOTSim len)) A) κ C).IsBounded
        (ucCompSimBound 9 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ (stringOTProtocol len)) A)
        (ucGame (UC.compose ρ (fotFixedLen len).toProtocol)
          (compSim (hybridSim (stringOTSim len)) A))
        Within (fun _ _ => 0) :=
  ⟨fun κ C => (hA κ C).comp (hybridSim_isBounded_at (isBounded_stringOTSim len κ C)),
    compose_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A hC
      (stringOT_exact_dummy_indistinguishableWithin len
        (Within := fun _ (_ : Resource) test =>
          (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)
        fun _ _ _ h => h)⟩

/-- Exact `0`-error dynamic multi-session (`composeDyn`) dummy transfer over any `Within`
enforcing `StaticDynRouterWithin ρ` and `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_composeDyn_dummy_indistinguishableWithin {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {Within : ℕ → ℕ → UCTest 2 In Out
      (RoutedNetQ 2 In (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop}
    (hWithin : ∀ κ b test, Within κ b test →
      StaticDynRouterWithin ρ κ b test ∧
        ((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted)) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (stringOTProtocol len)))
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol) (dynHybridSim (stringOTSim len)))
      Within (fun _ _ => 0) := by
  intro κ b test htest
  obtain ⟨hb, hC⟩ := hWithin κ b test htest
  refine (advantage_composeDyn_le_sum ρ (stringOTProtocol len) (fotFixedLen len).toProtocol
    (stringOTSim len) test.corrupted test.env κ test.aux hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage (stringOTProtocol len) (fotFixedLen len).toProtocol
          (dummyAdversary 2 _ _) (stringOTSim len) test.corrupted
          (dynSessionHopEnv test.corrupted ρ (stringOTProtocol len)
            (fotFixedLen len).toProtocol (stringOTSim len) test.env κ test.aux b j)
          κ test.aux
      ≤ ∑ _j : Fin (b + 1), (0 : ℝ≥0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [advantage, eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC,
          Game.advantage_self]
    _ = 0 := by simp

/-- Unconditional concrete dummy realization within `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all static
corruptions `C : Finset (Fin 2)` and arbitrary `(Resource, Within)`. -/
theorem stringOT_dummy_indistinguishableWithin (len : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (stringOTProtocol len))
      (ucGame (fotFixedLen len).toProtocol (stringOTSim len))
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro κ _ test _
  exact advantage_stringOT_dummy_le len test.corrupted test.env κ test.aux

/-- Unconditional concrete general-adversary realization within `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all
static corruptions `C`, with simulator `compSim (stringOTSim len) A` of call budget
`ucCompSimBound 8 (qA κ) = qA κ * 9 + 8`. -/
theorem stringOT_indistinguishableWithin (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR →
      Prop} :
    (∀ κ C, ((compSim (stringOTSim len) A) κ C).IsBounded (ucCompSimBound 8 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (stringOTProtocol len) A)
        (ucGame (fotFixedLen len).toProtocol (compSim (stringOTSim len) A))
        Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
      (fun _ _ _ _ => trivial)
      (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True))⟩

/-- Unconditional single-session dummy `UC.compose` concrete realization within
`(2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem stringOT_compose_dummy_indistinguishableWithin {In Out NetQ NetR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ (stringOTProtocol len)))
      (ucGame (UC.compose ρ (fotFixedLen len).toProtocol) (hybridSim (stringOTSim len)))
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  compose_dummy_indistinguishableWithin_of_transfer (mapRes := fun _ r => r)
    (fun _ _ _ _ => trivial)
    (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True))

/-- Unconditional single-session general-adversary `UC.compose` concrete realization within
`(2 : ℝ≥0)⁻¹ ^ (κ + 1)`, with simulator `compSim (hybridSim (stringOTSim len)) A` of call budget
`ucCompSimBound 9 (qA κ) = qA κ * 10 + 9`. -/
theorem stringOT_compose_indistinguishableWithin {In Out NetQ NetR AdvQ AdvR : Type}
    (len : ℕ → ℕ)
    (ρ : HybridProtocol 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop} :
    (∀ κ C, ((compSim (hybridSim (stringOTSim len)) A) κ C).IsBounded
        (ucCompSimBound 9 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose ρ (stringOTProtocol len)) A)
        (ucGame (UC.compose ρ (fotFixedLen len).toProtocol)
          (compSim (hybridSim (stringOTSim len)) A))
        Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨fun κ C => (hA κ C).comp (hybridSim_isBounded_at (isBounded_stringOTSim len κ C)),
    compose_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
      (fun _ _ _ _ => trivial)
      (stringOT_dummy_indistinguishableWithin len (Within := fun _ _ _ => True))⟩

/-- Router-call-bounded concrete dynamic multi-session (`composeDyn`) realization across all static
corruptions, with linear session factor `((b + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem stringOT_composeDyn_indistinguishableWithin_of_routerBound {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool))) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (stringOTProtocol len)))
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol) (dynHybridSim (stringOTSim len)))
      (StaticDynRouterWithin ρ)
      (fun κ b => ((b + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  indistinguishableWithin_composeDyn_dummy_of_routerBound
    (isBounded_stringOTProtocol len) (fotFixedLen_isBounded len) (isBounded_stringOTSim len)
    (stringOT_dummy_indistinguishableWithin len)

/-- Concrete dummy dynamic multi-session (`composeDyn`) realization under `ucWithinCalls`
against an outer hybrid of call budget `qρ κ`. -/
theorem stringOT_composeDyn_indistinguishableWithin_dummy {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    {qρ : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (stringOTProtocol len)))
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol) (dynHybridSim (stringOTSim len)))
      ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  indistinguishableWithin_composeDyn_dummy
    hρ (isBounded_stringOTProtocol len) (fotFixedLen_isBounded len) (isBounded_stringOTSim len)
    (stringOT_dummy_indistinguishableWithin len)

/-- Concrete general-adversary dynamic multi-session (`composeDyn`) realization under
`ucWithinCalls` against an outer hybrid of budget `qρ κ` and an adversary of budget `qA κ`. -/
theorem stringOT_composeDyn_indistinguishableWithin {SID In Out NetQ NetR AdvQ AdvR : Type}
    [DecidableEq SID] (len : ℕ → ℕ)
    (ρ : DynHybridProtocol SID 2 In Out NetQ NetR (OTInput (List Bool)) (OTOutput (List Bool)))
    (A : ExecAdversary 2 In Out
      (DynNetQ SID NetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ))
      (NetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) AdvQ AdvR)
    {qρ qA : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρ (stringOTProtocol len)) A)
      (ucGame (composeDyn ρ (fotFixedLen len).toProtocol)
        (compSim (dynHybridSim (stringOTSim len)) A))
      ucWithinCalls
      (fun κ qZ =>
        ((ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  indistinguishableWithin_composeDyn A
    hρ (isBounded_stringOTProtocol len) (fotFixedLen_isBounded len) (isBounded_stringOTSim len) hA
    (stringOT_dummy_indistinguishableWithin len)

/-! ### 3. Call-bounded `Computational.ConcreteWitness` and `ConcreteEmulates` -/

/-- Unconditional `Computational.ConcreteWitness` for `stringOTProtocol len` realizing
`fotFixedLen len` against any `qA`-bounded adversary `A`, carrying simulator budget
`ucCompSimBound 8 (qA κ)` and error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem stringOT_concreteWitness (len : ℕ → ℕ) {AdvQ AdvR : Type}
    {qA : ℕ → ℕ} {corruptPred : Finset (Fin 2) → Prop}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      A (compSim (stringOTSim len) A)
      (fun _ qZ => qZ) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  refine ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    fun _ _ _ _ _ h => h, fun κ _ C Z draw _ => ?_⟩
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => ?_
  rw [exec_eq_exec_dummy (stringOTProtocol len) A C Z κ z, exec_compSim]
  exact advantage_stringOT_dummy_le len C (absorbAdversary C A Z) κ z

/-- Unconditional `Computational.ConcreteEmulates` of `fotFixedLen len` by `stringOTProtocol len`
across all static corruption sets `C : Finset (Fin 2)`. -/
theorem stringOT_concreteEmulates (len : ℕ → ℕ) (qA : ℕ → ℕ) {AdvQ AdvR : Type}
    (corruptPred : Finset (Fin 2) → Prop := fun _ => True) :
    Computational.ConcreteEmulates (Q := AdvQ) (R := AdvR)
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (fun _ qZ => qZ) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨_, stringOT_concreteWitness len hA⟩

/-- Zero-error `Computational.ConcreteWitness` whenever `corruptPred` enforces `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_concreteWitness (len : ℕ → ℕ) {AdvQ AdvR : Type}
    {qA : ℕ → ℕ} {corruptPred : Finset (Fin 2) → Prop}
    (hC : ∀ C, corruptPred C → (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      A (compSim (stringOTSim len) A)
      (fun _ qZ => qZ) (fun _ _ => 0) := by
  refine ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C),
    fun _ _ _ _ _ h => h, fun κ _ C Z draw hT => ?_⟩
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => ?_
  rw [exec_eq_exec_dummy (stringOTProtocol len) A C Z κ z, exec_compSim,
    eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (hC C hT.1), Game.advantage_self]

/-- Zero-error `Computational.ConcreteEmulates` whenever `corruptPred` enforces `0 ∈ C ∨ 1 ∉ C`. -/
theorem stringOT_exact_concreteEmulates (len : ℕ → ℕ) (qA : ℕ → ℕ) {AdvQ AdvR : Type}
    {corruptPred : Finset (Fin 2) → Prop}
    (hC : ∀ C, corruptPred C → (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) :
    Computational.ConcreteEmulates (Q := AdvQ) (R := AdvR)
      (Computational.ConcreteProfile.ofCalls qA corruptPred)
      (Computational.ConcreteProfile.ofCalls (fun κ => ucCompSimBound 8 (qA κ)) corruptPred)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (fun _ qZ => qZ) (fun _ _ => 0) :=
  fun _ hA => ⟨_, stringOT_exact_concreteWitness len hC hA⟩

/-! ### 4. Honest-run completeness non-vacuity and query sharpness -/

/-- `UCTest` bundling `stringOTHonestEnv len msgs b` with empty corruption set `∅`. -/
@[expose] def stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool)) (b : Bool)
    (z : List Bool) :
    UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  ⟨∅, stringOTHonestEnv len msgs b, z⟩

private theorem stringOTDeliverSubLoop_isQueryBounded :
    ∀ k, OracleComp.IsQueryBounded (stringOTDeliverSubLoop k) k
  | 0 => OracleComp.IsCostBounded.pure () 0
  | k + 1 =>
    (stringOTDeliverSubLoop_isQueryBounded k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem stringOTDeliverSubLoop_bind_queryBound {α : Type} :
    ∀ (k : ℕ) (cont : Unit → ProbOracleComp StringOTExecSpec α) {q : ℕ},
      OracleComp.IsQueryBounded (stringOTDeliverSubLoop k >>= cont) q →
      k ≤ q ∧ OracleComp.IsQueryBounded (cont ()) (q - k)
  | 0, cont, _, h => ⟨Nat.zero_le _, by simpa [stringOTDeliverSubLoop] using h⟩
  | k + 1, cont, q, h => by
    change OracleComp.IsQueryBounded
      ((stringOTDeliverSubLoop k >>= fun _ =>
        queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
          (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
          (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
          (.inr (.sub k (.inr .deliver))) >>= fun _ => pure ()) >>= cont) q at h
    rw [bind_assoc] at h
    obtain ⟨hk, hrest⟩ := stringOTDeliverSubLoop_bind_queryBound k _ h
    rw [bind_assoc, pure_bind] at hrest
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hrest
    exact ⟨by omega, by simpa [Nat.sub_sub] using hcont (.inr (.inr (.inr .ack)))⟩

/-- `stringOTHonestTest len msgs b z` satisfies `ucWithinCalls` at budget
`stringOTCount len κ + 4 = 8 * len κ + 3 * κ + 7`. -/
theorem ucWithinCalls_stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool))
    (b : Bool) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ (stringOTCount len κ + 4) (stringOTHonestTest len msgs b z) := by
  dsimp only [ucWithinCalls, stringOTHonestTest, stringOTHonestEnv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (stringOTDeliverSubLoop_isQueryBounded (stringOTCount len κ)).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- Query-budget sharpness for `stringOTHonestTest`: `stringOTHonestEnv` fails `ucWithinCalls` at
`stringOTCount len κ + 3`. -/
theorem not_ucWithinCalls_stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool))
    (b : Bool) (z : List Bool) (κ : ℕ) :
    ¬ ucWithinCalls κ (stringOTCount len κ + 3) (stringOTHonestTest len msgs b z) := by
  intro h
  dsimp only [ucWithinCalls, stringOTHonestTest, stringOTHonestEnv] at h
  obtain ⟨_, h1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  obtain ⟨_, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (h1 none)
  obtain ⟨hle, h3⟩ := stringOTDeliverSubLoop_bind_queryBound (stringOTCount len κ) _ (h2 none)
  obtain ⟨_, h4⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h3
  obtain ⟨hlast, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (h4 (.inr (.inl (.cipher none))))
  change 1 ≤ stringOTCount len κ + 3 - 1 - 1 - stringOTCount len κ - 1 at hlast
  omega

/-- Honest-run completeness non-vacuity on `stringOTProtocol len`: success probability is `1`. -/
theorem succProbability_stringOTHonestTest_real_eq_one (len : ℕ → ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool) (z : List Bool) (κ : ℕ) :
    Game.succProbability (ucDummyGame (stringOTProtocol len)
      (stringOTHonestTest len msgs b z) κ) = 1 :=
  Game.succProbability_eq_one_iff.mpr
    (eval_exec_stringOTHonestEnv len msgs b κ z)

/-- Honest-run completeness non-vacuity on ideal `(fotFixedLen len, stringOTSim len)`: success
probability is `1`. -/
theorem succProbability_stringOTHonestTest_ideal_eq_one (len : ℕ → ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool) (z : List Bool) (κ : ℕ) :
    Game.succProbability (ucGame (fotFixedLen len).toProtocol (stringOTSim len)
      (stringOTHonestTest len msgs b z) κ) = 1 :=
  Game.succProbability_eq_one_iff.mpr
    ((eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (Or.inr (Finset.notMem_empty 1))
      (stringOTHonestEnv len msgs b) κ z).symm.trans (eval_exec_stringOTHonestEnv len msgs b κ z))

/-! ### 5. Corrupted-receiver (`C = {1}`) zero-error impossibility -/

/-- Check whether `r` carries a wire ciphertext whose `M`-bit hash seeds `seed0` and `seed1` are
both length `M` (with `1`-bit ciphertexts `ct0`, `ct1`) and pointwise disjoint
(`!(seed0[t] && seed1[t])`). -/
private def disjointCipher (M : ℕ) :
    RoutedNetR (OTOutput (List Bool)) StringOTCompNetR → Bool
  | .inr (.inl (.cipher (some c))) =>
    decide (c.seed0.length = M ∧ c.seed1.length = M ∧ c.ct0.length = 1 ∧ c.ct1.length = 1 ∧
      ∀ t : Fin M, !(c.seed0.getD t.val false && c.seed1.getD t.val false))
  | _ => false

private def recoverStepProg (M : ℕ) (c : StringOTCipher) (k : ℕ) :
    ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) Bool := do
  let b := if k = 0 then false else if k ≤ M then c.seed1.getD (k - 1) false else true
  let _ ← queryNet (NetQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (NetR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (.inr (.sub k (.inl (1, .choose b))))
  let _ ← queryNet (NetQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (NetR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (.inr (.sub k (.inr .deliver)))
  let rep ← queryNet (NetQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (NetR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (.inr (.sub k (.inl (1, .query))))
  return match rep with
    | .inr (.inr (.inl (some (.delivered bit)))) => bit
    | _ => false

/-- Interactive recovery loop driving sub-OT sessions `0, …, k - 1` over `netSpec` under
corrupted receiver `C = {1}`, collecting the `k` delivered receiver bits. -/
private def stringOTRecoverLoop (M : ℕ) (c : StringOTCipher) :
    ℕ → ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) (List Bool)
  | 0 => pure []
  | k + 1 => do
    let bits ← stringOTRecoverLoop M c k
    let bit ← recoverStepProg M c k
    return bits ++ [bit]

/-- Network-only extraction tail: when `r` carries a disjoint cipher, recover `M + 2` sub-OT bits
and unmask `(ct0, ct1)` via `maskMsg`. -/
private def stringOTExtractTail (κ : ℕ)
    (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :
    ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) (Option (Bool × Bool)) :=
  match r with
  | .inr (.inl (.cipher (some c))) =>
    let M := 3 * κ + 9
    if disjointCipher M r then do
      let bits ← stringOTRecoverLoop M c (M + 2)
      return some
        ((maskMsg false 1 M c.ct0 c.seed0 bits).getD 0 false,
         (maskMsg true 1 M c.ct1 c.seed1 bits).getD 0 false)
    else pure none
  | _ => pure none

/-- Shared `4`-call corrupted-receiver prefix sampling fresh uniform `(m₀, m₁)`, submitting
`⟨[m₀], [m₁]⟩` to honest sender `0`, and triggering `deliverCipher`. -/
private noncomputable def stringOTDisjointPrefix :
    ProbOracleComp StringOTExecSpec
      (Bool × Bool × RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := do
  let m0 ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let m1 ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let _ ← queryParty (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
    (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    0 (.send ⟨[m0], [m1]⟩)
  let r ← queryAdv (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
    (AdvQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (AdvR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    (.inr (.outer .deliverCipher))
  return (m0, m1, r)

/-- `4`-call environment testing whether `deliverCipher` emits pointwise disjoint `M`-bit seeds
(`M = 3 * κ + 9`, `len = fun _ => 1`). -/
noncomputable def stringOTDisjointCheckEnv (κ : ℕ) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun _ _ => do
  let (_, _, r) ← stringOTDisjointPrefix
  return disjointCipher (3 * κ + 9) r

/-- `UCTest` pairing `C = {1}` with `stringOTDisjointCheckEnv κ`. -/
noncomputable def stringOTDisjointCheckTest (κ : ℕ) (z : List Bool) :
    UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  ⟨{1}, stringOTDisjointCheckEnv κ, z⟩

/-- `(9 * κ + 37)`-call environment that checks `disjointCipher (3 * κ + 9) r` and, when
disjoint, reconstructs both bits `(g₀, g₁)` via `stringOTRecoverLoop` and tests
`g₀ = m₀ ∧ g₁ = m₁`. -/
noncomputable def stringOTDisjointExtractEnv (κ : ℕ) :
    Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) := fun _ _ => do
  let (m0, m1, r) ← stringOTDisjointPrefix
  let res ← liftNet (stringOTExtractTail κ r)
  return otGuessMatch m0 m1 res

/-- `UCTest` pairing `C = {1}` with `stringOTDisjointExtractEnv κ`. -/
noncomputable def stringOTDisjointExtractTest (κ : ℕ) (z : List Bool) :
    UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
  ⟨{1}, stringOTDisjointExtractEnv κ, z⟩

private theorem stringOTRecoverLoop_isQueryBounded (M : ℕ) (c : StringOTCipher) :
    ∀ k, OracleComp.IsQueryBounded (stringOTRecoverLoop M c k) (3 * k)
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 =>
    ((stringOTRecoverLoop_isQueryBounded M c k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

private theorem stringOTDisjointPrefix_isQueryBounded :
    OracleComp.IsQueryBounded stringOTDisjointPrefix 4 := by
  have hbool : OracleComp.IsQueryBounded (ProbComp.uniform Bool) 1 := by
    dsimp only [OracleComp.IsQueryBounded]
    rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query _
  dsimp only [stringOTDisjointPrefix]
  exact ((Machine.isQueryBounded_sample hbool).bind fun _ =>
    (Machine.isQueryBounded_sample hbool).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- `stringOTDisjointCheckTest` uses at most `4` calls/samples. -/
theorem ucWithinCalls_stringOTDisjointCheckTest (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 4 (stringOTDisjointCheckTest κ z) :=
  (stringOTDisjointPrefix_isQueryBounded.bind_pure).mono (by omega)

/-- `stringOTDisjointExtractTest` uses at most `9 * κ + 37` calls/samples. -/
theorem ucWithinCalls_stringOTDisjointExtractTest (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ (9 * κ + 37) (stringOTDisjointExtractTest κ z) := by
  have htail (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :
      OracleComp.IsQueryBounded
        (liftNet (n := 2) (In := OTInput (List Bool)) (Out := OTOutput (List Bool))
          (stringOTExtractTail κ r)) (9 * κ + 33) := by
    refine Machine.isQueryBounded_liftRightProgram _ ?_
    dsimp only [stringOTExtractTail]
    rcases r with _ | (rc | _)
    · exact OracleComp.IsCostBounded.pure _ _
    · cases rc with
      | ack => exact OracleComp.IsCostBounded.pure _ _
      | cipher oc =>
        cases oc with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some c =>
          dsimp only
          split_ifs
          · exact ((stringOTRecoverLoop_isQueryBounded (3 * κ + 9) c (3 * κ + 11)).bind_pure).mono
              (by omega)
          · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
  dsimp only [ucWithinCalls, stringOTDisjointExtractTest, stringOTDisjointExtractEnv]
  exact (stringOTDisjointPrefix_isQueryBounded.bind fun (_, _, r) => (htail r).bind_pure).mono
    (by omega)

/-! ### 5a. Real-world `(3 / 4) ^ (3 * κ + 9)` evaluation for `C = {1}` -/

section RealDisjointLowerBound

private theorem realRun_stringOTDisjointPrefix {α : Type} (κ : ℕ)
    (cont : Bool × Bool × RoutedNetR (OTOutput (List Bool)) StringOTCompNetR →
      ProbOracleComp StringOTExecSpec α) :
    realRun (fun _ => 1) κ {1} (stringOTDisjointPrefix >>= cont) ({}, fun _ => {}) =
      (PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
      (uniformList (3 * κ + 11)).bind fun r0 =>
      (uniformList (3 * κ + 11)).bind fun r1 =>
      (uniformList (3 * κ + 9)).bind fun seed0 =>
      (uniformList (3 * κ + 9)).bind fun seed1 =>
        let M := 3 * κ + 9
        let c : StringOTCipher :=
          { seed0, seed1
            ct0 := maskMsg false 1 M [m0] seed0 r0
            ct1 := maskMsg true 1 M [m1] seed1 r1 }
        let sH : StringOTState :=
          { sender :=
              { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
                masks := some (r0, r1)
                sentCipher := some c } }
        realRun (fun _ => 1) κ {1}
          (cont (m0, m1, .inr (.inl (.cipher (some c)))))
          (sH, sendSubState r0 r1 (3 * κ + 11) (fun _ => {})) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1mem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
  have hM : stringOTHashInput (fun _ => 1) κ = 3 * κ + 9 := by grind
  have hN : stringOTCount (fun _ => 1) κ = 3 * κ + 11 := by grind
  dsimp only [stringOTDisjointPrefix, queryParty, queryAdv]
  simp only [bind_assoc, pure_bind, realRun_sample_bind, stringot_simps]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun m1 _ => ?_
  rw [realRun_query_bind, realStep_party0_send_of_none (fun _ => 1) κ h0 ⟨[m0], [m1]⟩ rfl, hN]
  simp only [uniformList, stringot_simps]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun p0 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun p1 _ => ?_
  rw [realRun_query_bind, realStep_outer_deliverCipher_active (len := fun _ => 1) κ h0 rfl rfl rfl,
    one_mul, hM]
  simp only [h1mem, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    uniformList, stringot_simps, fitOTMessages_eq (l := 1) (msgs := ⟨[m0], [m1]⟩) rfl rfl,
    Fin.isValue]

private theorem prob_uniformList_disjoint (M : ℕ) :
    ((uniformList M).bind fun s0 =>
      (uniformList M).bind fun s1 =>
        PMF.pure (decide (s0.length = M ∧ s1.length = M ∧
          ∀ t : Fin M, !(s0.getD t.val false && s1.getD t.val false)))) true =
      ((3 : ℝ≥0∞) / 4) ^ M := by
  have hlaw : ((uniformList M).bind fun s0 => (uniformList M).bind fun s1 =>
        PMF.pure (decide (s0.length = M ∧ s1.length = M ∧
          ∀ t : Fin M, !(s0.getD t.val false && s1.getD t.val false)))) =
      (PMF.uniformOfFintype (BitString M × BitString M)).map
        fun p => decide (∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true)) := by
    dsimp only [uniformList]
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p0 _ => ?_
    dsimp only [Function.comp_def]
    rw [PMF.bind_map, ← PMF.bind_pure_comp, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p1 _ => ?_
    simp only [List.length_ofFn, true_and, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, Fin.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    exact congrArg PMF.pure (decide_eq_decide.mpr
      (forall_congr' fun t => by cases p0 t <;> cases p1 t <;> simp))
  rw [hlaw, PMF.map_apply, tsum_fintype]
  have hfilt : (Finset.univ.filter fun p : BitString M × BitString M =>
      true = decide (∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true))).card = 3 ^ M := by
    rw [Finset.filter_congr fun _ _ => eq_comm]
    simpa only [decide_eq_true_eq] using card_disjoint_bitPair M
  simp only [PMF.uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [hfilt, ← mul_pow, show (2 * 2 : ℕ) = 4 by norm_num, ENNReal.div_eq_inv_mul]
  push_cast
  rw [mul_pow, ENNReal.inv_pow, mul_comm]

private def recoveredBit (M : ℕ) (c : StringOTCipher) (r0 r1 : List Bool) (k : ℕ) : Bool :=
  if k = 0 then r0.getD 0 false
  else if k ≤ M then (if c.seed1.getD (k - 1) false then r1.getD k false else r0.getD k false)
  else r1.getD k false

private def recoveredBits (M : ℕ) (c : StringOTCipher) (r0 r1 : List Bool) (k : ℕ) :
    List Bool :=
  (List.range k).map (recoveredBit M c r0 r1)

private theorem unmask_recoveredBits (b : Bool) (M : ℕ) (m0 m1 : Bool)
    (r0 r1 seed0 seed1 : List Bool) (hr0 : r0.length = M + 2) (hr1 : r1.length = M + 2)
    (hdisj : ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)) :
    let c : StringOTCipher :=
      { seed0, seed1, ct0 := maskMsg false 1 M [m0] seed0 r0,
        ct1 := maskMsg true 1 M [m1] seed1 r1 }
    (maskMsg b 1 M (c.ct b) (c.seed b) (recoveredBits M c r0 r1 (M + 2))).getD 0 false =
      if b then m1 else m0 := by
  intro c
  let bits := recoveredBits M c r0 r1 (M + 2)
  have hrb : (if b then r1 else r0).length = 2 * 1 + M := by
    cases b <;> simp [hr0, hr1] <;> omega
  have hhash :
      LinearHash.hash (branchMat b 1 M (block (ofList (1 * M) (c.seed b))))
        (ofList (2 * 1 + M) bits) =
      LinearHash.hash (branchMat b 1 M (block (ofList (1 * M) (c.seed b))))
        (ofList (2 * 1 + M) (if b then r1 else r0)) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [LinearHash.hash, LinearHash.hash, branchMat_dotProduct, branchMat_dotProduct]
    simp only [Fin.val_zero]
    have hhead :
        (if b then (ofList (2 * 1 + M) bits) ⟨1 + M + 0, by omega⟩
         else (ofList (2 * 1 + M) bits) ⟨0, by omega⟩) =
        (if b then (ofList (2 * 1 + M) (if b then r1 else r0)) ⟨1 + M + 0, by omega⟩
         else (ofList (2 * 1 + M) (if b then r1 else r0)) ⟨0, by omega⟩) := by
      cases b <;> simp [bits, recoveredBits, recoveredBit, ofList, List.getD_eq_getElem?_getD,
        show ¬ M + 1 ≤ M by omega, Nat.add_comm]
    have hmid :
        ((block (ofList (1 * M) (c.seed b))) 0) ⬝ᵥ
          (fun t : Fin M => (ofList (2 * 1 + M) bits) ⟨1 + t.val, by omega⟩) =
        ((block (ofList (1 * M) (c.seed b))) 0) ⬝ᵥ
          (fun t : Fin M =>
            (ofList (2 * 1 + M) (if b then r1 else r0)) ⟨1 + t.val, by omega⟩) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hdt := hdisj t
      dsimp only [bits, recoveredBits, block, ofList]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        show 1 + t.val < M + 2 by omega, Option.map_some, Option.getD_some, recoveredBit,
        show 1 + t.val ≠ 0 by omega, ↓reduceIte, show 1 + t.val ≤ M by omega,
        Nat.add_sub_cancel_left]
      simp only [List.getD_eq_getElem?_getD] at hdt
      cases b <;> cases h0t : seed0[t.val]?.getD false <;> cases h1t : seed1[t.val]?.getD false <;>
        simp_all [c, StringOTCipher.seed, Bool.mul_eq_and]
    rw [hhead, hmid]
  have hm : maskMsg b 1 M (c.ct b) (c.seed b) bits = [if b then m1 else m0] := by
    rw [← BitString.ofFn_ofList (by simp [bits, recoveredBits]; omega : bits.length = 2 * 1 + M),
      maskMsg_ofFn, hhash, ← maskMsg_ofFn, BitString.ofFn_ofList hrb]
    simpa [ofList] using (by cases b <;> exact maskMsg_maskMsg _ 1 M _ _ _ :
      maskMsg b 1 M (c.ct b) (c.seed b) (if b then r1 else r0) =
        List.ofFn (ofList 1 [if b then m1 else m0]))
  rw [hm]
  rfl

private def recoverSubAfter (M : ℕ) (c : StringOTCipher) (r0 r1 : List Bool) (k sid : ℕ) :
    OTState Bool :=
  if sid < k then
    let b := if sid = 0 then false else if sid ≤ M then c.seed1.getD (sid - 1) false else true
    { senderMsgs := some ⟨r0.getD sid false, r1.getD sid false⟩
      receiverChoice := some b
      delivered := true }
  else sendSubState r0 r1 (M + 2) (fun _ => {}) sid

private theorem real_stringOTRecoverStep (κ k : ℕ) (c : StringOTCipher) (sH : StringOTState)
    (r0 r1 : List Bool) (hlt : k < 3 * κ + 11) :
    let M := 3 * κ + 9
    realRun (fun _ => 1) κ {1} (liftNet (recoverStepProg M c k))
        (sH, recoverSubAfter M c r0 r1 k) =
      PMF.pure (recoveredBit M c r0 r1 k, (sH, recoverSubAfter M c r0 r1 (k + 1))) := by
  intro M
  let b := if k = 0 then false else if k ≤ M then c.seed1.getD (k - 1) false else true
  let q0 : StringOTExecQ := .inr (.inr (.sub k (.inl (1, .choose b))))
  let q1 : StringOTExecQ := .inr (.inr (.sub k (.inr .deliver)))
  let q2 : StringOTExecQ := .inr (.inr (.sub k (.inl (1, .query))))
  let s1 : StringOTState × (ℕ → OTState Bool) :=
    (sH, Function.update (recoverSubAfter M c r0 r1 k) k
      { senderMsgs := some ⟨r0.getD k false, r1.getD k false⟩, receiverChoice := some b })
  let s2 : StringOTState × (ℕ → OTState Bool) :=
    (sH, Function.update s1.2 k
      { senderMsgs := some ⟨r0.getD k false, r1.getD k false⟩
        receiverChoice := some b, delivered := true })
  have hstep1 : realStep (fun _ => 1) κ {1} q0 (sH, recoverSubAfter M c r0 r1 k) =
      PMF.pure (.inr (.inr (.inl none)), s1) := by
    rw [realStep_sub]
    simp [routedPure, recoverSubAfter, sendSubState, M, hlt, fotBoolInput, s1]
  have hstep2 : realStep (fun _ => 1) κ {1} q1 s1 = PMF.pure (.inr (.inr (.inr .ack)), s2) :=
    (realStep_sub _ _ _ _ _ _).trans (by simp [routedPure, fotBoolBackdoor, s1, s2])
  have hstep3 : realStep (fun _ => 1) κ {1} q2 s2 =
      PMF.pure (.inr (.inr (.inl (some (.delivered (recoveredBit M c r0 r1 k))))), s2) := by
    rw [realStep_sub]
    simp only [routedPure, fotBoolInput, OTState.receiverOutput, OTMessages.select, s2,
      recoveredBit, b, List.getD_eq_getElem?_getD]
    by_cases hk0 : k = 0 <;> by_cases hkM : k ≤ M <;> simp [hk0, hkM]
  simp only [recoverStepProg, liftNet, Machine.liftRightProgram_bind,
    Machine.liftRightProgram_query, Machine.liftRightProgram_pure, queryNet]
  rw [realRun_query_bind, hstep1, PMF.pure_bind, realRun_query_bind, hstep2, PMF.pure_bind,
    realRun_query_bind, hstep3, PMF.pure_bind, realRun_pure]
  refine congrArg (fun st => PMF.pure (recoveredBit M c r0 r1 k, st))
    (Prod.ext rfl (funext fun sid => ?_))
  by_cases hsk : sid = k
  · subst hsk
    simp [s2, s1, recoverSubAfter, b]
  · simp only [s2, s1, Function.update_of_ne hsk, recoverSubAfter]
    grind

private theorem realRun_stringOTRecoverLoop (κ : ℕ) (c : StringOTCipher) (sH : StringOTState)
    (r0 r1 : List Bool) :
    let M := 3 * κ + 9
    ∀ k ≤ M + 2,
      realRun (fun _ => 1) κ {1} (liftNet (stringOTRecoverLoop M c k))
          (sH, sendSubState r0 r1 (M + 2) (fun _ => {})) =
        PMF.pure (recoveredBits M c r0 r1 k, (sH, recoverSubAfter M c r0 r1 k)) := by
  intro M k hk
  induction k with
  | zero =>
    have hsub : recoverSubAfter M c r0 r1 0 = sendSubState r0 r1 (M + 2) (fun _ => {}) :=
      funext fun sid => by simp [recoverSubAfter]
    rw [stringOTRecoverLoop, liftNet, Machine.liftRightProgram_pure, recoveredBits,
      List.range_zero, List.map_nil, hsub, realRun_pure]
  | succ k ih =>
    simp only [stringOTRecoverLoop, liftNet, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_pure, realRun_bind, ih (by omega),
      real_stringOTRecoverStep κ k c sH r0 r1 (by omega), realRun_pure, stringot_simps,
      M, recoveredBits, List.range_succ, List.map_append, List.map_singleton]

private theorem succProbability_stringOTDisjoint_real_eq (κ : ℕ)
    (test : UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (hC : test.corrupted = {1})
    (cont : Bool × Bool × RoutedNetR (OTOutput (List Bool)) StringOTCompNetR →
      ProbOracleComp StringOTExecSpec Bool)
    (henv : test.env κ test.aux = stringOTDisjointPrefix >>= cont)
    (hcont : ∀ (m0 m1 : Bool) (r0 r1 seed0 seed1 : List Bool),
      r0.length = 3 * κ + 11 → r1.length = 3 * κ + 11 →
      seed0.length = 3 * κ + 9 → seed1.length = 3 * κ + 9 →
      let M := 3 * κ + 9
      let c : StringOTCipher :=
        { seed0, seed1
          ct0 := maskMsg false 1 M [m0] seed0 r0
          ct1 := maskMsg true 1 M [m1] seed1 r1 }
      let sH : StringOTState :=
        { sender :=
            { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
              masks := some (r0, r1)
              sentCipher := some c } }
      (realRun (fun _ => 1) κ {1} (cont (m0, m1, .inr (.inl (.cipher (some c)))))
        (sH, sendSubState r0 r1 (3 * κ + 11) (fun _ => {}))).map Prod.fst =
        PMF.pure (decide (seed0.length = M ∧ seed1.length = M ∧
          ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)))) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1)) test κ) =
      ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) := by
  dsimp only [ucDummyGame, ucGame]
  rw [hC, Game.succProbability_eq_iff_apply_true_eq, exec_dummyAdversary,
    eval_run_corruptRouter_stringOTProtocol_eq_eager, eval_run_stringOTRealEager, henv,
    realRun_stringOTDisjointPrefix]
  simp only [PMF.map_bind]
  have hcongr :=
    Probability.PMF.bind_congr_on_support (PMF.uniformOfFintype Bool) _ _ fun m0 _ =>
    Probability.PMF.bind_congr_on_support (PMF.uniformOfFintype Bool) _ _ fun m1 _ =>
    Probability.PMF.bind_congr_on_support (uniformList (3 * κ + 11)) _ _ fun r0 hr0 =>
    Probability.PMF.bind_congr_on_support (uniformList (3 * κ + 11)) _ _ fun r1 hr1 =>
    Probability.PMF.bind_congr_on_support (uniformList (3 * κ + 9)) _ _ fun seed0 hs0 =>
    Probability.PMF.bind_congr_on_support (uniformList (3 * κ + 9)) _ _ fun seed1 hs1 =>
      hcont m0 m1 r0 r1 seed0 seed1
        (length_of_mem_support_uniformList hr0) (length_of_mem_support_uniformList hr1)
        (length_of_mem_support_uniformList hs0) (length_of_mem_support_uniformList hs1)
  simp only [PMF.bind_const] at hcongr
  rw [hcongr, prob_uniformList_disjoint, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)]
  simp

/-- Real-world success probability on `stringOTDisjointCheckTest` equals `(3 / 4) ^ (3 * κ + 9)`. -/
theorem succProbability_stringOTDisjointCheck_real (κ : ℕ) (z : List Bool) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1))
      (stringOTDisjointCheckTest κ z) κ) = ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) := by
  refine succProbability_stringOTDisjoint_real_eq κ (stringOTDisjointCheckTest κ z) rfl
    (fun (_, _, r) => pure (disjointCipher (3 * κ + 9) r))
    (by dsimp only [stringOTDisjointCheckTest, stringOTDisjointCheckEnv])
    fun _ _ _ _ _ _ _ _ _ _ => ?_
  simp only [realRun_pure, PMF.pure_map, disjointCipher, length_maskMsg, true_and]

private theorem realRun_stringOTDisjointExtract_inner (κ : ℕ) (m0 m1 : Bool)
    {r0 r1 seed0 seed1 : List Bool} (hr0 : r0.length = 3 * κ + 11) (hr1 : r1.length = 3 * κ + 11)
    (hs0 : seed0.length = 3 * κ + 9) (hs1 : seed1.length = 3 * κ + 9) :
    let M := 3 * κ + 9
    let c : StringOTCipher :=
      { seed0, seed1
        ct0 := maskMsg false 1 M [m0] seed0 r0
        ct1 := maskMsg true 1 M [m1] seed1 r1 }
    let sH : StringOTState :=
      { sender :=
          { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
            masks := some (r0, r1)
            sentCipher := some c } }
    (realRun (fun _ => 1) κ {1}
        (liftNet (stringOTExtractTail κ (.inr (.inl (.cipher (some c))))) >>= fun res =>
          pure (otGuessMatch m0 m1 res))
        (sH, sendSubState r0 r1 (3 * κ + 11) (fun _ => {}))).map Prod.fst =
      PMF.pure (decide (seed0.length = M ∧ seed1.length = M ∧
        ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false))) := by
  intro M c sH
  by_cases hdj : ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)
  · have hdisj : disjointCipher M (.inr (.inl (.cipher (some c)))) = true := by
      simp only [disjointCipher, M, c, hs0, hs1, length_maskMsg, decide_eq_true_eq, true_and]
      intro t
      simpa [M, List.getD_eq_getElem?_getD, hs0, hs1] using hdj t
    dsimp only [stringOTExtractTail]
    simp only [M, hdisj, ↓reduceIte, liftNet, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_pure, realRun_bind,
      realRun_stringOTRecoverLoop κ c sH r0 r1 (3 * κ + 11) (by omega),
      realRun_pure, stringot_simps]
    have hm0 := unmask_recoveredBits false M m0 m1 r0 r1 seed0 seed1 (by omega) (by omega) hdj
    have hm1 := unmask_recoveredBits true M m0 m1 r0 r1 seed0 seed1 (by omega) (by omega) hdj
    simp only [M, StringOTCipher.ct_false, StringOTCipher.ct_true, StringOTCipher.seed_false,
      StringOTCipher.seed_true] at hm0 hm1
    rw [hm0, hm1]
    have hdj' : ∀ t : Fin (3 * κ + 9), seed0[t.val] = false ∨ seed1[t.val] = false :=
      fun t => by simpa [M, List.getD_eq_getElem?_getD, hs0, hs1] using hdj t
    simp [otGuessMatch, hs0, hs1, hdj']
  · simp only [stringOTExtractTail, M,
        show disjointCipher M (.inr (.inl (.cipher (some c)))) = false from by
      simp only [disjointCipher, M, c, hs0, hs1, length_maskMsg, decide_eq_false_iff_not, not_and]
      intro _ _ _ _
      exact hdj, Bool.false_eq_true, ↓reduceIte, liftNet, Machine.liftRightProgram_pure, pure_bind,
      realRun_pure, PMF.pure_map, otGuessMatch, hs0, hs1, true_and]
    congr 1
    exact (decide_eq_false_iff_not.mpr fun h =>
      hdj fun t => by simpa [M, List.getD_eq_getElem?_getD, hs0, hs1] using h t).symm

/-- Real-world success probability on `stringOTDisjointExtractTest` equals
`(3 / 4) ^ (3 * κ + 9)`. -/
theorem succProbability_stringOTDisjointExtract_real (κ : ℕ) (z : List Bool) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1))
      (stringOTDisjointExtractTest κ z) κ) = ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) :=
  succProbability_stringOTDisjoint_real_eq κ (stringOTDisjointExtractTest κ z) rfl
    (fun (m0, m1, r) => liftNet (stringOTExtractTail κ r) >>= fun res =>
      pure (otGuessMatch m0 m1 res))
    (by dsimp only [stringOTDisjointExtractTest, stringOTDisjointExtractEnv])
    fun m0 m1 r0 r1 seed0 seed1 hr0 hr1 hs0 hs1 =>
      realRun_stringOTDisjointExtract_inner κ m0 m1 hr0 hr1 hs0 hs1

end RealDisjointLowerBound

/-! ### 5b. Universal ideal-world `≤ 1 / 2 * q_S` bound and `0`-error impossibility (`C = {1}`) -/

section IdealDisjointLowerBound

private abbrev IdealOTNetSpec :=
  netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)

private abbrev StringOTEnv :=
  Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
    (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)

private theorem runFrom_fotFixedLen_eq_fot {α : Type} (κ : ℕ) (msgs : OTMessages (List Bool))
    (prog : ProbOracleComp IdealOTNetSpec α)
    (s : OTState (List Bool)) (hs : s.senderMsgs = some msgs) :
    (corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen (fun _ => 1)).toProtocol κ {1})).runFrom
        (liftNet prog) (⟨1, s⟩ : FixedLenOTState) =
      Prod.map _root_.id (fun s' : OTState (List Bool) => (⟨1, s'⟩ : FixedLenOTState)) <$>
        (corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
          (liftNet prog) s := by
  let F1 := corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen (fun _ => 1)).toProtocol κ {1})
  let F0 := corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})
  change F1.runFrom (liftNet prog) (⟨1, s⟩ : F1.State) =
    Prod.map _root_.id (fun s' : OTState (List Bool) => (⟨1, s'⟩ : FixedLenOTState)) <$>
      F0.runFrom (liftNet prog) (s : F0.State)
  induction prog using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · change F1.runFrom (liftNet (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
          (⟨1, s⟩ : F1.State) =
        Prod.map _root_.id (fun s' : OTState (List Bool) => (⟨1, s'⟩ : FixedLenOTState)) <$>
          F0.runFrom (liftNet (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) (s : F0.State)
      uc_norm [liftNet]
      exact bind_congr fun c => ih c s hs
    · have hstep : ∃ (r : _) (s' : OTState (List Bool)),
          (F0.handle (.inr q)).run s = pure (r, s') ∧
          (F1.handle (.inr q)).run ⟨1, s⟩ = pure (r, ⟨1, s'⟩) ∧
          s'.senderMsgs = some msgs := by
        rcases s with ⟨sm, rc, dl, ab⟩
        dsimp only at hs
        subst sm
        rcases q with ⟨i, x⟩ | bq
        · fin_cases i <;> cases x <;> cases ab <;> cases dl <;> cases rc <;>
            exact ⟨_, _, rfl, rfl, rfl⟩
        · cases bq <;> cases ab <;> cases dl <;> cases rc <;> exact ⟨_, _, rfl, rfl, rfl⟩
      rcases hstep with ⟨r, s', h0, h1, hs'⟩
      change F1.runFrom (liftNet (ProbOracleComp.query q >>= cont)) (⟨1, s⟩ : F1.State) =
        Prod.map _root_.id (fun s' : OTState (List Bool) => (⟨1, s'⟩ : FixedLenOTState)) <$>
          F0.runFrom (liftNet (ProbOracleComp.query q >>= cont)) (s : F0.State)
      uc_norm [liftNet, h1, h0]
      exact ih r s' hs'

private theorem absorbAdversary_disjoint_eq (κ : ℕ) (z : List Bool)
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (tail : Bool → Bool → RoutedNetR (OTOutput (List Bool)) StringOTCompNetR →
      ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) Bool) :
    (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
        (fun _ _ => stringOTDisjointPrefix >>= fun (m0, m1, r) => liftNet (tail m0 m1 r))
        κ z).eval =
      (S κ {1}).init.eval.bind fun sS =>
        (PMF.uniformOfFintype Bool).bind fun m0 =>
          (PMF.uniformOfFintype Bool).bind fun m1 =>
            (Prod.fst <$> Machine.closeProgram
              ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
                (liftNet (((S κ {1}).handle (.inr (.outer .deliverCipher))).run sS >>=
                  fun (r, sS') => (fun x => x.1) <$> (S κ {1}).runFrom (tail m0 m1 r) sS'))
                (⟨some ⟨[m0], [m1]⟩, none, false, false⟩ : OTState (List Bool)))).eval := by
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen (fun _ => 1)).toProtocol κ {1})
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let L := partySpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  dsimp only [absorbAdversary, Machine.link, stringOTDisjointPrefix, liftAdversary]
  rw [Machine.eval_run_eq_bind_closeEval]
  let s0 : F.State := ({ msgLen := 1 } : FixedLenOTState)
  have hFinit : F.init.eval = PMF.pure s0 := ProbComp.eval_pure s0
  change (F.init.eval.bind fun s => (Machine.closeEval (F.runFrom _ s)).map Prod.fst) = _
  rw [hFinit, PMF.pure_bind, Machine.closeEval_runFrom_sample_bind (M := F), PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sS _ => ?_
  let sS0 : (S κ {1}).State := sS
  have hprog : Prod.fst <$> (Machine.liftRight L (S κ {1})).runFrom ((do
        let m0 ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let m1 ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let _ ← queryParty 0 (.send ⟨[m0], [m1]⟩)
        let r ← queryAdv (.inr (.outer .deliverCipher))
        return (m0, m1, r)) >>= fun (m0, m1, r) => liftNet (tail m0 m1 r)) sS =
      ProbOracleComp.sample (ProbComp.uniform Bool) >>= fun m0 =>
      ProbOracleComp.sample (ProbComp.uniform Bool) >>= fun m1 =>
      queryParty 0 (.send ⟨[m0], [m1]⟩) >>= fun _ =>
      liftNet (((S κ {1}).handle (.inr (.outer .deliverCipher))).run sS0 >>= fun (r, sS') =>
        (fun x => x.1) <$> (S κ {1}).runFrom (tail m0 m1 r) sS') := by
    simp only [bind_assoc, pure_bind]
    rw [Machine.runFrom_sample_bind, map_bind]
    refine bind_congr fun m0 => ?_
    rw [Machine.runFrom_sample_bind, map_bind]
    refine bind_congr fun m1 => ?_
    rw [Machine.runFrom_bind, show (Machine.liftRight L (S κ {1})).runFrom
        (queryParty 0 (.send ⟨[m0], [m1]⟩)) sS =
        (fun r => (r, sS)) <$> queryParty 0 (.send ⟨[m0], [m1]⟩) from rfl, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    change Prod.fst <$> (Machine.liftRight L (S κ {1})).runFrom
        (queryAdv (.inr (.outer .deliverCipher)) >>= fun r => liftNet (tail m0 m1 r)) sS0 = _
    rw [show (queryAdv (.inr (.outer .deliverCipher)) >>= fun r => liftNet (tail m0 m1 r)) =
        liftNet (ProbOracleComp.query (.inr (.outer .deliverCipher)) >>=
          fun r => tail m0 m1 r) from by
      rw [liftNet, Machine.liftRightProgram_bind]
      rfl,
      liftNet, Machine.runFrom_liftRight_liftRightProgram]
    uc_norm [liftNet, ← Machine.liftRightProgram_map]
  rw [hprog]
  simp only [Machine.closeEval_runFrom_sample_bind (M := F), ProbComp.eval_uniform, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun m1 _ => ?_
  let s1 : F.State := (⟨1, ⟨some ⟨[m0], [m1]⟩, none, false, false⟩⟩ : FixedLenOTState)
  have hsend : F.runFrom (queryParty 0 (.send ⟨[m0], [m1]⟩)) s0 = pure (none, s1) := by
    uc_norm [corruptRouter_handle_inl_of_notMem _ _ h0, s0, s1, F, IdealFunctionality.toProtocol,
      fotFixedLen, fotFixedLenInput, fitOTMessages]
  rw [Machine.closeEval_runFrom_bind (M := F), hsend]
  simp only [Machine.closeEval_pure, PMF.pure_bind]
  have h2 := runFrom_fotFixedLen_eq_fot κ ⟨[m0], [m1]⟩
    (((S κ {1}).handle (.inr (.outer .deliverCipher))).run sS0 >>= fun (r, sS') =>
      (fun x => x.1) <$> (S κ {1}).runFrom (tail m0 m1 r) sS')
    ⟨some ⟨[m0], [m1]⟩, none, false, false⟩ rfl
  change (Machine.closeEval
    ((corruptRouter {1} ((fotFixedLen (fun _ => 1)).toProtocol κ {1})).runFrom
      (liftNet _) _)).map Prod.fst = _
  rw [h2]
  uc_norm [Machine.closeEval, sS0]

private theorem eval_fot_choose_step {γ : Type} (κ : ℕ) (m0 m1 b ab : Bool)
    (prog : (probOracleSpec IdealOTNetSpec) (.inr (.inl (1, .choose b))) →
      ProbOracleComp IdealOTNetSpec γ) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
        (liftNet (ProbOracleComp.query (.inl (1, .choose b)) >>= prog))
        (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval =
      (Prod.fst <$> Machine.closeProgram
        ((fotSelectedView [if b then m1 else m0]).runFrom
          (liftNet (prog (.inl none))) ⟨false, ab⟩)).eval := by
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})
  have hs : (F.handle (.inr (.inl (1, .choose b)))).run
      (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)) =
      pure (.inl none, (⟨some ⟨[m0], [m1]⟩, some b, false, ab⟩ : OTState (List Bool))) := rfl
  change (Prod.fst <$> Machine.closeProgram
    (F.runFrom (liftNet (ProbOracleComp.query (.inl (1, .choose b)) >>= prog))
      (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval = _
  uc_norm [liftNet, hs]
  have hsel : (corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
        (liftNet (prog (.inl none)))
        (⟨some ⟨[m0], [m1]⟩, some b, false, ab⟩ : OTState (List Bool)) =
      Prod.map _root_.id
        (fun st =>
          (⟨some ⟨[m0], [m1]⟩, some b, st.delivered, st.aborted⟩ : OTState (List Bool))) <$>
        (fotSelectedView [if b then m1 else m0]).runFrom
          (liftNet (prog (.inl none))) (⟨false, ab⟩ : OTSelectedViewState) := by
    cases b <;>
      exact runFrom_fot_corruptReceiver κ ⟨[m0], [m1]⟩ _ (liftNet (prog (.inl none))) ⟨false, ab⟩
  uc_norm [F, hsel]

private theorem eval_fot_coin_step {γ : Type} (κ kFin : ℕ) (m0 m1 ab : Bool)
    (p : Fin (kFin + 1) → ProbOracleComp IdealOTNetSpec γ) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
        (liftNet (OracleComp.query (.inl kFin) >>= p))
        (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval =
      (ProbComp.unifFin kFin).eval.bind fun c =>
        (Prod.fst <$> Machine.closeProgram
          ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
            (liftNet (p c))
            (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval := by
  change (Prod.fst <$> Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
      (liftNet (ProbOracleComp.sample (ProbComp.unifFin kFin) >>= p))
      (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval = _
  uc_norm [liftNet]

private theorem eval_fotSelectedView_split {α δ γ : Type} (s : List Bool) (ab : Bool)
    (p0 : ProbOracleComp IdealOTNetSpec α) (p1 : α → ProbOracleComp IdealOTNetSpec δ)
    (f : α → δ → γ) :
    (Prod.fst <$> Machine.closeProgram ((fotSelectedView s).runFrom
      (liftNet (p0 >>= fun a => f a <$> p1 a))
      (⟨false, ab⟩ : (fotSelectedView s).State))).eval =
    (Machine.closeProgram ((fotSelectedView s).runFrom (liftNet p0)
      (⟨false, ab⟩ : (fotSelectedView s).State))).eval.bind fun ⟨a, st'⟩ =>
      (PMF.map (f a) (Prod.fst <$> Machine.closeProgram
        ((fotSelectedView s).runFrom (liftNet (p1 a)) st')).eval) := by
  uc_norm [liftNet]

private lemma prob_map_bind {ι : Type} {Spec : OracleSpec ι} {α β γ : Type}
    (f : β → γ) (q : OracleComp Spec α) (k : α → OracleComp Spec β) :
    f <$> (q >>= k) = q >>= fun r => f <$> k r := by
  rw [map_eq_pure_bind, bind_assoc]
  exact congrArg (q >>= ·) (funext fun r => (map_eq_pure_bind f (k r)).symm)

private lemma eval_fot_coin_swap {γ : Type} (κ kFin : ℕ) (ab : Bool)
    (p : Bool → Bool → Fin (kFin + 1) → ProbOracleComp IdealOTNetSpec γ) :
    ((PMF.uniformOfFintype Bool).bind fun m0 => (PMF.uniformOfFintype Bool).bind fun m1 =>
      (Prod.fst <$> Machine.closeProgram ((corruptRouter ({1} : Finset (Fin 2))
        ((fot (List Bool)).toProtocol κ {1})).runFrom
          (liftNet (OracleComp.query (.inl kFin) >>= p m0 m1))
          (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval) =
      (ProbComp.unifFin kFin).eval.bind fun c => (PMF.uniformOfFintype Bool).bind fun m0 =>
        (PMF.uniformOfFintype Bool).bind fun m1 => (Prod.fst <$> Machine.closeProgram
          ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
            (liftNet (p m0 m1 c))
            (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval := by
  refine (congrArg (PMF.bind _) (funext fun m0 => congrArg (PMF.bind _)
    (funext fun m1 => eval_fot_coin_step κ kFin m0 m1 ab (p m0 m1)))).trans (by pmf_swap)

private lemma eval_fotSelectedView_guard {β : Type} (κ : ℕ) (ab b : Bool) (gd : β → Bool)
    (k : probOracleSpec IdealOTNetSpec (.inr (.inl (1, .choose b))) →
      ProbOracleComp IdealOTNetSpec β)
    (tail : β → ProbOracleComp IdealOTNetSpec (Option (Bool × Bool))) :
    ((PMF.uniformOfFintype Bool).bind fun m0 => (PMF.uniformOfFintype Bool).bind fun m1 =>
      (Prod.fst <$> Machine.closeProgram ((corruptRouter ({1} : Finset (Fin 2))
        ((fot (List Bool)).toProtocol κ {1})).runFrom
          (liftNet ((ProbOracleComp.query (.inl (1, .choose b)) >>= k) >>=
            fun a => (fun res => gd a && otGuessMatch m0 m1 res) <$> tail a))
          (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval) true ≤
      (1 / 2 : ℝ≥0∞) * ((PMF.uniformOfFintype Bool).bind fun m0 => (PMF.uniformOfFintype Bool).bind
        fun m1 => (Prod.fst <$> Machine.closeProgram ((corruptRouter ({1} : Finset (Fin 2))
          ((fot (List Bool)).toProtocol κ {1})).runFrom
            (liftNet (gd <$> (ProbOracleComp.query (.inl (1, .choose b)) >>= k)))
            (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval) true := by
  let view (s : Bool) : PMF (Bool × Option (Bool × Bool)) :=
    (Prod.fst <$> Machine.closeProgram ((fotSelectedView [s]).runFrom
      (liftNet (k (.inl none) >>= fun a => (fun res => (gd a, res)) <$> tail a))
      (⟨false, ab⟩ : (fotSelectedView [s]).State))).eval
  have hgd_eq (s : Bool) : (view s).map Prod.fst =
      (Prod.fst <$> Machine.closeProgram ((fotSelectedView [s]).runFrom
        (liftNet (gd <$> k (.inl none))) (⟨false, ab⟩ : (fotSelectedView [s]).State))).eval := by
    dsimp only [view]
    have hrhs : (Prod.fst <$> Machine.closeProgram ((fotSelectedView [s]).runFrom
        (liftNet (gd <$> k (.inl none))) (⟨false, ab⟩ : (fotSelectedView [s]).State))).eval =
      (Machine.closeProgram ((fotSelectedView [s]).runFrom (liftNet (k (.inl none)))
        (⟨false, ab⟩ : (fotSelectedView [s]).State))).eval.bind fun p => PMF.pure (gd p.1) := by
      uc_norm [liftNet, PMF.bind_pure_comp]
    rw [hrhs, eval_fotSelectedView_split [s], PMF.map_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, _⟩ _ =>
      (PMF.map_comp _ _ _).trans (PMF.map_const _ (gd a))
  have hsel := succProb_otGuessGame_guard_of_select b view Prod.fst fun p => pure p.2
  simp_rw [hgd_eq, ProbComp.eval_pure, PMF.pure_bind] at hsel
  refine le_trans (le_of_eq ?_) (hsel.trans (le_of_eq ?_))
  · refine congrArg (fun f => f true) (congrArg (PMF.bind _) (funext fun m0 =>
      congrArg (PMF.bind _) (funext fun m1 => ?_)))
    rw [bind_assoc, eval_fot_choose_step κ m0 m1 b ab _, eval_fotSelectedView_split [_]]
    dsimp only [view]
    rw [eval_fotSelectedView_split [_], PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, st'⟩ _ => ?_
    simp [PMF.map]
  · refine congrArg (fun x => (1 / 2 : ℝ≥0∞) * x) (congrArg (fun f => f true) (congrArg
      (PMF.bind _) (funext fun m0 => congrArg (PMF.bind _) (funext fun m1 => ?_))))
    symm
    rw [prob_map_bind gd _ k]
    exact eval_fot_choose_step κ m0 m1 b ab (fun r => gd <$> k r)

private theorem ideal_preChoice_ratio {β : Type} (κ : ℕ) (ab : Bool)
    (subprog : ProbOracleComp IdealOTNetSpec β) (gd : β → Bool)
    (tail : β → ProbOracleComp IdealOTNetSpec (Option (Bool × Bool))) :
    ((PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
        (Prod.fst <$> Machine.closeProgram
          ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
            (liftNet (subprog >>= fun a =>
              (fun res => gd a && otGuessMatch m0 m1 res) <$> tail a))
            (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval) true ≤
      (1 / 2 : ℝ≥0∞) *
        ((PMF.uniformOfFintype Bool).bind fun m0 =>
          (PMF.uniformOfFintype Bool).bind fun m1 =>
            (Prod.fst <$> Machine.closeProgram
              ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
                (liftNet (gd <$> subprog))
                (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)))).eval) true := by
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})
  let mkS (m0 m1 ab : Bool) : F.State :=
    (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool))
  change ((PMF.uniformOfFintype Bool).bind fun m0 => (PMF.uniformOfFintype Bool).bind fun m1 =>
    (Prod.fst <$> Machine.closeProgram (F.runFrom (liftNet _) (mkS m0 m1 ab))).eval) true ≤ _
  induction subprog using OracleComp.induction generalizing ab with
  | pure a =>
    cases hgd : gd a
    · simp [liftNet, hgd]
    · simp only [pure_bind, hgd, Bool.true_and, map_pure]
      rw [show ((PMF.uniformOfFintype Bool).bind fun m0 => (PMF.uniformOfFintype Bool).bind
          fun m1 => (Prod.fst <$> Machine.closeProgram (F.runFrom (liftNet (pure true))
            (mkS m0 m1 ab))).eval) true = 1 from by
          simp [liftNet, Machine.closeProgram, PMF.bind_const], mul_one]
      have hpre := ENNReal.coe_le_coe.mpr
        (succProb_preChoice_fot κ (fun x : Bool => [x]) ab (tail a) pure)
      simp only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat,
        ← Game.succProbability_eq_iff_apply_true_eq.mp rfl, otGuessGame, ProbComp.eval_pure,
        PMF.pure_bind] at hpre
      refine le_trans (le_of_eq (congrArg (fun f => f true) (congrArg (PMF.bind _) (funext fun m0 =>
        congrArg (PMF.bind _) (funext fun m1 => ?_))))) hpre
      uc_norm [liftNet, PMF.bind_pure_comp]
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with kFin | q
    · simp_rw [bind_assoc, prob_map_bind gd _ k]
      rw [eval_fot_coin_swap κ kFin ab
          (fun m0 m1 c => k c >>= fun a => (fun res => gd a && otGuessMatch m0 m1 res) <$> tail a),
        eval_fot_coin_swap κ kFin ab (fun _ _ c => gd <$> k c),
        PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun c => ?_
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) ((ProbComp.unifFin kFin).eval c), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih c ab) bot_le
    · rcases fot_preChoice_step κ (fun x : Bool => [x]) ab q with ⟨rep, ab', hstep⟩ | ⟨b, hq⟩
      · have hr (m0 m1 : Bool) :
            F.runFrom (liftNet (OracleComp.query (Sum.inr q))) (mkS m0 m1 ab) =
              pure (rep, mkS m0 m1 ab') := by
          change F.runFrom (liftNet (ProbOracleComp.query q)) (mkS m0 m1 ab) = _
          uc_norm [liftNet, F, mkS, hstep m0 m1]
        refine le_trans (le_of_eq (congrArg (fun f => f true) (congrArg (PMF.bind _)
            (funext fun m0 => congrArg (PMF.bind _) (funext fun m1 => ?_)))))
            ((ih rep ab').trans (le_of_eq (congrArg (fun x => (1 / 2 : ℝ≥0∞) * x)
              (congrArg (fun f => f true) (congrArg (PMF.bind _) (funext fun m0 =>
                congrArg (PMF.bind _) (funext fun m1 => ?_)))))))
        · rw [bind_assoc]
          exact congrArg (fun x => (Prod.fst <$> Machine.closeProgram x).eval)
            (runFrom_liftNet_bind_of_pure F _ (hr m0 m1))
        · rw [prob_map_bind gd _ k]
          symm
          exact congrArg (fun x => (Prod.fst <$> Machine.closeProgram x).eval)
            (runFrom_liftNet_bind_of_pure F _ (hr m0 m1))
      · subst hq
        exact eval_fotSelectedView_guard κ ab b gd k tail

/-- For every ideal-world simulator `S` (`C = {1}`), its success probability on
`stringOTDisjointExtractTest` is at most half its success probability on
`stringOTDisjointCheckTest`. -/
theorem succProbability_stringOTDisjointExtract_ideal_le_half_check
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
        (stringOTDisjointExtractTest κ z) κ) : ℝ) ≤
      (1 / 2 : ℝ) *
        Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
          (stringOTDisjointCheckTest κ z) κ) := by
  have henn :
      ((Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
          (stringOTDisjointExtractTest κ z) κ) : ℝ≥0) : ℝ≥0∞) ≤
        ((1 / 2 : ℝ≥0) * Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol S
          (stringOTDisjointCheckTest κ z) κ) : ℝ≥0) := by
    dsimp only [ucGame, stringOTDisjointExtractTest, stringOTDisjointCheckTest]
    rw [ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat, (Game.succProbability_eq_iff_apply_true_eq.mp rfl).symm,
      (Game.succProbability_eq_iff_apply_true_eq.mp rfl).symm]
    have htail_guard (m0 m1 : Bool) (r : RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :
        otGuessMatch m0 m1 <$> stringOTExtractTail κ r =
          (fun res => disjointCipher (3 * κ + 9) r && otGuessMatch m0 m1 res) <$>
            stringOTExtractTail κ r := by
      rcases r with _ | (((_ | c) | _) | _) <;> simp only [stringOTExtractTail] <;>
        (try split_ifs with h) <;> simp_all [otGuessMatch]
    have heqE : stringOTDisjointExtractEnv κ = fun _ _ => stringOTDisjointPrefix >>=
        fun (m0, m1, r) => liftNet ((fun res => disjointCipher (3 * κ + 9) r &&
          otGuessMatch m0 m1 res) <$> stringOTExtractTail κ r) := by
      funext _ _
      dsimp only [stringOTDisjointExtractEnv]
      congr 1
      funext ⟨m0, m1, r⟩
      rw [← htail_guard, ← map_eq_pure_bind, liftNet, ← Machine.liftRightProgram_map]
    have hE := absorbAdversary_disjoint_eq κ z S fun m0 m1 r =>
      (fun res => disjointCipher (3 * κ + 9) r && otGuessMatch m0 m1 res) <$>
        stringOTExtractTail κ r
    have hC := absorbAdversary_disjoint_eq κ z S fun _ _ r => pure (disjointCipher (3 * κ + 9) r)
    rw [heqE, show stringOTDisjointCheckEnv κ = fun _ _ => stringOTDisjointPrefix >>=
        fun (_, _, r) => liftNet (pure (disjointCipher (3 * κ + 9) r)) from rfl, hE, hC,
      PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun sS => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) (((S κ {1}).init).eval sS), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hpre := ideal_preChoice_ratio κ false
      (((S κ {1}).handle (.inr (.outer .deliverCipher))).run sS)
      (fun x => disjointCipher (3 * κ + 9) x.1)
      (fun x => (fun res => Prod.fst res) <$> (S κ {1}).runFrom (stringOTExtractTail κ x.1) x.2)
    simpa only [map_eq_pure_bind, Machine.runFrom_bind, Machine.runFrom_pure, bind_assoc,
      pure_bind] using hpre
  exact_mod_cast NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp henn)

private lemma real_max_advantage_ge_third {p1 p2 a1 a2 c : ℝ}
    (hp2 : p2 ≤ 1 / 2 * p1) (ha1 : p1 - c ≤ a1) (ha2 : c - p2 ≤ a2) :
    1 / 3 * c ≤ max a1 a2 := by
  have h1 : p1 - c ≤ max a1 a2 := ha1.trans (le_max_left _ _)
  have h2 : c - p2 ≤ max a1 a2 := ha2.trans (le_max_right _ _)
  linarith

/-- Every ideal-world simulator `S` (`C = {1}`) suffers distinguishing advantage at least
`(1 / 3) * (3 / 4) ^ (3 * κ + 9)` on at least one of the two explicit tests
`stringOTDisjointCheckTest κ z` (`4` calls) or `stringOTDisjointExtractTest κ z`
(`9 * κ + 37` calls). -/
theorem exists_corruptReceiver_disjoint_advantage_ge
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) ≤
      max
        (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
          (dummyAdversary 2 _ _) S {1} (stringOTDisjointCheckEnv κ) κ z : ℝ)
        (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
          (dummyAdversary 2 _ _) S {1} (stringOTDisjointExtractEnv κ) κ z : ℝ) := by
  let realP (e : StringOTEnv) :=
    (exec (stringOTProtocol (fun _ => 1)) (dummyAdversary 2 _ _) {1} e κ z).eval
  let idealP (e : StringOTEnv) :=
    (exec (fotFixedLen (fun _ => 1)).toProtocol S {1} e κ z).eval
  have hrc : (Game.succProbability (realP (stringOTDisjointCheckEnv κ)) : ℝ) =
      (3 / 4 : ℝ) ^ (3 * κ + 9) := by
    simpa [realP, ucDummyGame, ucGame, stringOTDisjointCheckTest] using
      congrArg (fun x : ℝ≥0 => (x : ℝ)) (succProbability_stringOTDisjointCheck_real κ z)
  have hre : (Game.succProbability (realP (stringOTDisjointExtractEnv κ)) : ℝ) =
      (3 / 4 : ℝ) ^ (3 * κ + 9) := by
    simpa [realP, ucDummyGame, ucGame, stringOTDisjointExtractTest] using
      congrArg (fun x : ℝ≥0 => (x : ℝ)) (succProbability_stringOTDisjointExtract_real κ z)
  have hideal : (Game.succProbability (idealP (stringOTDisjointExtractEnv κ)) : ℝ) ≤
      1 / 2 * (Game.succProbability (idealP (stringOTDisjointCheckEnv κ)) : ℝ) :=
    succProbability_stringOTDisjointExtract_ideal_le_half_check S κ z
  dsimp only [advantage]
  have ha1 : (Game.succProbability (idealP (stringOTDisjointCheckEnv κ)) : ℝ) -
      (3 / 4 : ℝ) ^ (3 * κ + 9) ≤
      Game.advantage (realP (stringOTDisjointCheckEnv κ))
        (idealP (stringOTDisjointCheckEnv κ)) := by
    rw [Game.coe_advantage, abs_sub_comm, hrc]; exact le_abs_self _
  have ha2 : (3 / 4 : ℝ) ^ (3 * κ + 9) -
      (Game.succProbability (idealP (stringOTDisjointExtractEnv κ)) : ℝ) ≤
      Game.advantage (realP (stringOTDisjointExtractEnv κ))
        (idealP (stringOTDisjointExtractEnv κ)) := by
    rw [Game.coe_advantage, hre]; exact le_abs_self _
  exact real_max_advantage_ge_third hideal ha1 ha2

/-- No simulator `S` achieves dummy `Game.IndistinguishableWithin ucWithinCalls` at `C = {1}`
with error strictly below `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` for call budgets `≥ 9 * κ + 37`. -/
theorem not_stringOT_corruptReceiver_indistinguishableWithin_of_lt
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (ε : ℕ → ℕ → ℝ≥0) (κ qZ : ℕ) (hq : 9 * κ + 37 ≤ qZ)
    (hlt : (ε κ qZ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (stringOTProtocol (fun _ => 1)))
        (ucGame (fotFixedLen (fun _ => 1)).toProtocol S)
        ucWithinCalls ε := by
  intro hInd
  have hadv (C : Finset (Fin 2)) (env : StringOTEnv) (hw : ucWithinCalls κ qZ ⟨C, env, []⟩) :
      (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        (dummyAdversary 2 _ _) S C env κ [] : ℝ) ≤ ε κ qZ :=
    NNReal.coe_le_coe.mpr (hInd κ qZ ⟨C, env, []⟩ hw)
  have h1 := hadv {1} (stringOTDisjointCheckEnv κ)
    ((ucWithinCalls_stringOTDisjointCheckTest κ []).mono (by omega))
  have h2 := hadv {1} (stringOTDisjointExtractEnv κ)
    ((ucWithinCalls_stringOTDisjointExtractTest κ []).mono hq)
  exact not_le_of_gt hlt
    ((exists_corruptReceiver_disjoint_advantage_ge S κ []).trans (max_le h1 h2))

/-- No polynomial `EmulatesDummyWithin` bound achieves error strictly below
`(1 / 3) * (3 / 4) ^ (3 * κ + 9)` at any query polynomial `q` satisfying `9 * κ + 37 ≤ q.eval κ`.
-/
theorem not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ) (hq : 9 * κ + 37 ≤ q.eval κ)
    (hlt : (ε q κ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ EmulatesDummyWithin (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        g ε := by
  rintro ⟨S, _, hadv⟩
  let envAt (e : StringOTEnv) : StringOTEnv := fun κ' z => if κ' = κ then e κ' z else pure false
  have hbound {e : StringOTEnv} {m : ℕ}
      (hm : m ≤ q.eval κ) (he : ∀ z, OracleComp.IsQueryBounded (e κ z) m) :
      (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        (dummyAdversary 2 _ _) S {1} e κ [] : ℝ) ≤ ε q κ := by
    have hpoly : (envAt e).PolyBounded q := fun κ' z => by
      by_cases hκ : κ' = κ
      · subst hκ; simpa only [envAt, ↓reduceIte] using (he z).mono hm
      · simp only [envAt, hκ, ↓reduceIte]
        exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    have hbound' := NNReal.coe_le_coe.mpr (hadv {1} (envAt e) q hpoly κ [])
    dsimp only [advantage, exec] at hbound' ⊢
    simpa only [envAt, ↓reduceIte] using hbound'
  have h1 := hbound (by omega : 4 ≤ q.eval κ) (ucWithinCalls_stringOTDisjointCheckTest κ)
  have h2 := hbound hq (ucWithinCalls_stringOTDisjointExtractTest κ)
  exact not_le_of_gt hlt
    ((exists_corruptReceiver_disjoint_advantage_ge S κ []).trans (max_le h1 h2))

/-- `stringOTProtocol (fun _ => 1)` cannot `RealizesWithin` `fotFixedLen (fun _ => 1)` with any
simulator polynomial `g` and error strictly below `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` at any query
polynomial `q` satisfying `9 * κ + 37 ≤ q.eval κ` (`0`-error realization is impossible when
`1 ∈ C`). -/
theorem not_stringOT_corruptReceiver_realizesWithin_of_lt
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hq : 9 * κ + 37 ≤ q.eval κ)
    (hlt : (ε 1 q κ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ RealizesWithin (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)) g ε := by
  intro hReal
  obtain ⟨pD, _, hdum⟩ := hReal.emulatesDummyWithin
  exact not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt pD q κ hq hlt hdum

/-- No `Computational.ConcreteEmulates` witness from a `Computational.ConcreteProfile.ofCalls`
source profile allowing `C = {1}` to any target profile `t` can achieve error strictly below
`(1 / 3) * (3 / 4) ^ (3 * κ + 9)` whenever `∀ κ', 1 ≤ qA κ'` and `9 * κ + 37 ≤ qZ`. -/
theorem not_stringOT_corruptReceiver_concreteEmulates_of_lt
    {qA : ℕ → ℕ} {corruptPred : Finset (Fin 2) → Prop} (hC1 : corruptPred {1})
    {Res₂ : Type*}
    {t : Computational.ConcreteProfile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) Res₂}
    {Φ : ℕ → ℕ → Res₂} {ε : ℕ → ℕ → ℝ≥0} (κ qZ : ℕ) (hqA : ∀ κ', 1 ≤ qA κ')
    (hqZ : 9 * κ + 37 ≤ qZ)
    (hlt : (ε κ qZ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ Computational.ConcreteEmulates
        (Q := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (R := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
        (Computational.ConcreteProfile.ofCalls qA corruptPred)
        t
        (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol Φ ε := by
  intro hEm
  let dA : Adversary 2
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
    dummyAdversary 2 _ _
  have hDA : (Computational.ConcreteProfile.ofCalls qA corruptPred).adversary dA := fun κ' C => by
    have hdb : (dA κ' C).IsBounded 1 := by
      simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ' C
    exact hdb.mono (hqA κ')
  obtain ⟨S, w⟩ := hEm dA hDA
  have hbound (env : _)
      (hb : (Computational.ConcreteProfile.ofCalls qA corruptPred).tester κ qZ dA {1}
        env (fun _ => pure [])) :
      (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        dA S {1} env κ [] : ℝ) ≤ ε κ qZ := by
    have h := w.bound κ qZ {1} env (fun _ => pure []) hb
    rw [Computational.sampled, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      PMF.pure_bind] at h
    exact NNReal.coe_le_coe.mpr h
  have h1 := hbound (stringOTDisjointCheckEnv κ)
    ⟨hC1, fun z _ => (ucWithinCalls_stringOTDisjointCheckTest κ z).mono (by omega)⟩
  have h2 := hbound (stringOTDisjointExtractEnv κ)
    ⟨hC1, fun z _ => (ucWithinCalls_stringOTDisjointExtractTest κ z).mono hqZ⟩
  exact not_le_of_gt hlt
    ((exists_corruptReceiver_disjoint_advantage_ge S κ []).trans (max_le h1 h2))

end IdealDisjointLowerBound

end Cslib.Crypto.Protocols.UC
