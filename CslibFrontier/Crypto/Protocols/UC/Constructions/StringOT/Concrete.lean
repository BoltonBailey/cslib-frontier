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
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.PMFSwap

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
   `stringOTHonestEnv` achieves success probability `1` in exactly `stringOTCount len κ + 5` queries
   (and fails `stringOTCount len κ + 4`). At `C = {1}` and `len := fun _ => 1`, the `4`-call check
   `stringOTDisjointCheckEnv` and `(9 * κ + 37)`-call recovery test `stringOTDisjointExtractEnv`
   force distinguishing advantage at least `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` against every
   simulator `S`, refuting `0`-error concrete, `EmulatesDummyWithin`, and `RealizesWithin` bounds
   when `C = {1}`.

## Model and scope

All bounds live in this library's statistical, unbounded-local-computation, call-bounded,
static-corruption, pull-only UC port model (`#6043`, `#11047`). Both `ucWithinCalls` and
`Machine.IsBounded` charge `1` per oracle query and private sample along every execution
path. Sender `0`'s authenticated `0 → 1` ciphertext channel is modeled inline on `StringOTNetQ`
with separated `readCipher` (leak) and `deliverCipher` (deliver) activations rather than factored
over `Channel.fauth`. `stringOTSim` is `noncomputable` (sampling from linear fibers and deciding
surjectivity via `Classical.propDecidable`), so no ITM polynomial-time equivalence to
`[Canetti2020]` is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stringOTHonestTest`: `(stringOTCount len κ + 5)`-call honest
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
  simpa only [stringOTProtocol, composeDyn, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    show stringOTHybrid (fun _ => len κ) κ C = stringOTHybrid len κ C from rfl] using
    stringOTProtocol_polyBounded (len := fun _ => len κ) (pLen := Polynomial.C (len κ))
      (fun _ => by simp) κ C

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
      Within (fun _ _ => 0) := fun κ r test htest => le_of_eq <| by
  simp only [ucDummyGame, ucGame,
    eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (hC κ r test htest), Game.advantage_self]

private theorem stringOT_exact_dummy_base (len : ℕ → ℕ) (Resource : Type*) :
    Game.IndistinguishableWithin
      (ucDummyGame (stringOTProtocol len))
      (ucGame (fotFixedLen len).toProtocol (stringOTSim len))
      (fun _ (_ : Resource) test =>
        (0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) (fun _ _ => 0) :=
  stringOT_exact_dummy_indistinguishableWithin len fun _ _ _ h => h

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
      (stringOT_exact_dummy_base len Resource)⟩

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
    (stringOT_exact_dummy_base len Resource)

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
      (stringOT_exact_dummy_base len Resource)⟩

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
      Within (fun _ _ => 0) := fun κ b test htest =>
  (advantage_composeDyn_le_sum ρ (stringOTProtocol len) (fotFixedLen len).toProtocol
    (stringOTSim len) test.corrupted test.env κ test.aux (hWithin κ b test htest).1).trans_eq <|
    Finset.sum_eq_zero fun _ _ => by rw [advantage,
      eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (hWithin κ b test htest).2,
      Game.advantage_self]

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
      Within (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := fun κ _ test _ =>
  advantage_stringOT_dummy_le len test.corrupted test.env κ test.aux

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
      (fun _ qZ => qZ) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C), fun _ _ _ _ _ h => h,
    fun κ _ C Z draw _ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => by
      rw [exec_eq_exec_dummy (stringOTProtocol len) A C Z κ z, exec_compSim]
      exact advantage_stringOT_dummy_le len C (absorbAdversary C A Z) κ z⟩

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
      (fun _ qZ => qZ) (fun _ _ => 0) :=
  ⟨fun κ C => (hA κ C).comp (isBounded_stringOTSim len κ C), fun _ _ _ _ _ h => h,
    fun κ _ C Z draw hT => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => by
      rw [exec_eq_exec_dummy (stringOTProtocol len) A C Z κ z, exec_compSim,
        eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len (hC C hT.1), Game.advantage_self]⟩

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
  | 0 => .pure () 0
  | k + 1 => (stringOTDeliverSubLoop_isQueryBounded k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

private theorem stringOTDeliverSubLoop_bind_queryBound {α : Type} :
    ∀ (k : ℕ) (cont : Unit → ProbOracleComp StringOTExecSpec α) {q : ℕ},
      OracleComp.IsQueryBounded (stringOTDeliverSubLoop k >>= cont) q →
      k ≤ q ∧ OracleComp.IsQueryBounded (cont ()) (q - k)
  | 0, _, _, h => ⟨Nat.zero_le _, by simpa [stringOTDeliverSubLoop] using h⟩
  | k + 1, _, _, h => by
    obtain ⟨hk, hrest⟩ := stringOTDeliverSubLoop_bind_queryBound k _
      (by simpa [stringOTDeliverSubLoop, bind_assoc] using h)
    obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hrest
    exact ⟨by omega, by simpa [Nat.sub_sub] using hcont (.inr (.inr (.inr .ack)))⟩

/-- `stringOTHonestTest len msgs b z` satisfies `ucWithinCalls` at budget
`stringOTCount len κ + 5 = 8 * len κ + 3 * κ + 8`. -/
theorem ucWithinCalls_stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool))
    (b : Bool) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ (stringOTCount len κ + 5) (stringOTHonestTest len msgs b z) :=
  ((OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
    fun _ => (stringOTDeliverSubLoop_isQueryBounded (stringOTCount len κ)).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
        fun _ => (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- Query-budget sharpness for `stringOTHonestTest`: `stringOTHonestEnv` fails `ucWithinCalls` at
`stringOTCount len κ + 4`. -/
theorem not_ucWithinCalls_stringOTHonestTest (len : ℕ → ℕ) (msgs : OTMessages (List Bool))
    (b : Bool) (z : List Bool) (κ : ℕ) :
    ¬ ucWithinCalls κ (stringOTCount len κ + 4) (stringOTHonestTest len msgs b z) := fun h => by
  have := (OracleComp.IsCostBounded.liftBind_iff.mp ((OracleComp.IsCostBounded.liftBind_iff.mp
    ((OracleComp.IsCostBounded.liftBind_iff.mp (stringOTDeliverSubLoop_bind_queryBound
      (stringOTCount len κ) _ ((OracleComp.IsCostBounded.liftBind_iff.mp
        ((OracleComp.IsCostBounded.liftBind_iff.mp h).2 none)).2 none)).2).2
      (.inr (.inl (.cipher none))))).2 (.inr (.inl .ack)))).1
  omega

/-- Honest-run completeness non-vacuity on `stringOTProtocol len`: success probability is `1`. -/
theorem succProbability_stringOTHonestTest_real_eq_one (len : ℕ → ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool) (z : List Bool) (κ : ℕ) :
    Game.succProbability (ucDummyGame (stringOTProtocol len)
      (stringOTHonestTest len msgs b z) κ) = 1 :=
  Game.succProbability_eq_one_iff.mpr (eval_exec_stringOTHonestEnv len msgs b κ z)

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

private abbrev RealNetQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ
private abbrev RealNetR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR
private abbrev RealNetSpec := netSpec RealNetQ RealNetR
private abbrev IdealOTSim :=
  ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
    OTBackdoor OTBackdoorReply RealNetQ RealNetR

private theorem pmf_bind2_congr {α β γ : Type*} {μ : PMF α} {ν : PMF β} {f g : α → β → PMF γ}
    (h : ∀ a ∈ μ.support, ∀ b ∈ ν.support, f a b = g a b) :
    (μ.bind fun a => ν.bind fun b => f a b) = (μ.bind fun a => ν.bind fun b => g a b) :=
  Probability.PMF.bind_congr_on_support _ _ _ fun a ha =>
    Probability.PMF.bind_congr_on_support _ _ _ fun b hb => h a ha b hb

/-- Check whether `r` carries a wire ciphertext whose `M`-bit hash seeds `seed0` and `seed1` are
both length `M` (with `1`-bit ciphertexts `ct0`, `ct1`) and pointwise disjoint
(`!(seed0[t] && seed1[t])`). -/
private def disjointCipher (M : ℕ) : RealNetR → Bool
  | .inr (.inl (.cipher (some c))) =>
    decide (c.seed0.length = M ∧ c.seed1.length = M ∧ c.ct0.length = 1 ∧ c.ct1.length = 1 ∧
      ∀ t : Fin M, !(c.seed0.getD t.val false && c.seed1.getD t.val false))
  | _ => false

private def recoverStepProg (M : ℕ) (c : StringOTCipher) (k : ℕ) :
    ProbOracleComp RealNetSpec Bool := do
  let b := if k = 0 then false else if k ≤ M then c.seed1.getD (k - 1) false else true
  let _ ← queryNet (.inr (.sub k (.inl (1, .choose b))))
  let _ ← queryNet (.inr (.sub k (.inr .deliver)))
  let rep ← queryNet (.inr (.sub k (.inl (1, .query))))
  return match rep with
    | .inr (.inr (.inl (some (.delivered bit)))) => bit
    | _ => false

/-- Interactive recovery loop driving sub-OT sessions `0, …, k - 1` over `netSpec` under
corrupted receiver `C = {1}`, collecting the `k` delivered receiver bits. -/
private def stringOTRecoverLoop (M : ℕ) (c : StringOTCipher) :
    ℕ → ProbOracleComp RealNetSpec (List Bool)
  | 0 => pure []
  | k + 1 => do
    let bits ← stringOTRecoverLoop M c k
    let bit ← recoverStepProg M c k
    return bits ++ [bit]

/-- Network-only extraction tail: when `r` carries a disjoint cipher, recover `M + 2` sub-OT bits
and unmask `(ct0, ct1)` via `maskMsg`. -/
private def stringOTExtractTail (κ : ℕ) (r : RealNetR) :
    ProbOracleComp RealNetSpec (Option (Bool × Bool)) :=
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
`⟨[m₀], [m₁]⟩` to honest sender `0`, and triggering `readCipher`. -/
private noncomputable def stringOTDisjointPrefix :
    ProbOracleComp StringOTExecSpec (Bool × Bool × RealNetR) := do
  let m0 ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let m1 ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let _ ← queryParty 0 (.send ⟨[m0], [m1]⟩)
  let r ← queryAdv (.inr (.outer .readCipher))
  return (m0, m1, r)

/-- `4`-call environment testing whether `readCipher` emits pointwise disjoint `M`-bit seeds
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
  | 0 => .pure _ 0
  | k + 1 => ((stringOTRecoverLoop_isQueryBounded M c k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
        fun _ => (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

private theorem stringOTDisjointPrefix_isQueryBounded :
    OracleComp.IsQueryBounded stringOTDisjointPrefix 4 :=
  let hs := Machine.isQueryBounded_sample (I := StringOTExecSpec)
    ((ProbComp.isCostBounded_uniform_iff _ Bool 1).mpr le_rfl)
  (hs.bind fun _ => hs.bind fun _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- `stringOTDisjointCheckTest` uses at most `4` calls/samples. -/
theorem ucWithinCalls_stringOTDisjointCheckTest (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 4 (stringOTDisjointCheckTest κ z) :=
  (stringOTDisjointPrefix_isQueryBounded.bind_pure).mono (by omega)

/-- `stringOTDisjointExtractTest` uses at most `9 * κ + 37` calls/samples. -/
theorem ucWithinCalls_stringOTDisjointExtractTest (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ (9 * κ + 37) (stringOTDisjointExtractTest κ z) :=
  (stringOTDisjointPrefix_isQueryBounded.bind fun (_, _, r) =>
    (Machine.isQueryBounded_liftRightProgram _ (show OracleComp.IsQueryBounded
        (stringOTExtractTail κ r) (9 * κ + 33) from by
      rcases r with _ | (((_ | c) | _) | _) <;> try exact .pure _ _
      dsimp only [stringOTExtractTail]
      split_ifs
      · exact ((stringOTRecoverLoop_isQueryBounded _ c _).bind_pure).mono (by omega)
      · exact .pure _ _)).bind_pure).mono (by omega)

/-! ### 5a. Real-world `(3 / 4) ^ (3 * κ + 9)` evaluation for `C = {1}` -/

section RealDisjointLowerBound

private def disjointCipherOf (M : ℕ) (m0 m1 : Bool) (r0 r1 seed0 seed1 : List Bool) :
    StringOTCipher :=
  { seed0, seed1
    ct0 := maskMsg false 1 M [m0] seed0 r0
    ct1 := maskMsg true 1 M [m1] seed1 r1 }

private def disjointSenderState (M : ℕ) (m0 m1 : Bool) (r0 r1 seed0 seed1 : List Bool) :
    StringOTState :=
  { sender :=
      { msgs := some (fitOTMessages 1 ⟨[m0], [m1]⟩)
        masks := some (r0, r1)
        sentCipher := some (disjointCipherOf M m0 m1 r0 r1 seed0 seed1) } }

private theorem realRun_stringOTDisjointPrefix {α : Type} (κ : ℕ)
    (cont : Bool × Bool × RealNetR → ProbOracleComp StringOTExecSpec α) :
    realRun (fun _ => 1) κ {1} (stringOTDisjointPrefix >>= cont) ({}, fun _ => {}) =
      (PMF.uniformOfFintype Bool).bind fun m0 =>
      (PMF.uniformOfFintype Bool).bind fun m1 =>
      (uniformList (3 * κ + 11)).bind fun r0 =>
      (uniformList (3 * κ + 11)).bind fun r1 =>
      (uniformList (3 * κ + 9)).bind fun seed0 =>
      (uniformList (3 * κ + 9)).bind fun seed1 =>
        realRun (fun _ => 1) κ {1}
          (cont (m0, m1, .inr (.inl (.cipher (some
            (disjointCipherOf (3 * κ + 9) m0 m1 r0 r1 seed0 seed1))))))
          (disjointSenderState (3 * κ + 9) m0 m1 r0 r1 seed0 seed1,
            sendSubState r0 r1 (3 * κ + 11) (fun _ => {})) := by
  simp only [stringOTDisjointPrefix, queryParty, queryAdv, bind_assoc, pure_bind,
    realRun_sample_bind, stringot_simps]
  exact pmf_bind2_congr fun m0 _ m1 _ => by
    rw [realRun_query_bind, realStep_party0_send_of_none (fun _ => 1) κ (by decide) ⟨[m0], [m1]⟩
      rfl, show stringOTCount (fun _ => 1) κ = 3 * κ + 11 by grind]
    simp only [uniformList, stringot_simps]
    refine pmf_bind2_congr fun _ _ _ _ => ?_
    rw [realRun_query_bind, realStep_outer_readCipher_active (len := fun _ => 1) κ (by decide) rfl
      rfl rfl, one_mul, show stringOTHashInput (fun _ => 1) κ = 3 * κ + 9 by grind]
    simp only [uniformList, stringot_simps, disjointCipherOf, disjointSenderState,
      fitOTMessages_eq (l := 1) (msgs := ⟨[m0], [m1]⟩) rfl rfl, Fin.isValue]

private theorem prob_uniformList_disjoint (M : ℕ) :
    ((uniformList M).bind fun s0 => (uniformList M).bind fun s1 =>
        PMF.pure (decide (s0.length = M ∧ s1.length = M ∧
          ∀ t : Fin M, !(s0.getD t.val false && s1.getD t.val false)))) true =
      ((3 : ℝ≥0∞) / 4) ^ M := by
  trans ((PMF.uniformOfFintype (BitString M × BitString M)).map
      fun p => decide (∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true))) true
  · exact congrArg (fun μ : PMF Bool => μ true) <| by
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp only [uniformList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      exact pmf_bind2_congr fun p0 _ p1 _ => congrArg PMF.pure <| decide_eq_decide.mpr <| by
        simp only [List.length_ofFn, true_and, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          Fin.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
        exact forall_congr' fun t => by cases p0 t <;> cases p1 t <;> decide
  · simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow,
      show (2 * 2 : ℕ) = 4 by norm_num, ENNReal.div_eq_inv_mul, eq_comm (a := true),
      decide_eq_true_eq, card_disjoint_bitPair, Nat.cast_pow, Nat.cast_ofNat]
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
    let c := disjointCipherOf M m0 m1 r0 r1 seed0 seed1
    (maskMsg b 1 M (c.ct b) (c.seed b) (recoveredBits M c r0 r1 (M + 2))).getD 0 false =
      if b then m1 else m0 := by
  intro c
  have hhash : LinearHash.hash (branchMat b 1 M (block (ofList (1 * M) (c.seed b))))
        (ofList (2 * 1 + M) (recoveredBits M c r0 r1 (M + 2))) =
      LinearHash.hash (branchMat b 1 M (block (ofList (1 * M) (c.seed b))))
        (ofList (2 * 1 + M) (if b then r1 else r0)) := funext fun j =>
    Subsingleton.elim j 0 ▸ by
      simp only [LinearHash.hash, branchMat_dotProduct, Fin.val_zero]
      refine congrArg₂ (· + ·)
        (by cases b <;> simp [recoveredBits, recoveredBit, ofList, List.getD_eq_getElem?_getD,
              show ¬ M + 1 ≤ M by omega, Nat.add_comm])
        (Finset.sum_congr rfl fun t _ => by
          have hdt := hdisj t
          simp only [recoveredBits, block, ofList, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range, show 1 + t.val < M + 2 by omega, Option.map_some, Option.getD_some,
            recoveredBit, show 1 + t.val ≠ 0 by omega, ↓reduceIte, show 1 + t.val ≤ M by omega,
            Nat.add_sub_cancel_left] at hdt ⊢
          cases b <;> cases h0 : seed0[t.val]?.getD false <;>
            cases h1 : seed1[t.val]?.getD false <;>
            simp_all [c, disjointCipherOf, StringOTCipher.seed, Bool.mul_eq_and])
  suffices h : maskMsg b 1 M (c.ct b) (c.seed b) (recoveredBits M c r0 r1 (M + 2)) =
      [if b then m1 else m0] from congrArg (·.getD 0 false) h
  rw [← BitString.ofFn_ofList (by simp [recoveredBits, Nat.add_comm] :
      (recoveredBits M c r0 r1 (M + 2)).length = 2 * 1 + M), maskMsg_ofFn, hhash, ← maskMsg_ofFn,
    BitString.ofFn_ofList (by cases b <;> simp [hr0, hr1, Nat.add_comm])]
  cases b <;> simp [c, disjointCipherOf, ofList]

private def recoverSubAfter (M : ℕ) (c : StringOTCipher) (r0 r1 : List Bool) (k sid : ℕ) :
    OTState Bool :=
  if sid < k then
    let b := if sid = 0 then false else if sid ≤ M then c.seed1.getD (sid - 1) false else true
    { senderMsgs := some ⟨r0.getD sid false, r1.getD sid false⟩
      receiverChoice := some b
      delivered := true }
  else sendSubState r0 r1 (M + 2) (fun _ => {}) sid

private theorem realRun_liftNet_sub_bind {α : Type} (κ sid : ℕ)
    (q : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (cont : RealNetR → ProbOracleComp StringOTExecSpec α)
    (s : StringOTState × (ℕ → OTState Bool)) :
    realRun (fun _ => 1) κ {1} (liftNet (queryNet (.inr (.sub sid q))) >>= cont) s =
      let p := routedPure {1} fotBoolInput fotBoolBackdoor q (s.2 sid)
      realRun (fun _ => 1) κ {1} (cont (.inr (.inr p.1))) (s.1, Function.update s.2 sid p.2) := by
  rw [liftNet, queryNet, Machine.liftRightProgram_query, realRun_query_bind, realStep_sub,
    PMF.pure_bind]

private theorem real_stringOTRecoverStep (κ k : ℕ) (c : StringOTCipher) (sH : StringOTState)
    (r0 r1 : List Bool) (hlt : k < 3 * κ + 11) :
    let M := 3 * κ + 9
    realRun (fun _ => 1) κ {1} (liftNet (recoverStepProg M c k))
        (sH, recoverSubAfter M c r0 r1 k) =
      PMF.pure (recoveredBit M c r0 r1 k, (sH, recoverSubAfter M c r0 r1 (k + 1))) := by
  intro M
  simp only [recoverStepProg, liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_pure,
    realRun_liftNet_sub_bind, routedPure, recoverSubAfter, sendSubState, M, hlt, lt_irrefl,
    ↓reduceIte, fotBoolInput, fotBoolBackdoor, Option.isNone_none, Function.update_self,
    OTState.receiverOutput, OTMessages.select, realRun_pure]
  exact congrArg PMF.pure <| Prod.ext
    (by by_cases hk0 : k = 0 <;> by_cases hkM : k ≤ M <;>
      simp [recoveredBit, hk0, hkM, List.getD_eq_getElem?_getD, M])
    (Prod.ext rfl <| _root_.funext fun sid => by
      grind [Function.update_self, Function.update_of_ne, recoverSubAfter])

private theorem realRun_stringOTRecoverLoop (κ : ℕ) (c : StringOTCipher) (sH : StringOTState)
    (r0 r1 : List Bool) :
    let M := 3 * κ + 9
    ∀ k ≤ M + 2,
      realRun (fun _ => 1) κ {1} (liftNet (stringOTRecoverLoop M c k))
          (sH, sendSubState r0 r1 (M + 2) (fun _ => {})) =
        PMF.pure (recoveredBits M c r0 r1 k, (sH, recoverSubAfter M c r0 r1 k))
  | 0, _ => by
    have h0 : recoverSubAfter (3 * κ + 9) c r0 r1 0 = sendSubState r0 r1 (3 * κ + 9 + 2)
        (fun _ => {}) := funext fun _ => by simp [recoverSubAfter]
    simp [stringOTRecoverLoop, liftNet, recoveredBits, h0]
  | k + 1, hk => by
    simp only [stringOTRecoverLoop, liftNet, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_pure, realRun_bind, realRun_stringOTRecoverLoop κ c sH r0 r1 k
        (by omega), real_stringOTRecoverStep κ k c sH r0 r1 (by omega), realRun_pure,
      stringot_simps, recoveredBits, List.range_succ, List.map_append, List.map_singleton]

private theorem succProbability_stringOTDisjoint_real_eq (κ : ℕ)
    (test : UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool)) RealNetQ RealNetR)
    (hC : test.corrupted = {1})
    (cont : Bool × Bool × RealNetR → ProbOracleComp StringOTExecSpec Bool)
    (henv : test.env κ test.aux = stringOTDisjointPrefix >>= cont)
    (hcont : ∀ (m0 m1 : Bool) (r0 r1 seed0 seed1 : List Bool),
      r0.length = 3 * κ + 11 → r1.length = 3 * κ + 11 →
      seed0.length = 3 * κ + 9 → seed1.length = 3 * κ + 9 →
      let M := 3 * κ + 9
      (realRun (fun _ => 1) κ {1}
        (cont (m0, m1, .inr (.inl (.cipher (some (disjointCipherOf M m0 m1 r0 r1 seed0 seed1))))))
        (disjointSenderState M m0 m1 r0 r1 seed0 seed1,
          sendSubState r0 r1 (3 * κ + 11) (fun _ => {}))).map Prod.fst =
        PMF.pure (decide (seed0.length = M ∧ seed1.length = M ∧
          ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)))) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1)) test κ) =
      ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) := by
  rw [ucDummyGame, ucGame, hC, Game.succProbability_eq_iff_apply_true_eq, exec_dummyAdversary,
    eval_run_corruptRouter_stringOTProtocol_eq_eager, eval_run_stringOTRealEager, henv,
    realRun_stringOTDisjointPrefix, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_ofNat,
    ← prob_uniformList_disjoint (3 * κ + 9)]
  simp only [PMF.map_bind]
  refine congrArg (· true) <| (pmf_bind2_congr fun m0 _ m1 _ => pmf_bind2_congr fun r0 hr0 r1 hr1 =>
    pmf_bind2_congr fun seed0 hs0 seed1 hs1 => hcont m0 m1 r0 r1 seed0 seed1
      (length_of_mem_support_uniformList hr0) (length_of_mem_support_uniformList hr1)
      (length_of_mem_support_uniformList hs0) (length_of_mem_support_uniformList hs1)).trans ?_
  simp only [PMF.bind_const]

/-- Real-world success probability on `stringOTDisjointCheckTest` equals `(3 / 4) ^ (3 * κ + 9)`. -/
theorem succProbability_stringOTDisjointCheck_real (κ : ℕ) (z : List Bool) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1))
      (stringOTDisjointCheckTest κ z) κ) = ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) :=
  succProbability_stringOTDisjoint_real_eq κ (stringOTDisjointCheckTest κ z) rfl
    (fun (_, _, r) => pure (disjointCipher (3 * κ + 9) r)) rfl fun _ _ _ _ _ _ _ _ _ _ => by
      simp only [realRun_pure, PMF.pure_map, disjointCipher, disjointCipherOf, length_maskMsg,
        true_and]

private theorem realRun_stringOTDisjointExtract_inner (κ : ℕ) (m0 m1 : Bool)
    {r0 r1 seed0 seed1 : List Bool} (hr0 : r0.length = 3 * κ + 11) (hr1 : r1.length = 3 * κ + 11)
    (hs0 : seed0.length = 3 * κ + 9) (hs1 : seed1.length = 3 * κ + 9) :
    let M := 3 * κ + 9
    (realRun (fun _ => 1) κ {1}
        (liftNet (stringOTExtractTail κ (.inr (.inl (.cipher (some
          (disjointCipherOf M m0 m1 r0 r1 seed0 seed1)))))) >>= fun res =>
          pure (otGuessMatch m0 m1 res))
        (disjointSenderState M m0 m1 r0 r1 seed0 seed1,
          sendSubState r0 r1 (3 * κ + 11) (fun _ => {}))).map Prod.fst =
      PMF.pure (decide (seed0.length = M ∧ seed1.length = M ∧
        ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false))) := by
  intro M
  have hdjEq : disjointCipher (3 * κ + 9) (.inr (.inl (.cipher (some
      (disjointCipherOf M m0 m1 r0 r1 seed0 seed1))))) =
      decide (∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)) := by
    simp [disjointCipher, disjointCipherOf, length_maskMsg, hs0, hs1, M]
  dsimp only [stringOTExtractTail]
  by_cases hdj : ∀ t : Fin M, !(seed0.getD t.val false && seed1.getD t.val false)
  · have hm0 := unmask_recoveredBits false M m0 m1 r0 r1 seed0 seed1 hr0 hr1 hdj
    have hm1 := unmask_recoveredBits true M m0 m1 r0 r1 seed0 seed1 hr0 hr1 hdj
    simp only [disjointCipherOf, StringOTCipher.ct_false, StringOTCipher.ct_true,
      StringOTCipher.seed_false, StringOTCipher.seed_true, Bool.false_eq_true, ↓reduceIte]
      at hm0 hm1
    simp only [hdjEq, decide_eq_true hdj, ↓reduceIte, liftNet, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_pure, bind_assoc, realRun_bind]
    rw [show realRun (fun _ => 1) κ {1} (Machine.liftRightProgram _ _) _ = _ from
      realRun_stringOTRecoverLoop κ _ _ r0 r1 (M + 2) le_rfl]
    simp only [PMF.pure_bind, realRun_pure, PMF.pure_map, disjointCipherOf, otGuessMatch,
      hm0, hm1, hs0, hs1, show 3 * κ + 9 = M from rfl, hdj, and_self, implies_true, decide_true]
  · simp only [hdjEq, Bool.false_eq_true, ↓reduceIte, liftNet,
      Machine.liftRightProgram_pure, pure_bind, realRun_pure, PMF.pure_map, otGuessMatch, hdj,
      and_false, decide_false]

/-- Real-world success probability on `stringOTDisjointExtractTest` equals
`(3 / 4) ^ (3 * κ + 9)`. -/
theorem succProbability_stringOTDisjointExtract_real (κ : ℕ) (z : List Bool) :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1))
      (stringOTDisjointExtractTest κ z) κ) = ((3 / 4 : ℝ≥0) ^ (3 * κ + 9)) :=
  succProbability_stringOTDisjoint_real_eq κ (stringOTDisjointExtractTest κ z) rfl
    (fun (m0, m1, r) => liftNet (stringOTExtractTail κ r) >>= fun res =>
      pure (otGuessMatch m0 m1 res)) rfl fun _ _ _ _ _ _ =>
    realRun_stringOTDisjointExtract_inner κ _ _

end RealDisjointLowerBound

/-! ### 5b. Universal ideal-world `≤ 1 / 2 * q_S` bound and `0`-error impossibility (`C = {1}`) -/

section IdealDisjointLowerBound

private abbrev IdealOTNetSpec :=
  netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)

private abbrev StringOTEnv :=
  Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) RealNetQ RealNetR

private noncomputable def evalFotPre {γ : Type} (κ : ℕ) (m0 m1 ab : Bool)
    (p : ProbOracleComp IdealOTNetSpec γ) : PMF γ :=
  (Prod.fst <$> Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
      (liftNet p)
      (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ :
        (corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).State))).eval

private noncomputable def evalFotAvg {γ : Type} (κ : ℕ) (ab : Bool)
    (p : Bool → Bool → ProbOracleComp IdealOTNetSpec γ) : PMF γ :=
  (PMF.uniformOfFintype Bool).bind fun m0 =>
    (PMF.uniformOfFintype Bool).bind fun m1 => evalFotPre κ m0 m1 ab (p m0 m1)

private theorem runFrom_fotFixedLen_eq_fot {α : Type} (κ : ℕ) (msgs : OTMessages (List Bool))
    (prog : ProbOracleComp IdealOTNetSpec α)
    (s : OTState (List Bool)) (hs : s.senderMsgs = some msgs) :
    (corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen (fun _ => 1)).toProtocol κ {1})).runFrom
        (liftNet prog) (⟨1, s⟩ : FixedLenOTState) =
      Prod.map _root_.id (fun s' : OTState (List Bool) => (⟨1, s'⟩ : FixedLenOTState)) <$>
        (corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})).runFrom
          (liftNet prog) s := by
  induction prog using OracleComp.induction generalizing s with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · uc_norm [show OracleComp.query (spec := probOracleSpec IdealOTNetSpec) (.inl k) =
          ProbOracleComp.sample (ProbComp.unifFin k) from rfl, liftNet]
      exact bind_congr fun c => ih c s hs
    · rcases s with ⟨_, rc, dl, ab⟩
      subst hs
      let F0 := corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})
      let F1 := corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen (fun _ => 1)).toProtocol κ {1})
      obtain ⟨r, s', h0, h1, hs'⟩ : ∃ (r : _) (s' : OTState (List Bool)),
          (F0.handle (.inr q)).run ⟨some msgs, rc, dl, ab⟩ = pure (r, s') ∧
          (F1.handle (.inr q)).run ⟨1, ⟨some msgs, rc, dl, ab⟩⟩ = pure (r, ⟨1, s'⟩) ∧
          s'.senderMsgs = some msgs := by
        rcases q with ⟨i, x⟩ | bq <;> [fin_cases i <;> cases x; cases bq] <;>
          cases ab <;> cases dl <;> cases rc <;> exact ⟨_, _, rfl, rfl, rfl⟩
      dsimp only [F0, F1] at h0 h1
      uc_norm [show OracleComp.query (spec := probOracleSpec IdealOTNetSpec) (.inr q) =
          ProbOracleComp.query q from rfl, liftNet, h1, h0]
      exact ih r s' hs'

private theorem absorbAdversary_disjoint_eq (κ : ℕ) (z : List Bool) (S : IdealOTSim)
    (tail : Bool → Bool → RealNetR → ProbOracleComp RealNetSpec Bool) :
    (exec (fotFixedLen (fun _ => 1)).toProtocol S {1}
        (fun _ _ => stringOTDisjointPrefix >>= fun (m0, m1, r) => liftNet (tail m0 m1 r))
        κ z).eval =
      (S κ {1}).init.eval.bind fun sS =>
        evalFotAvg κ false fun m0 m1 =>
          ((S κ {1}).handle (.inr (.outer .readCipher))).run sS >>=
            fun (r, sS') => (fun x => x.1) <$> (S κ {1}).runFrom (tail m0 m1 r) sS' := by
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen (fun _ => 1)).toProtocol κ {1})
  let L := partySpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
  let s0 : F.State := ({ msgLen := 1 } : FixedLenOTState)
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  dsimp only [absorbAdversary, Machine.link, liftAdversary]
  rw [Machine.eval_run_eq_bind_closeEval, show F.init.eval = PMF.pure s0 from ProbComp.eval_pure s0,
    PMF.pure_bind, Machine.closeEval_runFrom_sample_bind (M := F), PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sS _ => ?_
  simp only [stringOTDisjointPrefix, bind_assoc, pure_bind, evalFotAvg, evalFotPre]
  rw [Machine.runFrom_sample_bind (M := Machine.liftRight L (S κ {1})), map_bind,
    Machine.closeEval_runFrom_sample_bind (M := F), ProbComp.eval_uniform, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => ?_
  rw [Machine.runFrom_sample_bind (M := Machine.liftRight L (S κ {1})), map_bind,
    Machine.closeEval_runFrom_sample_bind (M := F), ProbComp.eval_uniform, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun m1 _ => ?_
  let s1 : F.State := ({ msgLen := 1, ot := { senderMsgs := some ⟨[m0], [m1]⟩ } } : FixedLenOTState)
  rw [Machine.runFrom_bind, show (Machine.liftRight L (S κ {1})).runFrom
      (queryParty 0 (.send ⟨[m0], [m1]⟩)) sS =
      (fun r => (r, sS)) <$> queryParty 0 (.send ⟨[m0], [m1]⟩) from rfl,
    bind_map_left, map_bind, Machine.closeEval_runFrom_bind (M := F),
    show F.runFrom (queryParty 0 (.send ⟨[m0], [m1]⟩)) s0 = pure (none, s1) by
      uc_norm [corruptRouter_handle_inl_of_notMem _ _ (by decide : (0 : Fin 2) ∉ ({1} : Finset _)),
        s0, s1, F, IdealFunctionality.toProtocol, fotFixedLen, fotFixedLenInput, fitOTMessages],
    Machine.closeEval_pure, PMF.pure_bind]
  dsimp only
  change (Machine.closeEval (F.runFrom _ _)).map Prod.fst = _
  let s' : (S κ {1}).State := sS
  have htail : Prod.fst <$> (Machine.liftRight L (S κ {1})).runFrom
      (queryAdv (.inr (.outer .readCipher)) >>= fun r => liftNet (tail m0 m1 r)) sS =
      liftNet (((S κ {1}).handle (.inr (.outer .readCipher))).run s' >>=
        fun (r, sS') => (fun x => x.1) <$> (S κ {1}).runFrom (tail m0 m1 r) sS') := by
    have h1 := congrArg (Prod.fst <$> ·) (Machine.runFrom_liftRight_liftRightProgram L (S κ {1})
      (ProbOracleComp.query (.inr (.outer .readCipher)) >>= tail m0 m1) sS)
    have h2 := congrArg (fun p => Prod.fst <$> Machine.liftRightProgram L p)
      ((Machine.runFrom_bind (S κ {1}) (ProbOracleComp.query (.inr (.outer .readCipher)))
        (tail m0 m1) s').trans (congrArg (· >>= _) (Machine.runFrom_query (S κ {1}) _ s')))
    simpa only [liftNet, queryAdv, L, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.liftRightProgram_map, map_bind] using h1.trans h2
  rw [htail,
    show F.runFrom (liftNet _) s1 = _ from runFrom_fotFixedLen_eq_fot κ ⟨[m0], [m1]⟩ _ _ rfl]
  uc_norm [Machine.closeEval]

private theorem eval_fot_choose_step {γ : Type} (κ : ℕ) (m0 m1 b ab : Bool)
    (prog : (probOracleSpec IdealOTNetSpec) (.inr (.inl (1, .choose b))) →
      ProbOracleComp IdealOTNetSpec γ) :
    evalFotPre κ m0 m1 ab (ProbOracleComp.query (.inl (1, .choose b)) >>= prog) =
      (Prod.fst <$> Machine.closeProgram
        ((fotSelectedView [if b then m1 else m0]).runFrom
          (liftNet (prog (.inl none))) ⟨false, ab⟩)).eval := by
  dsimp only [evalFotPre]
  uc_norm [liftNet, show ((corruptRouter ({1} : Finset (Fin 2))
      ((fot (List Bool)).toProtocol κ {1})).handle (.inr (.inl (1, .choose b)))).run
      (⟨some ⟨[m0], [m1]⟩, none, false, ab⟩ : OTState (List Bool)) =
      pure (.inl none, (⟨some ⟨[m0], [m1]⟩, some b, false, ab⟩ : OTState (List Bool))) from rfl]
  cases b <;> uc_norm [runFrom_fot_corruptReceiver κ ⟨[m0], [m1]⟩ _ (liftNet (prog (.inl none)))
    ⟨false, ab⟩, OTMessages.select]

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

private lemma eval_fot_coin_swap {γ : Type} (κ kFin : ℕ) (ab : Bool)
    (p : Bool → Bool → Fin (kFin + 1) → ProbOracleComp IdealOTNetSpec γ) :
    evalFotAvg κ ab (fun m0 m1 => OracleComp.query (.inl kFin) >>= p m0 m1) =
      (ProbComp.unifFin kFin).eval.bind fun c => evalFotAvg κ ab (fun m0 m1 => p m0 m1 c) := by
  have hpre (m0 m1) : evalFotPre κ m0 m1 ab (OracleComp.query (.inl kFin) >>= p m0 m1) =
      (ProbComp.unifFin kFin).eval.bind fun c => evalFotPre κ m0 m1 ab (p m0 m1 c) := by
    change evalFotPre _ _ _ _ (ProbOracleComp.sample (ProbComp.unifFin kFin) >>= _) = _
    uc_norm [evalFotPre, liftNet]
  simp only [evalFotAvg, hpre]
  pmf_swap

private lemma eval_fotSelectedView_guard {β : Type} (κ : ℕ) (ab b : Bool) (gd : β → Bool)
    (k : probOracleSpec IdealOTNetSpec (.inr (.inl (1, .choose b))) →
      ProbOracleComp IdealOTNetSpec β)
    (tail : β → ProbOracleComp IdealOTNetSpec (Option (Bool × Bool))) :
    evalFotAvg κ ab (fun m0 m1 =>
      (ProbOracleComp.query (.inl (1, .choose b)) >>= k) >>=
        fun a => (fun res => gd a && otGuessMatch m0 m1 res) <$> tail a) true ≤
      (1 / 2 : ℝ≥0∞) * evalFotAvg κ ab (fun _ _ =>
        gd <$> (ProbOracleComp.query (.inl (1, .choose b)) >>= k)) true := by
  let view (s : Bool) : PMF (Bool × Option (Bool × Bool)) :=
    (Prod.fst <$> Machine.closeProgram ((fotSelectedView [s]).runFrom
      (liftNet (k (.inl none) >>= fun a => (fun res => (gd a, res)) <$> tail a))
      (⟨false, ab⟩ : (fotSelectedView [s]).State))).eval
  have hgd_eq (s : Bool) : (view s).map Prod.fst =
      (Prod.fst <$> Machine.closeProgram ((fotSelectedView [s]).runFrom
        (liftNet (gd <$> k (.inl none))) (⟨false, ab⟩ : (fotSelectedView [s]).State))).eval := by
    rw [show view s = _ from eval_fotSelectedView_split [s] ab _ _ _, PMF.map_bind]
    exact (Probability.PMF.bind_congr_on_support _ _ (fun p => PMF.pure (gd p.1)) fun ⟨a, _⟩ _ =>
      (PMF.map_comp _ _ _).trans (PMF.map_const _ (gd a))).trans (by uc_norm [liftNet,
        PMF.bind_pure_comp])
  have hsel := succProb_otGuessGame_guard_of_select b view Prod.fst fun p => pure p.2
  simp_rw [hgd_eq, ProbComp.eval_pure, PMF.pure_bind] at hsel
  exact (congrArg (· true) (pmf_bind2_congr fun _ _ _ _ => by
      simp only [view, bind_assoc, eval_fot_choose_step, eval_fotSelectedView_split [_],
        PMF.bind_bind]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => by simp [PMF.map])).le.trans <|
    hsel.trans (congrArg (fun μ => (1 / 2 : ℝ≥0∞) * μ true) (pmf_bind2_congr fun _ _ _ _ => by
      simpa only [map_bind] using eval_fot_choose_step ..).symm).le

private theorem ideal_preChoice_ratio {β : Type} (κ : ℕ) (ab : Bool)
    (subprog : ProbOracleComp IdealOTNetSpec β) (gd : β → Bool)
    (tail : β → ProbOracleComp IdealOTNetSpec (Option (Bool × Bool))) :
    evalFotAvg κ ab (fun m0 m1 =>
      subprog >>= fun a => (fun res => gd a && otGuessMatch m0 m1 res) <$> tail a) true ≤
      (1 / 2 : ℝ≥0∞) * evalFotAvg κ ab (fun _ _ => gd <$> subprog) true := by
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fot (List Bool)).toProtocol κ {1})
  induction subprog using OracleComp.induction generalizing ab with
  | pure a =>
    cases hgd : gd a
    · have hf (m0 m1 : Bool) : evalFotPre κ m0 m1 ab ((fun _ => false) <$> tail a) =
          PMF.pure false := by
        uc_norm [evalFotPre, liftNet]
        exact PMF.map_const _ false
      simp [evalFotAvg, hgd, hf]
    · have havg1 : evalFotAvg κ ab (fun _ _ => pure true) true = 1 := by
        uc_norm [evalFotAvg, evalFotPre, liftNet]
        simp
      have hpre := ENNReal.coe_le_coe.mpr
        (succProb_preChoice_fot κ (fun x : Bool => [x]) ab (tail a) pure)
      simp only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat,
        ← Game.succProbability_eq_iff_apply_true_eq.mp rfl, otGuessGame, ProbComp.eval_pure,
        PMF.pure_bind] at hpre
      simp only [pure_bind, hgd, Bool.true_and, map_pure, havg1, mul_one]
      dsimp only [evalFotAvg]
      refine le_trans (le_of_eq (congrArg (· true) (pmf_bind2_congr fun _ _ _ _ => ?_))) hpre
      uc_norm [evalFotPre, liftNet, PMF.bind_pure_comp]
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with kFin | q
    · simp_rw [bind_assoc, map_bind, eval_fot_coin_swap κ kFin ab]
      exact Probability.PMF.bind_apply_le_mul_bind_apply _ fun c => ih c ab
    · rcases fot_preChoice_step κ (fun x : Bool => [x]) ab q with ⟨rep, ab', hstep⟩ | ⟨b, rfl⟩
      · have havg {γ : Type} (p : Bool → Bool → _ → ProbOracleComp IdealOTNetSpec γ) :
            evalFotAvg κ ab (fun m0 m1 => OracleComp.query (Sum.inr q) >>= p m0 m1) =
              evalFotAvg κ ab' (fun m0 m1 => p m0 m1 rep) :=
          pmf_bind2_congr fun m0 _ m1 _ =>
            congrArg (fun x => (Prod.fst <$> Machine.closeProgram x).eval)
              (runFrom_liftNet_bind_of_pure F _ (by
                change F.runFrom (liftNet (ProbOracleComp.query q)) _ = pure (rep, _)
                uc_norm [liftNet, F, hstep m0 m1]))
        simp_rw [bind_assoc, map_bind, havg]
        exact ih rep ab'
      · exact eval_fotSelectedView_guard κ ab b gd k tail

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
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ← NNReal.coe_mul]
  refine NNReal.coe_le_coe.mpr <| ENNReal.coe_le_coe.mp ?_
  have hextr (m0 m1 r) : otGuessMatch m0 m1 <$> stringOTExtractTail κ r =
      (fun res => disjointCipher (3 * κ + 9) r && otGuessMatch m0 m1 res) <$>
        stringOTExtractTail κ r := by
    rcases r with _ | (((_ | c) | _) | _) <;> simp only [stringOTExtractTail] <;>
      (try split_ifs with h) <;> simp_all [otGuessMatch]
  dsimp only [ucGame, stringOTDisjointExtractTest, stringOTDisjointCheckTest]
  let tailE m0 m1 r :=
    (fun res => disjointCipher (3 * κ + 9) r && otGuessMatch m0 m1 res) <$> stringOTExtractTail κ r
  rw [ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
    ENNReal.coe_ofNat, ← Game.succProbability_eq_iff_apply_true_eq.mp rfl,
    ← Game.succProbability_eq_iff_apply_true_eq.mp rfl,
    show stringOTDisjointExtractEnv κ = fun _ _ => stringOTDisjointPrefix >>=
        fun (m0, m1, r) => liftNet (tailE m0 m1 r) from funext fun _ => funext fun _ => by
      simp only [stringOTDisjointExtractEnv, tailE, ← hextr, ← map_eq_pure_bind, liftNet,
        ← Machine.liftRightProgram_map],
    show stringOTDisjointCheckEnv κ = fun _ _ => stringOTDisjointPrefix >>=
        fun (_, _, r) => liftNet (pure (disjointCipher (3 * κ + 9) r)) from rfl,
    absorbAdversary_disjoint_eq κ z S tailE,
    absorbAdversary_disjoint_eq κ z S (fun _ _ r => pure (disjointCipher (3 * κ + 9) r))]
  exact Probability.PMF.bind_apply_le_mul_bind_apply _ fun sS => by
    simpa only [tailE, map_eq_pure_bind, Machine.runFrom_bind, Machine.runFrom_pure, bind_assoc,
      pure_bind] using ideal_preChoice_ratio κ false
      (((S κ {1}).handle (.inr (.outer .readCipher))).run sS)
      (fun x => disjointCipher (3 * κ + 9) x.1)
      (fun x => Prod.fst <$> (S κ {1}).runFrom (stringOTExtractTail κ x.1) x.2)

private lemma real_max_advantage_ge_third {p1 p2 a1 a2 c : ℝ}
    (hp2 : p2 ≤ 1 / 2 * p1) (ha1 : p1 - c ≤ a1) (ha2 : c - p2 ≤ a2) :
    1 / 3 * c ≤ max a1 a2 := by
  linarith [ha1.trans (le_max_left a1 a2), ha2.trans (le_max_right a1 a2)]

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
  have h1 := congrArg NNReal.toReal (succProbability_stringOTDisjointCheck_real κ z)
  have h2 := congrArg NNReal.toReal (succProbability_stringOTDisjointExtract_real κ z)
  simp only [ucDummyGame, ucGame, stringOTDisjointCheckTest, stringOTDisjointExtractTest,
    NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat] at h1 h2
  exact real_max_advantage_ge_third
    (succProbability_stringOTDisjointExtract_ideal_le_half_check S κ z)
    (by rw [advantage, Game.coe_advantage, abs_sub_comm]
        simpa only [ucGame, stringOTDisjointCheckTest, h1] using le_abs_self (_ : ℝ))
    (by simpa only [advantage, Game.coe_advantage, ucGame, stringOTDisjointExtractTest, h2] using
      le_abs_self (_ : ℝ))

private theorem not_disjoint_bound_of_lt (S : IdealOTSim) {B : ℝ} {κ qZ : ℕ}
    (hq : 9 * κ + 37 ≤ qZ) (hlt : B < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9))
    (hbound : ∀ (e : StringOTEnv) (m : ℕ), m ≤ qZ →
      (∀ z, OracleComp.IsQueryBounded (e κ z) m) →
      (advantage (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        (dummyAdversary 2 _ _) S {1} e κ [] : ℝ) ≤ B) : False :=
  not_le_of_gt hlt <| (exists_corruptReceiver_disjoint_advantage_ge S κ []).trans <| max_le
    (hbound (stringOTDisjointCheckEnv κ) 4 (by omega) (ucWithinCalls_stringOTDisjointCheckTest κ))
    (hbound (stringOTDisjointExtractEnv κ) (9 * κ + 37) hq
      (ucWithinCalls_stringOTDisjointExtractTest κ))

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
        ucWithinCalls ε := fun hInd =>
  not_disjoint_bound_of_lt S hq hlt fun e _ hm he =>
    NNReal.coe_le_coe.mpr (hInd κ qZ ⟨{1}, e, []⟩ ((he []).mono hm))

/-- No polynomial `EmulatesDummyWithin` bound achieves error strictly below
`(1 / 3) * (3 / 4) ^ (3 * κ + 9)` at any query polynomial `q` satisfying `9 * κ + 37 ≤ q.eval κ`.
-/
theorem not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ) (hq : 9 * κ + 37 ≤ q.eval κ)
    (hlt : (ε q κ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ EmulatesDummyWithin (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
        g ε := fun ⟨S, _, hadv⟩ =>
  not_disjoint_bound_of_lt S hq hlt fun e _ hm he => by
    let envAt : StringOTEnv := fun κ' z => if κ' = κ then e κ' z else pure false
    simpa only [advantage, exec, envAt, ↓reduceIte] using NNReal.coe_le_coe.mpr
      (hadv {1} envAt q (fun κ' z => if hκ : κ' = κ then by
        simpa only [envAt, hκ, ↓reduceIte] using hκ ▸ (he z).mono hm
      else by simpa only [envAt, hκ, ↓reduceIte] using
        (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)) κ [])

/-- `stringOTProtocol (fun _ => 1)` cannot `RealizesWithin` `fotFixedLen (fun _ => 1)` with any
simulator polynomial `g` and error strictly below `(1 / 3) * (3 / 4) ^ (3 * κ + 9)` at any query
polynomial `q` satisfying `9 * κ + 37 ≤ q.eval κ` (`0`-error realization is impossible when
`1 ∈ C`). -/
theorem not_stringOT_corruptReceiver_realizesWithin_of_lt
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hq : 9 * κ + 37 ≤ q.eval κ)
    (hlt : (ε 1 q κ : ℝ) < (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (3 * κ + 9)) :
    ¬ RealizesWithin (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)) g ε := fun hReal =>
  let ⟨pD, _, hdum⟩ := hReal.emulatesDummyWithin
  not_stringOT_corruptReceiver_emulatesDummyWithin_of_lt pD q κ hq hlt hdum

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
        (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol Φ ε := fun hEm =>
  let ⟨S, w⟩ := hEm (dummyAdversary 2 _ _) fun κ' C =>
    (dummyAdversary_polyBounded 2 _ _ κ' C).mono (by simpa only [Polynomial.eval_one] using hqA κ')
  not_disjoint_bound_of_lt S hqZ hlt fun e _ hm he => NNReal.coe_le_coe.mpr <| by
    simpa only [advantage, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using
      w.bound κ qZ {1} e (fun _ => pure []) ⟨hC1, fun z _ => (he z).mono hm⟩

end IdealDisjointLowerBound

end Cslib.Crypto.Protocols.UC
