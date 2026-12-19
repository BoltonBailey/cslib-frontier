/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCallProfile
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Security
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call-Bounded UC Security of `fHCom`, `fHCom2`, and `fHComAnd`

Non-asymptotic, explicit call-budgeted UC emulation bounds, protocol/simulator activation cost
formulas, corruption-pattern analyses, non-vacuity checks, and sharpness witnesses for the
unconditional XOR-homomorphic commitment and committed-AND stack (`fHCom`, `fHCom2`, `fHComAnd`)
in the statistical, call-bounded, fixed-party, static-corruption, pull-only UC model.

Every theorem in this file operates for **arbitrary** capacity schedules `cap : ℕ → ℕ` (without
requiring `PolynomiallyBounded cap`, since `hComProtocol0` and `stringOTProtocol` depend on
`cap κ` only at the current security parameter `κ`).

## Corruption-pattern structure

For two-party `fHCom sender cap` and `fHCom2 cap`, the static corruption set `C : Finset (Fin 2)`
falls into four cases:

1. `C = ∅` or `C = Finset.univ`: in both the `fotFixedLen`-hybrid (`hComProtocolOfFotFixedLen`,
   `hCom2ProtocolOfFotFixedLen`) and the 1-out-of-2 bit-OT hybrid (`hComProtocolOfFot`,
   `hCom2ProtocolOfFot`), simulation is **exact** (error `0`).
2. `C = {sender}`: only the one-sided `hCom0` cheating-committer error
   `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` (and in `hCom2ProtocolOfFot`, the opposite-direction
   `stringOT` privacy-amplification term `((b + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ (κ + 1)`) arises.
3. `C = {1 - sender}`: `hCom0` itself has error `0`, and only the dynamic `stringOT` reduction
   contributes `((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ (κ + 1)`.
4. Crucially, `C` cannot equal `{0}` and `{1}` simultaneously, so `hCom2` incurs only one copy of
   the `fHCom` error and (under `fot Bool`) one copy of the `stringOT` error, rather than `2 *`.

For `hComAndProtocolOfFot cap`, composing `comAndHybrid cap` adds `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`
across all `C` (plus `hCom2FotError` on single-party corruptions `{0}` or `{1}`).

## Non-vacuity and sharpness

* **Realizability / non-vacuity:** at `cap := fun κ => κ + 4`, `κ = 80`, `qA = 4`, `qZ = 340`,
  `hCom0HonestEnv 0 1 true false 80 []` lies strictly within `ucWithinCalls 80 340`, runs with
  output `true` (`eval = PMF.pure true`), and both `hComFixedLenError 0 {0} 80 < 1` and
  `hComAndFotError cap {0} 80 (ucAbsorbBound 340 4) < 1`.
* **Soundness sharpness (`κ = 0`):** at `κ = 0`, `C = {0}`, `cap := fun _ => 3`, the explicit
  18-call environment `comAndCheatEnv` convinces honest party `1` of a false AND proof on
  `(true, true, false)` in `comAndProtocol cap` with probability `1`, whereas `(fHComAnd cap)`
  maintains `AndConsistent` across all simulators `S`, yielding exact `advantage = 1` and refuting
  `Game.IndistinguishableWithin`, `ConcreteWitness`, and `ConcreteEmulates` whenever `ε < 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.hComProtocolOfFot_isBounded`,
  `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFot_isBounded`,
  `Cslib.Crypto.Protocols.UC.hComAndProtocolOfFot_isBounded`: protocol activation call budgets
  for arbitrary `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.hComProtocolOfFotFixedLen_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.hComProtocolOfFot_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFot_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.hComAndProtocolOfFot_dummy_exists` (and their `ConcreteEmulates`
  theorems), alongside `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFotFixedLen_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.comAndProtocol_dummy_indistinguishableWithin`, and
  `Cslib.Crypto.Protocols.UC.comAndProtocol_concreteEmulates`: explicit concrete UC emulation
  bounds across all corruption patterns.
* `Cslib.Crypto.Protocols.UC.advantage_comAndCheatEnv_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_comAndCheatEnv`,
  `Cslib.Crypto.Protocols.UC.not_concreteWitness_comAndCheatEnv`,
  `Cslib.Crypto.Protocols.UC.not_concreteEmulates_comAndCheatEnv`: exact `1`-advantage soundness
  sharpness at `κ = 0`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Explicit activation call-budget helpers -/

section ActivationBudgets

/-- Per-activation call budget of `hComSim0 cap` (`4 * κ + 3`). -/
@[expose] def hComSimBudget (κ : ℕ) : ℕ :=
  4 * κ + 3

/-- Per-activation call budget of `stringOTSim len` (`8`). -/
@[expose] def stringOTSimBudget : ℕ :=
  8

/-- Per-activation dummy-simulator call budget of `hComProtocolOfFot sender cap` (`72 * κ + 71`).
-/
@[expose] def hComFotDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound (hComSimBudget κ) (2 * stringOTSimBudget + 1)

/-- Per-activation dummy-simulator call budget of `hCom2ProtocolOfFotFixedLen cap`
(`16 * κ + 15`). -/
@[expose] def hCom2FotFixedLenDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound 1 (ucMultiSimBound 2 (hComSimBudget κ))

/-- Per-activation dummy-simulator call budget of `hCom2ProtocolOfFot cap` (`288 * κ + 287`). -/
@[expose] def hCom2FotDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound 1 (ucMultiSimBound 2 (hComFotDummySimBudget κ))

/-- Per-activation call budget of `comAndSim cap` (`κ + 2`). -/
@[expose] def comAndSimBudget (κ : ℕ) : ℕ :=
  κ + 2

/-- Per-activation dummy-simulator call budget of `hComAndProtocolOfFot cap`. -/
@[expose] def hComAndFotDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound (comAndSimBudget κ) (hCom2FotDummySimBudget κ + 1)

/-- Per-activation call budget of `hComProtocolOfFot sender cap` for an arbitrary `cap`. -/
@[expose] def hComFotProtocolBudget (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (8 * κ + 3) * (16 * cap κ + 22 * κ + 13)

/-- Per-activation call budget of `hCom2ProtocolOfFot cap` for an arbitrary `cap`. -/
@[expose] def hCom2FotProtocolBudget (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  6 * hComFotProtocolBudget cap κ + 2

/-- Per-activation call budget of `hComAndProtocolOfFot cap` for an arbitrary `cap`. -/
@[expose] def hComAndFotProtocolBudget (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (3 * κ + 5) * (hCom2FotProtocolBudget (extCap cap) κ + 1) +
    hCom2FotProtocolBudget (extCap cap) κ

private theorem hComHybrid0_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComHybrid0 cap κ C).IsBounded (8 * κ + 1) := by
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat] using hComHybrid0_polyBounded cap κ C

private theorem composeDyn_congr_at {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ₁ ρ₂ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {σ₁ σ₂ : Protocol n SubIn SubOut NQ NR} {κ : ℕ} {C : Finset (Fin n)}
    (hρ : ρ₁ κ C = ρ₂ κ C) (hσ : σ₁ κ C = σ₂ κ C) :
    composeDyn ρ₁ σ₁ κ C = composeDyn ρ₂ σ₂ κ C := by
  dsimp only [composeDyn]
  rw [hρ, hσ]

private theorem composeFamily_congr_at {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ₁ ρ₂ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ₁ σ₂ : Fin m → Protocol n SubIn SubOut NQ NR} {κ : ℕ} {C : Finset (Fin n)}
    (hρ : ρ₁ κ C = ρ₂ κ C) (hσ : ∀ j, σ₁ j κ C = σ₂ j κ C) :
    composeFamily ρ₁ σ₁ κ C = composeFamily ρ₂ σ₂ κ C := by
  dsimp only [composeFamily, pkgComposeHetFamily, hetSessionRouter]
  rw [hρ]
  congr 1
  congr 1
  funext j
  exact congrArg (routeCorrupt C) (hσ j)

private theorem embedPair_congr_at {n : ℕ} {In Out NQ NR : Type}
    {π₁ π₂ : Protocol 2 In Out NQ NR} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {κ : ℕ} {C : Finset (Fin n)}
    (hπ : π₁ κ (pairCorrupt p0 p1 hne C) = π₂ κ (pairCorrupt p0 p1 hne C)) :
    π₁.embedPair p0 p1 hne κ C = π₂.embedPair p0 p1 hne κ C := by
  dsimp only [Protocol.embedPair]
  rw [hπ]

private theorem stringOTProtocol_eq_const (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    stringOTProtocol len κ C = stringOTProtocol (fun _ => len κ) κ C :=
  composeDyn_congr_at rfl rfl

private theorem hComProtocolOfFot_eq_const (sender : Fin 2) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) :
    hComProtocolOfFot sender cap κ C = hComProtocolOfFot sender (fun _ => cap κ) κ C := by
  fin_cases sender
  · exact composeDyn_congr_at rfl (stringOTProtocol_eq_const (hComOTLen cap) κ C)
  · exact embedPair_congr_at 1 0 (by decide)
      (composeDyn_congr_at rfl (stringOTProtocol_eq_const (hComOTLen cap) κ _))

private theorem hCom2ProtocolOfFot_eq_const (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    hCom2ProtocolOfFot cap κ C = hCom2ProtocolOfFot (fun _ => cap κ) κ C :=
  composeFamily_congr_at rfl fun s => hComProtocolOfFot_eq_const s cap κ C

/-- Every activation of `hComProtocolOfFot sender cap` makes at most
`hComFotProtocolBudget cap κ` calls, for any `cap : ℕ → ℕ`. -/
theorem hComProtocolOfFot_isBounded (sender : Fin 2) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) :
    (hComProtocolOfFot sender cap κ C).IsBounded (hComFotProtocolBudget cap κ) := by
  rw [hComProtocolOfFot_eq_const]
  have hpb := hComProtocolOfFot_polyBounded sender (cap := fun _ => cap κ)
    (pCap := Polynomial.C (cap κ)) fun _ => by simp
  simpa [hComFotProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat] using hpb κ C

/-- Every activation of `hCom2ProtocolOfFot cap` makes at most `hCom2FotProtocolBudget cap κ`
calls, for any `cap : ℕ → ℕ`. -/
theorem hCom2ProtocolOfFot_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hCom2ProtocolOfFot cap κ C).IsBounded (hCom2FotProtocolBudget cap κ) := by
  rw [hCom2ProtocolOfFot_eq_const]
  have hpb := hCom2ProtocolOfFot_polyBounded (cap := fun _ => cap κ)
    (pCap := Polynomial.C (cap κ)) fun _ => by simp
  simpa [hCom2FotProtocolBudget, hComFotProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] using hpb κ C

private theorem comAndHybrid_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndHybrid cap κ C).IsBounded (3 * κ + 4) := by
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] using
    comAndHybrid_polyBounded cap κ C

/-- Every activation of `hComAndProtocolOfFot cap` makes at most `hComAndFotProtocolBudget cap κ`
calls, for any `cap : ℕ → ℕ`. -/
theorem hComAndProtocolOfFot_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComAndProtocolOfFot cap κ C).IsBounded (hComAndFotProtocolBudget cap κ) := by
  dsimp only [hComAndProtocolOfFot, compose, hComAndFotProtocolBudget]
  exact (isBounded_hybridWrap (comAndHybrid_isBounded cap κ C)).comp
    (isBounded_routeCorrupt C (hCom2ProtocolOfFot_isBounded (extCap cap) κ C))

private theorem hComSim0_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComSim0 cap κ C).IsBounded (hComSimBudget κ) := by
  simpa [hComSimBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] using hComSim0_polyBounded cap κ C

private theorem stringOTSim_isBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTSim len κ C).IsBounded stringOTSimBudget := by
  simpa [stringOTSimBudget] using stringOTSim_polyBounded len κ C

private theorem comAndSim_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndSim cap κ C).IsBounded (comAndSimBudget κ) := by
  simpa [comAndSimBudget, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using
    comAndSim_polyBounded cap κ C

end ActivationBudgets

/-! ### 2. Corruption-pattern-indexed concrete error formulas -/

section ConcreteErrors

/-- Concrete dummy-adversary error of `hComProtocolOfFotFixedLen sender cap` at corruption set
`C : Finset (Fin 2)`: exact `0` whenever `C ≠ {sender}`, and `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ`
when only the committer `sender` is corrupted (`C = {sender}`). -/
@[expose] noncomputable def hComFixedLenError (sender : Fin 2) (C : Finset (Fin 2)) (κ : ℕ) :
    ℝ≥0 :=
  if C = {sender} then ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ else 0

private noncomputable def stringOTError (C : Finset (Fin 2)) (κ : ℕ) : ℝ≥0 :=
  if C = {1} then (2 : ℝ≥0)⁻¹ ^ (κ + 1) else 0

/-- Concrete dummy-adversary error of `hComProtocolOfFot sender cap` at corruption set `C`,
security parameter `κ`, and environment query bound `qZ`: exact `0` on `∅` and `Finset.univ`,
`((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` on `{sender}`, and
`((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ (κ + 1)` on `{1 - sender}`. -/
@[expose] noncomputable def hComFotError (sender : Fin 2) (C : Finset (Fin 2)) (κ qZ : ℕ) : ℝ≥0 :=
  if C = {sender} then ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ
  else if C = {1 - sender} then
    ((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)
  else 0

/-- Concrete dummy-adversary error of `hCom2ProtocolOfFotFixedLen cap` at corruption set `C`:
exact `0` on `∅` and `Finset.univ`, and a single `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` term on `{0}`
or `{1}` (since `C` cannot equal both `{0}` and `{1}`). -/
@[expose] noncomputable def hCom2FixedLenError (C : Finset (Fin 2)) (κ : ℕ) : ℝ≥0 :=
  if C = {0} ∨ C = {1} then ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ else 0

/-- Single-session `Fin 2` environment call bound inside `hCom2ProtocolOfFot cap` when composing
two `hComProtocolOfFot` sessions inside `hCom2Hybrid`. -/
@[expose] def hCom2HopQueryBound (cap : ℕ → ℕ) (κ qZ : ℕ) : ℕ :=
  ucSessionHopBound 2 qZ 1 (hComFotProtocolBudget cap κ) 0 (hComFotDummySimBudget κ)

/-- Concrete dummy-adversary error of `hCom2ProtocolOfFot cap` at corruption set `C`: exact `0` on
`∅` and `Finset.univ`, and on `{0}` or `{1}` the single-direction `fHCom` error plus one
`stringOT` privacy-amplification error at absorbed query count `hCom2HopQueryBound cap κ qZ`. -/
@[expose] noncomputable def hCom2FotError (cap : ℕ → ℕ) (C : Finset (Fin 2)) (κ qZ : ℕ) : ℝ≥0 :=
  if C = {0} ∨ C = {1} then
    ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
      ((ucAbsorbBound (hCom2HopQueryBound cap κ qZ) (8 * κ + 1) + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)
  else 0

/-- Concrete `fHCom2`-hybrid error of `comAndProtocol cap` (`(cap κ : ℝ≥0) * 2⁻¹ ^ κ`). -/
@[expose] noncomputable def hComAndError (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ

/-- Concrete dummy-adversary error of `hComAndProtocolOfFot cap` at corruption set `C`:
`hComAndError cap κ` plus `hCom2FotError (extCap cap) C κ (ucAbsorbBound qZ (3 * κ + 4))` (so on
`∅` and `Finset.univ`, only `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` remains). -/
@[expose] noncomputable def hComAndFotError (cap : ℕ → ℕ) (C : Finset (Fin 2)) (κ qZ : ℕ) :
    ℝ≥0 :=
  hComAndError cap κ + hCom2FotError (extCap cap) C κ (ucAbsorbBound qZ (3 * κ + 4))

private theorem fin2_not_corruptCommitter_iff {sender : Fin 2} {C : Finset (Fin 2)} :
    (sender ∉ C ∨ (1 - sender) ∈ C) ↔ C ≠ {sender} := by
  constructor
  · rintro (h | h) rfl
    · exact h (Finset.mem_singleton_self _)
    · fin_cases sender <;> simp at h
  · intro hne
    by_contra hcon
    push Not at hcon
    apply hne
    ext x
    fin_cases sender <;> fin_cases x <;> simp_all

private theorem mem_pairCorrupt_swap {C : Finset (Fin 2)} :
    ((0 : Fin 2) ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C ↔ (1 : Fin 2) ∈ C) ∧
      ((1 : Fin 2) ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C ↔ (0 : Fin 2) ∈ C) := by
  simp only [pairCorrupt, Finset.mem_filter, Finset.mem_univ, true_and, pairEmb_zero,
    pairEmb_one, and_self]

private theorem fin2_pairCorrupt_swap_singleton {s : Fin 2} {C : Finset (Fin 2)} :
    pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C = {s} ↔ C = {1 - s} := by
  obtain ⟨h0, h1⟩ := mem_pairCorrupt_swap (C := C)
  constructor <;> intro h <;> ext x <;> fin_cases s <;> fin_cases x <;>
    have := Finset.ext_iff.mp h <;> simp_all

private theorem hComFixedLenError_swap {C : Finset (Fin 2)} (κ : ℕ) :
    hComFixedLenError 0 (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) κ =
      hComFixedLenError 1 C κ := by
  simp only [hComFixedLenError, fin2_pairCorrupt_swap_singleton, Fin.reduceSub]

private theorem hComFotError_swap {C : Finset (Fin 2)} (κ qZ : ℕ) :
    hComFotError 0 (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) κ qZ =
      hComFotError 1 C κ qZ := by
  simp only [hComFotError, Fin.reduceSub, fin2_pairCorrupt_swap_singleton]

private theorem hComFixedLenError_sum_eq (C : Finset (Fin 2)) (κ : ℕ) :
    (∑ s : Fin 2, hComFixedLenError s C κ) = hCom2FixedLenError C κ := by
  rw [Fin.sum_univ_two]
  unfold hComFixedLenError hCom2FixedLenError
  by_cases h0 : C = {0}
  · subst h0
    simp
  · by_cases h1 : C = {1}
    · subst h1
      simp
    · simp [h0, h1]

private theorem hComFotError_sum_eq (C : Finset (Fin 2)) (κ qZ : ℕ) :
    (∑ s : Fin 2, hComFotError s C κ qZ) =
      if C = {0} ∨ C = {1} then
        ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
          ((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)
      else 0 := by
  rw [Fin.sum_univ_two]
  unfold hComFotError
  by_cases h0 : C = {0}
  · subst h0
    simp
  · by_cases h1 : C = {1}
    · subst h1
      simp [add_comm]
    · simp [h0, h1]

end ConcreteErrors

/-! ### 3. Concrete UC emulation theorems across `fHCom`, `fHCom2`, and `fHComAnd` -/

section ConcreteSecurityTheorems

private theorem stringOT_dummy_advantage_le (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (stringOTProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2 _ _) (stringOTSim len) C Z κ z ≤ stringOTError C κ := by
  unfold stringOTError
  by_cases hC : C = {1}
  · simp only [hC, ↓reduceIte]
    exact advantage_stringOT_dummy_le len {1} Z κ z
  · have hnot : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C :=
      Or.symm ((fin2_not_corruptCommitter_iff (sender := (1 : Fin 2)) (C := C)).mpr hC)
    simp only [hC, ↓reduceIte]
    unfold advantage
    rw [eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hnot Z κ z, Game.advantage_self]

private theorem hCom0_dummy_advantage_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComProtocol0 cap) (fHCom 0 cap).toProtocol
      (dummyAdversary 2 _ _) (hComSim0 cap) C Z κ z ≤ hComFixedLenError 0 C κ := by
  unfold hComFixedLenError
  by_cases hC : C = {0}
  · simp only [hC, ↓reduceIte]
    exact advantage_hCom0_dummy_le cap {0} Z κ z
  · have hnot : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C := by
      simpa using (fin2_not_corruptCommitter_iff (sender := (0 : Fin 2)) (C := C)).mpr hC
    simp only [hC, ↓reduceIte]
    unfold advantage
    rw [eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap hnot Z κ z, Game.advantage_self]

/-- Concrete dummy-adversary simulator for `hComProtocolOfFotFixedLen sender cap` of per-activation
call budget `4 * κ + 3`, achieving pointwise error `hComFixedLenError sender C κ`. -/
theorem hComProtocolOfFotFixedLen_dummy_exists (sender : Fin 2) (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hComSimBudget κ)) ∧
      ∀ C Z κ z, advantage (hComProtocolOfFotFixedLen sender cap) (fHCom sender cap).toProtocol
        (dummyAdversary 2 _ _) S_D C Z κ z ≤ hComFixedLenError sender C κ := by
  fin_cases sender
  · exact ⟨hComSim0 cap, hComSim0_isBounded cap,
      fun C Z κ z => hCom0_dummy_advantage_le cap C Z κ z⟩
  · have hswap :=
      exists_embedPair_dummy_of_pointwise_unbounded (1 : Fin 2) (0 : Fin 2) (by decide)
        (hComSim0 cap) (hComSim0_isBounded cap)
        (ν := fun C₂ κ => hComFixedLenError 0 C₂ κ)
        fun C₂ Z₂ κ z => hCom0_dummy_advantage_le cap C₂ Z₂ κ z
    obtain ⟨S_out, hS_out, hadv⟩ := hswap
    refine ⟨S_out, hS_out, fun C Z κ z => ?_⟩
    change advantage ((hComProtocol0 cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
        (fHCom 1 cap).toProtocol (dummyAdversary 2 _ _) S_out C Z κ z ≤ hComFixedLenError 1 C κ
    rw [← fHCom_embedPair_swap cap, IdealFunctionality.toProtocol_embedPair]
    exact (hadv C Z κ z).trans_eq (hComFixedLenError_swap κ)

/-- Concrete `ConcreteEmulates` theorem for `hComProtocolOfFotFixedLen sender cap` at corruption
pattern `C`, for any `cap : ℕ → ℕ` and adversary bound `qA`. -/
theorem hComProtocolOfFotFixedLen_concreteEmulates (sender : Fin 2) (cap qA : ℕ → ℕ)
    {Q R : Type} (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R C qA)
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R C
        (fun κ => ucCompSimBound (hComSimBudget κ) (qA κ)))
      (hComProtocolOfFotFixedLen sender cap) (fHCom sender cap).toProtocol
      (fun _ qZ => qZ) (fun κ _ => hComFixedLenError sender C κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := hComProtocolOfFotFixedLen_dummy_exists sender cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hComProtocolOfFotFixedLen sender cap)
    (φ := (fHCom sender cap).toProtocol) (Q := Q) (R := R)
    (ε := fun κ _ => hComFixedLenError sender C κ) C hSD fun κ _ Z z _ => hadv C Z κ z

/-- Concrete dummy-adversary simulator for `hComProtocolOfFot sender cap` (composing
`hComHybrid0` with `stringOTProtocol (hComOTLen cap)`): call budget `hComFotDummySimBudget κ`
(`72 * κ + 71`) and corruption-pattern error `hComFotError sender C κ qZ`. -/
theorem hComProtocolOfFot_dummy_exists (sender : Fin 2) (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hComFotDummySimBudget κ)) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (hComProtocolOfFot sender cap) (fHCom sender cap).toProtocol
          (dummyAdversary 2 _ _) S_D C Z κ z ≤ hComFotError sender C κ qZ := by
  let S_ot := stringOTSim (hComOTLen cap)
  let S_dyn : Adversary 2 _ _ _ _ :=
    dynHybridSim (SID := ℕ) (In := HComInput) (Out := HComOutput)
      (NetQ := HCom.HComNetQ) (NetR := HCom.HComNetR) S_ot
  have hS_dyn : ∀ κ C, (S_dyn κ C).IsBounded (2 * stringOTSimBudget + 1) := fun κ C => by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_ofNat] using dynHybridSim_polyBounded (SID := ℕ)
      (fun κ' C' => by simpa [Polynomial.eval_C] using stringOTSim_isBounded _ κ' C' :
        S_ot.PolyBounded (Polynomial.C stringOTSimBudget)) κ C
  have hdyn_adv : ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
        (hComProtocol0 cap) (dummyAdversary 2 _ _) S_dyn C Z κ z ≤
        ((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * stringOTError C κ := by
    intro C Z qZ κ z hZ
    refine (advantage_composeDyn_le_sum (hComHybrid0 cap)
      (stringOTProtocol (hComOTLen cap)) (fotFixedLen (hComOTLen cap)).toProtocol S_ot
      C Z κ z (isQueryBounded_absorbDynHybrid_concrete C (hComHybrid0_isBounded cap κ C) hZ)).trans
      ?_
    refine (Finset.sum_le_sum fun j _ =>
      stringOT_dummy_advantage_le (hComOTLen cap) C _ κ z).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  let S₀ := compSim (hComSim0 cap) S_dyn
  have hS₀ : ∀ κ C, (S₀ κ C).IsBounded (hComFotDummySimBudget κ) := fun κ C =>
    (hS_dyn κ C).comp (hComSim0_isBounded cap κ C)
  have hadv₀ : ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
        (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₀ C Z κ z ≤
        hComFotError 0 C κ qZ := by
    intro C Z qZ κ z hZ
    refine (Game.advantage_triangle _
      (exec (hComProtocol0 cap) S_dyn C Z κ z).eval _).trans ?_
    have h2 : advantage (hComProtocol0 cap) (fHCom 0 cap).toProtocol
        S_dyn (compSim (hComSim0 cap) S_dyn) C Z κ z ≤ hComFixedLenError 0 C κ := by
      rw [advantage_compSim]
      exact hCom0_dummy_advantage_le cap C _ κ z
    refine (add_le_add (hdyn_adv C Z qZ κ z hZ) h2).trans_eq ?_
    unfold hComFotError hComFixedLenError stringOTError
    by_cases h0 : C = {0}
    · subst h0; simp
    · by_cases h1c : C = {1}
      · subst h1c; simp
      · simp [h0, h1c]
  fin_cases sender
  · exact ⟨S₀, hS₀, hadv₀⟩
  · obtain ⟨S₁, hS₁, hadv₁⟩ :=
      exists_embedPair_dummy_of_pointwise (1 : Fin 2) (0 : Fin 2) (by decide)
        (π := composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
        (φ := (fHCom 0 cap).toProtocol)
        S₀ hS₀ (ν := fun C₂ κ qZ => hComFotError 0 C₂ κ qZ)
        fun C₂ Z₂ qZ hZ₂ κ z => hadv₀ C₂ Z₂ qZ κ z (hZ₂ κ z)
    refine ⟨S₁, hS₁, fun C Z qZ κ z hZ => ?_⟩
    change advantage
        ((composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap))).embedPair
          (1 : Fin 2) (0 : Fin 2) (by decide))
        (fHCom 1 cap).toProtocol (dummyAdversary 2 _ _) S₁ C Z κ z ≤ hComFotError 1 C κ qZ
    rw [← fHCom_embedPair_swap cap, IdealFunctionality.toProtocol_embedPair]
    exact (hadv₁ C Z qZ κ z hZ).trans_eq (hComFotError_swap κ qZ)

/-- Network query interface of `hComProtocolOfFot sender cap`. -/
abbrev HComFotNetQ : Type :=
  DynNetQ ℕ HCom.HComNetQ
    (RoutedNetQ 2 (OTInput (List Bool))
      (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))

/-- Network reply interface of `hComProtocolOfFot sender cap`. -/
abbrev HComFotNetR : Type :=
  HCom.HComNetR ⊕ RoutedNetR (OTOutput (List Bool))
    (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

/-- Network query interface of `hCom2ProtocolOfFot cap`. -/
abbrev HCom2FotNetQ : Type :=
  MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComFotNetQ)

/-- Network reply interface of `hCom2ProtocolOfFot cap`. -/
abbrev HCom2FotNetR : Type :=
  Empty ⊕ RoutedNetR HComOutput HComFotNetR

/-- Network query interface of `hComAndProtocolOfFot cap`. -/
abbrev HComAndFotNetQ : Type :=
  ComAndNetQ ⊕ RoutedNetQ 2 HComInput HCom2FotNetQ

/-- Network reply interface of `hComAndProtocolOfFot cap`. -/
abbrev HComAndFotNetR : Type :=
  ComAndNetR ⊕ RoutedNetR HComOutput HCom2FotNetR

/-- Concrete `ConcreteEmulates` theorem for `hComProtocolOfFot sender cap` at corruption pattern
`C`, for any `cap : ℕ → ℕ` and adversary bound `qA`. -/
theorem hComProtocolOfFot_concreteEmulates (sender : Fin 2) (cap qA : ℕ → ℕ)
    {Q R : Type} (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HComFotNetQ HComFotNetR Q R C qA)
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R C
        (fun κ => ucCompSimBound (hComFotDummySimBudget κ) (qA κ)))
      (hComProtocolOfFot sender cap) (fHCom sender cap).toProtocol
      (fun _ qZ => qZ) (fun κ qZ => hComFotError sender C κ (ucAbsorbBound qZ (qA κ))) := by
  obtain ⟨S_D, hSD, hadv⟩ := hComProtocolOfFot_dummy_exists sender cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hComProtocolOfFot sender cap)
    (φ := (fHCom sender cap).toProtocol) (Q := Q) (R := R)
    (ε := fun κ qZ => hComFotError sender C κ qZ) C hSD fun κ qZ Z z hZ => hadv C Z qZ κ z hZ

private theorem hCom2Sim_multi_isBounded {NQ₁ NR₁ : Type}
    (S : (s : Fin 2) → Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput)))
    {qD : ℕ → ℕ} (hS : ∀ s κ C, (S s κ C).IsBounded (qD κ))
    (κ : ℕ) (C : Finset (Fin 2)) :
    ((multiHybridSim (In := HComInput) (Out := HComOutput) (NetQ := Empty)
      (NetR := Empty) S) κ C).IsBounded (ucMultiSimBound 2 (qD κ)) := by
  simpa only [ucMultiSimBound] using
    pkgMultiHybridSim_isBounded_at (In := HComInput) (Out := HComOutput) (NetQ := Empty)
      (NetR := Empty) (multiReplyPkg 2 HComOutput NR₁)
      (multiReplyPkg 2 HComOutput (Option HComOutput)) (fun j => hS j κ C)

private theorem composeFamily_hCom2_dummy_of_bound {NQ₁ NR₁ : Type}
    {π : Fin 2 → Protocol 2 HComInput HComOutput NQ₁ NR₁}
    {S : (s : Fin 2) → Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput))}
    {cap qπ qD : ℕ → ℕ} {ε : Fin 2 → Finset (Fin 2) → ℕ → ℕ → ℝ≥0}
    (hπ : ∀ s κ C, (π s κ C).IsBounded (qπ κ))
    (hS : ∀ s κ C, (S s κ C).IsBounded (qD κ))
    (hadv : ∀ s C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (π s) (fHCom s cap).toProtocol (dummyAdversary 2 _ _) (S s) C Z κ z ≤
        ε s C κ qZ) :
    ∃ S_out, (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound 1 (ucMultiSimBound 2 (qD κ)))) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (composeFamily hCom2Hybrid π) (fHCom2 cap).toProtocol
          (dummyAdversary 2 _ _) S_out C Z κ z ≤
          ∑ s : Fin 2, ε s C κ (ucSessionHopBound 2 qZ 1 (qπ κ) 0 (qD κ)) := by
  obtain ⟨S₂, hS₂, hadv₂⟩ := exists_dummy_hCom2_of_fHCom cap
  let S_fam := multiHybridSim (In := HComInput) (Out := HComOutput) (NetQ := Empty)
    (NetR := Empty) S
  let S_out := compSim S₂ S_fam
  refine ⟨S_out, fun κ C => (hCom2Sim_multi_isBounded S hS κ C).comp (hS₂ κ C),
    fun C Z qZ κ z hZ => ?_⟩
  refine (Game.advantage_triangle _
    (exec (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      S_fam C Z κ z).eval _).trans ?_
  have h1 : advantage (composeFamily hCom2Hybrid π)
      (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (dummyAdversary 2 _ _) S_fam C Z κ z ≤
      ∑ s : Fin 2, ε s C κ (ucSessionHopBound 2 qZ 1 (qπ κ) 0 (qD κ)) := by
    refine advantage_pkgComposeHetFamily_le_sum_of_bound (multiReplyPkg 2 HComOutput NR₁)
      (multiReplyPkg 2 HComOutput (Option HComOutput)) C
      (by simpa [Polynomial.eval_one] using hCom2Hybrid_polyBounded κ C)
      (fun s => hπ s κ C) (fun s => by simpa using fHCom_polyBounded s cap κ C)
      (fun s => hS s κ C) hZ fun s Z' hb => ?_
    exact hadv s C Z' (ucSessionHopBound 2 qZ 1 (qπ κ) 0 (qD κ)) κ z (by
      simpa only [ucSessionHopBound, ucSessionUnitBound, ucAbsorbBound] using hb)
  have h2 : advantage (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (fHCom2 cap).toProtocol S_fam S_out C Z κ z = 0 := by
    rw [advantage_compSim]
    exact hadv₂ C _ κ z
  exact (add_le_add h1 (le_of_eq h2)).trans_eq (add_zero _)

/-- Concrete dummy-adversary simulator for `hCom2ProtocolOfFotFixedLen cap` of call budget
`16 * κ + 15` (`hCom2FotFixedLenDummySimBudget κ`), achieving exact `0` error on `∅` and
`Finset.univ`, and `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` on `{0}` and `{1}`, against any
environment `Z` without query bounds. -/
theorem hCom2ProtocolOfFotFixedLen_dummy_exists (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hCom2FotFixedLenDummySimBudget κ)) ∧
      ∀ C Z κ z, advantage (hCom2ProtocolOfFotFixedLen cap) (fHCom2 cap).toProtocol
        (dummyAdversary 2 _ _) S_D C Z κ z ≤ hCom2FixedLenError C κ := by
  classical
  have h0 := hComProtocolOfFotFixedLen_dummy_exists 0 cap
  have h1 := hComProtocolOfFotFixedLen_dummy_exists 1 cap
  let S : (s : Fin 2) → _
    | 0 => h0.choose
    | 1 => h1.choose
  have hS : ∀ s κ C, (S s κ C).IsBounded (hComSimBudget κ) := fun s κ C => by
    fin_cases s
    · exact h0.choose_spec.1 κ C
    · exact h1.choose_spec.1 κ C
  let S_fam := multiHybridSim (In := HComInput) (Out := HComOutput) (NetQ := Empty)
    (NetR := Empty) S
  obtain ⟨S₂, hS₂, hadv₂⟩ := exists_dummy_hCom2_of_fHCom cap
  let S_out := compSim S₂ S_fam
  refine ⟨S_out, fun κ C => (hCom2Sim_multi_isBounded S hS κ C).comp (hS₂ κ C),
    fun C Z κ z => ?_⟩
  refine (Game.advantage_triangle _
    (exec (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      S_fam C Z κ z).eval _).trans ?_
  have h1_adv : advantage (hCom2ProtocolOfFotFixedLen cap)
      (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (dummyAdversary 2 _ _) S_fam C Z κ z ≤ ∑ s : Fin 2, hComFixedLenError s C κ := by
    rw [advantage, exec_composeFamily_dummy, eval_exec_composeFamily_multiHybridSim]
    refine (SSP.advantage_parFinDep_le_sum
      (fun j => corruptRouter C (hComProtocolOfFotFixedLen j cap κ C))
      (fun j => execMachine (fHCom j cap).toProtocol (S j) κ C)
      (absorbMultiHybrid C hCom2Hybrid Z κ z)).trans (Finset.sum_le_sum fun j _ => ?_)
    have hEq : SSP.advantage (SSP.hybridDistinguisherDep
          (fun j => corruptRouter C (hComProtocolOfFotFixedLen j cap κ C))
          (fun j => execMachine (fHCom j cap).toProtocol (S j) κ C)
          (absorbMultiHybrid C hCom2Hybrid Z κ z) j)
        (corruptRouter C (hComProtocolOfFotFixedLen j cap κ C))
        (execMachine (fHCom j cap).toProtocol (S j) κ C) =
        advantage (hComProtocolOfFotFixedLen j cap) (fHCom j cap).toProtocol
          (dummyAdversary 2 _ _) (S j) C (fun _ _ => SSP.hybridDistinguisherDep
            (fun j => corruptRouter C (hComProtocolOfFotFixedLen j cap κ C))
            (fun j => execMachine (fHCom j cap).toProtocol (S j) κ C)
            (absorbMultiHybrid C hCom2Hybrid Z κ z) j) κ z := by
      simp only [advantage, SSP.advantage, exec, execMachine, dummyAdversary,
        Machine.liftRight_id, Machine.run_comp, Machine.link_id]
    rw [hEq]
    fin_cases j
    · exact h0.choose_spec.2 C _ κ z
    · exact h1.choose_spec.2 C _ κ z
  have h2_adv : advantage (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (fHCom2 cap).toProtocol S_fam S_out C Z κ z = 0 := by
    rw [advantage_compSim]
    exact hadv₂ C _ κ z
  exact (add_le_add h1_adv (le_of_eq h2_adv)).trans_eq
    ((add_zero _).trans (hComFixedLenError_sum_eq C κ))

/-- Concrete dummy-adversary simulator for `hCom2ProtocolOfFot cap` of call budget `288 * κ + 287`
(`hCom2FotDummySimBudget κ`), achieving exact `0` error on `∅` and `Finset.univ`, and
`hCom2FotError cap C κ qZ` on `{0}` and `{1}`. -/
theorem hCom2ProtocolOfFot_dummy_exists (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hCom2FotDummySimBudget κ)) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (hCom2ProtocolOfFot cap) (fHCom2 cap).toProtocol
          (dummyAdversary 2 _ _) S_D C Z κ z ≤ hCom2FotError cap C κ qZ := by
  classical
  have h0 := hComProtocolOfFot_dummy_exists 0 cap
  have h1 := hComProtocolOfFot_dummy_exists 1 cap
  let S : (s : Fin 2) → Adversary 2 _ _ _ _
    | 0 => h0.choose
    | 1 => h1.choose
  have hS : ∀ s κ C, (S s κ C).IsBounded (hComFotDummySimBudget κ) := fun s κ C => by
    fin_cases s
    · exact h0.choose_spec.1 κ C
    · exact h1.choose_spec.1 κ C
  have hadv : ∀ s C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (hComProtocolOfFot s cap) (fHCom s cap).toProtocol
        (dummyAdversary 2 _ _) (S s) C Z κ z ≤ hComFotError s C κ qZ := fun s C Z qZ κ z hZ => by
    fin_cases s
    · exact h0.choose_spec.2 C Z qZ κ z hZ
    · exact h1.choose_spec.2 C Z qZ κ z hZ
  obtain ⟨S_out, hS_out, hbound⟩ := composeFamily_hCom2_dummy_of_bound (cap := cap)
    (fun s κ C => hComProtocolOfFot_isBounded s cap κ C) hS hadv
  refine ⟨S_out, hS_out, fun C Z qZ κ z hZ => ?_⟩
  exact (hbound C Z qZ κ z hZ).trans_eq (by
    simpa [hCom2HopQueryBound, hCom2FotError] using
      hComFotError_sum_eq C κ (hCom2HopQueryBound cap κ qZ))

/-- Concrete `ConcreteEmulates` theorem for `hCom2ProtocolOfFot cap` at corruption pattern `C`,
for any `cap : ℕ → ℕ` and adversary bound `qA`. -/
theorem hCom2ProtocolOfFot_concreteEmulates (cap qA : ℕ → ℕ) {Q R : Type}
    (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HCom2FotNetQ HCom2FotNetR Q R C qA)
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R C
        (fun κ => ucCompSimBound (hCom2FotDummySimBudget κ) (qA κ)))
      (hCom2ProtocolOfFot cap) (fHCom2 cap).toProtocol
      (fun _ qZ => qZ) (fun κ qZ => hCom2FotError cap C κ (ucAbsorbBound qZ (qA κ))) := by
  obtain ⟨S_D, hSD, hadv⟩ := hCom2ProtocolOfFot_dummy_exists cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hCom2ProtocolOfFot cap)
    (φ := (fHCom2 cap).toProtocol) (Q := Q) (R := R)
    (ε := fun κ qZ => hCom2FotError cap C κ qZ) C hSD fun κ qZ Z z hZ => hadv C Z qZ κ z hZ

/-- Concrete `Game.IndistinguishableWithin` bound for `comAndProtocol cap` against
`(fHComAnd cap).toProtocol` with simulator `comAndSim cap` (call budget `κ + 2`) and error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. -/
theorem comAndProtocol_dummy_indistinguishableWithin (cap : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (comAndProtocol cap))
      (ucGame (fHComAnd cap).toProtocol (comAndSim cap))
      ucWithinCalls
      (fun κ _ => hComAndError cap κ) := fun κ _ test _ =>
  advantage_comAnd_le cap test.corrupted test.env κ test.aux

/-- Concrete UC emulation of `fHComAnd cap` by `comAndProtocol cap` against any `qA`-bounded
adversary, with simulator budget `ucCompSimBound (κ + 2) (qA κ)` and error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. -/
theorem comAndProtocol_concreteEmulates (cap qA : ℕ → ℕ) {Q R : Type} :
    Computational.ConcreteEmulates
      (ucCallProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R qA)
      (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R
        (fun κ => ucCompSimBound (comAndSimBudget κ) (qA κ)))
      (comAndProtocol cap) (fHComAnd cap).toProtocol
      (fun _ qZ => qZ) (fun κ _ => hComAndError cap κ) :=
  concreteEmulates_of_dummy_indistinguishableWithin (comAndSim_isBounded cap)
    (comAndProtocol_dummy_indistinguishableWithin cap)

private theorem compose_comAnd_dummy_of_bound {NQ₁ NR₁ : Type}
    {cap : ℕ → ℕ} {σ : Protocol 2 HComInput HComOutput NQ₁ NR₁}
    (S₂ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput HCom2Backdoor) (RoutedNetR HComOutput (Option HComOutput)))
    {qD : ℕ → ℕ} {ε : Finset (Fin 2) → ℕ → ℕ → ℝ≥0}
    (hS₂ : ∀ κ C, (S₂ κ C).IsBounded (qD κ))
    (hadv₂ : ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage σ (fHCom2 (extCap cap)).toProtocol (dummyAdversary 2 _ _) S₂ C Z κ z ≤ ε C κ qZ) :
    ∃ S_out, (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (comAndSimBudget κ) (qD κ + 1))) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (compose (comAndHybrid cap) σ) (fHComAnd cap).toProtocol
          (dummyAdversary 2 _ _) S_out C Z κ z ≤
          hComAndError cap κ + ε C κ (ucAbsorbBound qZ (3 * κ + 4)) := by
  let S_hyb : Adversary 2 _ _ _ _ :=
    hybridSim (In := HComAndInput) (Out := HComAndOutput) (NetQ := ComAndNetQ)
      (NetR := ComAndNetR) S₂
  have hS_hyb : ∀ κ C, (S_hyb κ C).IsBounded (qD κ + 1) := fun κ C =>
    hybridSim_isBounded_at (hS₂ κ C)
  let S_out := compSim (comAndSim cap) S_hyb
  refine ⟨S_out, fun κ C => (hS_hyb κ C).comp (comAndSim_isBounded cap κ C),
    fun C Z qZ κ z hZ => ?_⟩
  refine (Game.advantage_triangle _
    (exec (comAndProtocol cap) S_hyb C Z κ z).eval _).trans ?_
  have hZ_abs : OracleComp.IsQueryBounded (absorbHybrid C (comAndHybrid cap) Z κ z)
      (ucAbsorbBound qZ (3 * κ + 4)) :=
    Machine.isQueryBounded_link
      (isBounded_routeCorrupt C (isBounded_hybridWrap (comAndHybrid_isBounded cap κ C))) hZ
  have h1 : advantage (compose (comAndHybrid cap) σ) (comAndProtocol cap)
      (dummyAdversary 2 _ _) S_hyb C Z κ z ≤ ε C κ (ucAbsorbBound qZ (3 * κ + 4)) := by
    rw [comAndProtocol, advantage_compose]
    exact hadv₂ C (absorbHybrid C (comAndHybrid cap) Z) (ucAbsorbBound qZ (3 * κ + 4)) κ z hZ_abs
  have h2 : advantage (comAndProtocol cap) (fHComAnd cap).toProtocol
      S_hyb S_out C Z κ z ≤ hComAndError cap κ := by
    rw [advantage_compSim]
    exact advantage_comAnd_le cap C _ κ z
  refine (add_le_add h1 h2).trans_eq (add_comm _ _)

/-- Concrete end-to-end dummy-adversary simulator for `hComAndProtocolOfFot cap` (realizing
`fHComAnd cap` from bidirectional bit OT `fot Bool`) of per-activation call budget
`hComAndFotDummySimBudget κ` and corruption-pattern error `hComAndFotError cap C κ qZ`, valid
for any `cap : ℕ → ℕ`. -/
theorem hComAndProtocolOfFot_dummy_exists (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hComAndFotDummySimBudget κ)) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (hComAndProtocolOfFot cap) (fHComAnd cap).toProtocol
          (dummyAdversary 2 _ _) S_D C Z κ z ≤ hComAndFotError cap C κ qZ := by
  obtain ⟨S₂, hS₂, hadv₂⟩ := hCom2ProtocolOfFot_dummy_exists (extCap cap)
  exact compose_comAnd_dummy_of_bound (cap := cap) (σ := hCom2ProtocolOfFot (extCap cap))
    S₂ hS₂ hadv₂

/-- Concrete end-to-end `ConcreteEmulates` theorem for `hComAndProtocolOfFot cap` against
`(fHComAnd cap).toProtocol` at corruption pattern `C`, for any `cap : ℕ → ℕ` and adversary bound
`qA`. -/
theorem hComAndProtocolOfFot_concreteEmulates (cap qA : ℕ → ℕ) {Q R : Type}
    (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComAndInput HComAndOutput HComAndFotNetQ HComAndFotNetR
        Q R C qA)
      (ucFixedCorruptCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor
        (Option HComAndOutput) Q R C
        (fun κ => ucCompSimBound (hComAndFotDummySimBudget κ) (qA κ)))
      (hComAndProtocolOfFot cap) (fHComAnd cap).toProtocol
      (fun _ qZ => qZ) (fun κ qZ => hComAndFotError cap C κ (ucAbsorbBound qZ (qA κ))) := by
  obtain ⟨S_D, hSD, hadv⟩ := hComAndProtocolOfFot_dummy_exists cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hComAndProtocolOfFot cap)
    (φ := (fHComAnd cap).toProtocol) (Q := Q) (R := R)
    (ε := fun κ qZ => hComAndFotError cap C κ qZ) C hSD fun κ qZ Z z hZ => hadv C Z qZ κ z hZ

end ConcreteSecurityTheorems

/-! ### 4. Non-vacuity and soundness sharpness witnesses -/

section NonVacuityAndSharpness

private theorem isQueryBounded_probQuery_bind {ι : Type} {spec : OracleSpec ι} {β : Type}
    {q : ι} {k : spec q → ProbOracleComp spec β} {n : ℕ}
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) n) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (n + 1) :=
  ((OracleComp.IsCostBounded.query (Sum.inr q)).bind (m := n) hk).mono (by omega)

private theorem hCom0DeliverSubLoop_isQueryBounded :
    ∀ k, OracleComp.IsQueryBounded (hCom0DeliverSubLoop k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 =>
    ((hCom0DeliverSubLoop_isQueryBounded k).bind (m := 1) fun _ =>
      isQueryBounded_probQuery_bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem hCom0HonestEnv_isQueryBounded (id₀ id₁ : ℕ) (b₀ b₁ : Bool) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (hCom0HonestEnv id₀ id₁ b₀ b₁ κ z) (4 * κ + 17) := by
  dsimp only [hCom0HonestEnv, queryParty, queryAdv]
  refine (isQueryBounded_probQuery_bind fun _ =>
    isQueryBounded_probQuery_bind fun _ =>
      isQueryBounded_probQuery_bind fun _ =>
        isQueryBounded_probQuery_bind fun _ =>
          ((hCom0DeliverSubLoop_isQueryBounded (4 * κ)).bind (m := 13) fun _ => ?_).mono
            le_rfl).mono (by omega)
  iterate 13 refine isQueryBounded_probQuery_bind fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

-- Non-vacuity check (`κ = 80`, `qA = 4`, `qZ = 340`): at `cap κ = κ + 4`, `hCom0HonestEnv`
-- lies within `ucWithinCalls 80 340`, outputs `PMF.pure true` against `hComProtocol0 cap`, and
-- satisfies `hComFixedLenError 0 {0} 80 < 1` and `hComAndFotError cap {0} 80 _ < 1`.
private example :
    let cap : ℕ → ℕ := fun κ => κ + 4
    ucWithinCalls 80 340 ⟨∅, hCom0HonestEnv 0 1 true false, []⟩ ∧
      (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) ∅
        (hCom0HonestEnv 0 1 true false) 80 []).eval = PMF.pure true ∧
      hComFixedLenError 0 {0} 80 < 1 ∧
      hComAndFotError cap {0} 80 (ucAbsorbBound 340 4) < 1 := by
  dsimp only
  refine ⟨(hCom0HonestEnv_isQueryBounded 0 1 true false 80 []).mono (by omega),
    eval_exec_hCom0HonestEnv (fun κ => κ + 4) true false 80 []
      (by omega) (by omega) (by omega), ?_, ?_⟩
  · simp [hComFixedLenError]
    norm_num
  · have hnum : ucAbsorbBound
        (hCom2HopQueryBound (extCap fun κ => κ + 4) 80
          (ucAbsorbBound (ucAbsorbBound 340 4) (3 * 80 + 4))) (8 * 80 + 1) + 1 ≤
        2 ^ 70 := by
      simp only [hCom2HopQueryBound, extCap, ucSessionHopBound, ucSessionUnitBound,
        ucAbsorbBound, hComFotProtocolBudget, hComFotDummySimBudget, hComSimBudget,
        stringOTSimBudget, ucCompSimBound]
      norm_num
    have hle : hComAndFotError (fun κ => κ + 4) {0} 80 (ucAbsorbBound 340 4) ≤
        ((84 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 80 +
          (((81 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 80 + ((2 ^ 70 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 81) := by
      unfold hComAndFotError hComAndError hCom2FotError
      rw [ite_eq_left_iff.mpr fun h => (h (Or.inl rfl)).elim]
      refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      exact_mod_cast hnum
    refine lt_of_le_of_lt hle ?_
    norm_num

private def cheatF2Steps : List ((Fin 2 × HComInput) ⊕ HCom2Backdoor) :=
  [ .inl (0, .commit 0 true), .inl (0, .commit 1 true), .inl (0, .commit 2 false),
    .inr ⟨0, .deliverCommit 0⟩, .inr ⟨0, .deliverCommit 1⟩, .inr ⟨0, .deliverCommit 2⟩,
    .inl (0, .openLin [0]), .inl (0, .openLin [1]), .inl (0, .openLin [2]),
    .inr ⟨0, .deliverOpen [0]⟩, .inr ⟨0, .deliverOpen [1]⟩, .inr ⟨0, .deliverOpen [2]⟩ ]

private def stepF2 (st : HCom2State) : (Fin 2 × HComInput) ⊕ HCom2Backdoor → HCom2State
  | .inl q => (st.stepInput q.1 q.2).2
  | .inr bq => (st.stepBackdoor bq).2

private def queryAdvSeq : List ComAndFullNetQ →
    ProbOracleComp (execSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)) Unit
  | [] => pure ()
  | q :: qs => queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput) (.inr q) >>=
      fun _ => queryAdvSeq qs

private theorem queryAdvSeq_append (qs₁ qs₂ : List ComAndFullNetQ) :
    queryAdvSeq (qs₁ ++ qs₂) = (queryAdvSeq qs₁ >>= fun _ => queryAdvSeq qs₂) := by
  induction qs₁ with
  | nil => simp [queryAdvSeq]
  | cons q qs₁ ih => simp [queryAdvSeq, bind_assoc, ih]

private theorem queryAdvSeq_isQueryBounded (qs : List ComAndFullNetQ) :
    OracleComp.IsQueryBounded (queryAdvSeq qs) qs.length := by
  induction qs with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons _ _ ih => exact isQueryBounded_probQuery_bind fun _ => ih

private theorem queryAdvSeq_queriesSatisfy (qs : List ComAndFullNetQ) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun q => q.isRight = true))
      (queryAdvSeq qs) := by
  induction qs with
  | nil => exact OracleComp.QueriesSatisfy.pure ()
  | cons _ _ ih => exact OracleComp.QueriesSatisfy.bind (.query rfl) fun _ => ih

private def comAndCheatPrefix :
    ProbOracleComp (execSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)) Unit :=
  queryAdvSeq
    (cheatF2Steps.map Sum.inr ++ [.inl (.sendChallenge 0 0 1 2), .inl (.finishVerify 0 2)])

private def comAndCheatTail :
    ProbOracleComp (execSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)) Bool :=
  do
    let r0 ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryOpen [0])
    let r1 ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryOpen [1])
    let r2 ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryOpen [2])
    let rA ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryAnd 0 1 2)
    return decide
      (r0 = some (.openedLin [0] true) ∧
       r1 = some (.openedLin [1] true) ∧
       r2 = some (.openedLin [2] false) ∧
       rA = some (.andVerified 0 0 1 2))

/-- Explicit 18-call environment separating `comAndProtocol (fun _ => 3)` from
`(fHComAnd (fun _ => 3)).toProtocol` at `κ = 0`, `C = {0}`: corrupt party `0` commits
`(0 ↦ true, 1 ↦ true, 2 ↦ false)`, opens `[0]`, `[1]`, `[2]` on `fHCom2`, completes the
`κ = 0` verification (`sendChallenge 0 0 1 2` and `finishVerify 0 2`), and queries party `1`'s
openings and `.andVerified 0 0 1 2` output. -/
def comAndCheatEnv :
    Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun _ _ => comAndCheatPrefix >>= fun _ => comAndCheatTail

/-- `comAndCheatEnv` makes at most `18` queries per execution. -/
theorem comAndCheatEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (comAndCheatEnv κ z) 18 := by
  refine ((queryAdvSeq_isQueryBounded _).bind (m := 4) fun _ => ?_).mono (by decide)
  dsimp only [comAndCheatTail, queryParty]
  iterate 4 refine isQueryBounded_probQuery_bind fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- Ideal consistency invariant on `HComAndState` for sender `0`: every recorded `opened ids`
has `allCommitted ids` and value `xorBits bits ids`, and every `.pending`/`.verified` AND slot on
bank `0` satisfies `bitsAndHolds bits idA idB idD = true`. -/
private def AndConsistent (s : HComAndState) : Prop :=
  (∀ ids v, (s.hcom.bank 0).opened ids = some v →
    (s.hcom.bank 0).allCommitted ids = true ∧ v = xorBits (s.hcom.bank 0).bits ids) ∧
  (∀ idA idB idD,
    s.andSlots 0 idD = .pending idA idB ∨ s.andSlots 0 idD = .verified idA idB →
    bitsAndHolds (s.hcom.bank 0).bits idA idB idD = true)

private theorem andConsistent_setAnd {s : HComAndState} (hc : AndConsistent s)
    (sender : Fin 2) (idD : ℕ) (st : AndSlotState)
    (hst : sender = 0 → ∀ idA' idB',
      st = .pending idA' idB' ∨ st = .verified idA' idB' →
      s.andHolds 0 idA' idB' idD = true) :
    AndConsistent (s.setAnd sender idD st) := by
  refine ⟨hc.1, fun idA' idB' idD' hs => ?_⟩
  by_cases hsender : sender = 0
  · subst hsender
    by_cases hd : idD' = idD
    · subst hd
      simp only [HComAndState.setAnd, Function.update_self] at hs
      exact hst rfl idA' idB' hs
    · simp only [HComAndState.setAnd, Function.update_self, Function.update_of_ne hd] at hs
      exact hc.2 idA' idB' idD' hs
  · simp only [HComAndState.setAnd, Function.update_of_ne (Ne.symm hsender)] at hs
    exact hc.2 idA' idB' idD' hs

private theorem andConsistent_stepInput {s : HComAndState} (hc : AndConsistent s)
    (i : Fin 2) (x : HComAndInput) :
    AndConsistent (s.stepInput i x).2 := by
  cases x with
  | commit id b =>
    by_cases hi : i = 0
    · subst hi
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
      split_ifs with hlt
      · have hn := (Bool.and_eq_true_iff.mp hlt).2
        refine ⟨fun ids v hv => ?_, fun idA idB idD hs =>
          bitsAndHolds_update_of_isNone
            (hc.2 idA idB idD (by simpa only [Function.update_self] using hs)) hn⟩
        obtain ⟨hall, rfl⟩ := hc.1 ids v (by simpa only [Function.update_self] using hv)
        exact ⟨allCommitted_update_of_allCommitted hall,
          (xorBits_update_of_allCommitted hall hn).symm⟩
      · exact hc
    · simpa [HComAndState.stepInput, HCom2State.stepInput, AndConsistent, Ne.symm hi] using hc
  | openLin ids =>
    by_cases hi : i = 0
    · subst hi
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
      split_ifs with hall
      · refine ⟨fun ids' v hv => ?_, hc.2⟩
        simp only [Function.update_self] at hv
        by_cases hEq : ids' = ids
        · subst hEq
          rw [Function.update_self, Option.some.injEq] at hv
          exact ⟨hall, hv.symm⟩
        · rw [Function.update_of_ne hEq] at hv
          exact hc.1 ids' v hv
      · exact hc
    · simpa [HComAndState.stepInput, HCom2State.stepInput, AndConsistent, Ne.symm hi] using hc
  | queryCommit _ | queryOpen _ =>
    simpa [HComAndState.stepInput, HCom2State.stepInput, HComState.stepInput] using hc
  | queryAnd _ _ _ =>
    dsimp only [HComAndState.stepInput]
    cases s.andSlots (1 - i) _ <;> dsimp only <;> (try split_ifs) <;> exact hc
  | proveAnd idA idB idD =>
    dsimp only [HComAndState.stepInput]
    split_ifs with hp
    · refine andConsistent_setAnd hc i idD (.pending idA idB) fun hi _ _ h => ?_
      rcases h with h1 | h2
      · cases h1; exact hi ▸ (Bool.and_eq_true_iff.mp hp).2
      · cases h2
    · exact hc

private theorem andConsistent_stepBackdoor {s : HComAndState} (hc : AndConsistent s)
    (q : HComAndBackdoor) :
    AndConsistent (s.stepBackdoor q).2 := by
  cases q with
  | hcom bq =>
    exact ⟨fun ids v hv => by
        simpa only [HComState.allCommitted, HComAndState.stepBackdoor_bits,
          HComAndState.stepBackdoor_opened] using hc.1 ids v
            (by simpa [HComAndState.stepBackdoor_opened] using hv),
      fun idA idB idD hs => by
        simpa only [HComAndState.stepBackdoor_bits] using
          hc.2 idA idB idD (by simpa [HComAndState.stepBackdoor] using hs)⟩
  | queryAnd _ _ =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots _ _ <;> exact hc
  | deliverAnd sender idD =>
    cases hs_eq : s.andSlots sender idD <;>
      simp only [HComAndState.stepBackdoor, hs_eq] <;> split_ifs <;> try exact hc
    refine andConsistent_setAnd hc sender idD (.verified _ _) fun hs0 _ _ h => ?_
    subst hs0
    rcases h with h1 | h2
    · cases h1
    · cases h2; exact hc.2 _ _ idD (Or.inl hs_eq)
  | abortAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots sender idD <;> dsimp only <;> first
      | exact hc
      | exact andConsistent_setAnd hc sender idD .aborted fun _ _ _ h => by
          cases h <;> contradiction

private theorem andConsistent_corruptRouter_runFrom {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (p : ProbOracleComp (protocolSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput))) α)
    (s : HComAndState) (hc : AndConsistent s) {r : α} {s' : HComAndState}
    (hmem : (r, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom p s)).support) :
    AndConsistent s' := by
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fHComAnd cap).toProtocol κ C)
    (fun s₁ s₂ => AndConsistent s₁ → AndConsistent s₂) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fun q₀ s₁ y hy hc₁ => ?_) p s hmem hc
  dsimp only [IdealFunctionality.toProtocol, fHComAnd, StateT.run] at hy
  rcases q₀ with ⟨i, x⟩ | bq
  · rw [Machine.closeEval_sample, ProbComp.eval_pure] at hy
    exact (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hy)) ▸
      andConsistent_stepInput hc₁ i x
  · rw [Machine.closeEval_sample, ProbComp.eval_pure] at hy
    exact (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hy)) ▸
      andConsistent_stepBackdoor hc₁ bq

private theorem andConsistent_contradiction {s : HComAndState} (hc : AndConsistent s)
    (h0 : (s.stepInput 1 (.queryOpen [0])).1 = some (.openedLin [0] true))
    (h1 : (s.stepInput 1 (.queryOpen [1])).1 = some (.openedLin [1] true))
    (h2 : (s.stepInput 1 (.queryOpen [2])).1 = some (.openedLin [2] false))
    (ha : (s.stepInput 1 (.queryAnd 0 1 2)).1 = some (.andVerified 0 0 1 2)) : False := by
  have hb (id : ℕ) (v : Bool)
      (hq : (s.stepInput 1 (.queryOpen [id])).1 = some (.openedLin [id] v)) :
      (s.hcom.bank 0).bits id = some v := by
    simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      Fin.reduceSub] at hq
    split_ifs at hq with hd
    · cases hop : (s.hcom.bank 0).opened [id] with
      | none => simp [hop] at hq
      | some w =>
        simp only [hop, Option.some.injEq, HComAndOutput.openedLin.injEq,
          Option.map_some, HComOutput.toAnd] at hq
        obtain ⟨hall, hval⟩ := hc.1 [id] w hop
        rcases Option.isSome_iff_exists.mp
          (by simpa [HComState.allCommitted] using hall) with ⟨bit, hbit⟩
        simp_all [xorBits]
    · cases hq
    · cases hq
  have hb0 := hb 0 true h0
  have hb1 := hb 1 true h1
  have hb2 := hb 2 false h2
  simp only [HComAndState.stepInput, Fin.reduceSub] at ha
  cases hslot : s.andSlots 0 2 <;> simp_all
  next idA' idB' =>
    split_ifs at ha with heq
    · have hholds := hc.2 idA' idB' 2 (Or.inr hslot)
      simp_all [bitsAndHolds]
    · simp at ha

private theorem eval_ideal_comAndCheat_tail
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
    {κ : ℕ} (st : (execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).State)
    (hc : AndConsistent st.2) :
    (Machine.closeEval
      ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).runFrom
        comAndCheatTail st)).map Prod.fst = PMF.pure false := by
  rcases st with ⟨sA, (sF : HComAndState)⟩
  have hi : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hstep (x : HComAndInput) (sF' : HComAndState)
      (k : Option HComAndOutput → ProbOracleComp ComAndExecSpec Bool) :
      Machine.closeEval ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).runFrom
          (queryParty 1 x >>= k) (sA, sF')) =
        Machine.closeEval ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).runFrom
          (k (sF'.stepInput 1 x).1) (sA, (sF'.stepInput 1 x).2)) := by
    refine (closeEval_execMachine_ideal_queryParty (fHComAnd (fun _ => 3)) S κ hi x k sA sF').trans
      ?_
    dsimp only [fHComAnd, StateT.run]
    rw [ProbComp.eval_pure]
    exact PMF.pure_bind _ _
  dsimp only [comAndCheatTail]
  refine (congrArg (PMF.map Prod.fst) (hstep (.queryOpen [0]) sF _)).trans ?_
  refine (congrArg (PMF.map Prod.fst) (hstep (.queryOpen [1]) _ _)).trans ?_
  refine (congrArg (PMF.map Prod.fst) (hstep (.queryOpen [2]) _ _)).trans ?_
  refine (congrArg (PMF.map Prod.fst) (hstep (.queryAnd 0 1 2) _ _)).trans ?_
  refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_pure _)).trans ?_
  refine (PMF.pure_map _ _).trans ?_
  exact congrArg PMF.pure (decide_eq_false fun ⟨h0, h1, h2, ha⟩ =>
    andConsistent_contradiction hc h0 h1 h2 ha)

/-- **Ideal impossibility for `comAndCheatEnv`:** against every simulator `S`,
`fHComAnd (fun _ => 3)` outputs `false` with probability `1` on `comAndCheatEnv κ z`
under `C = {0}`. -/
theorem eval_exec_fHComAnd_comAndCheatEnv_eq_pure_false
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComAnd (fun _ => 3)).toProtocol S {0} comAndCheatEnv κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  have hc0 : AndConsistent st₀.2 := by
    dsimp only [execMachine, Machine.init, Machine.comp, corruptRouter,
      IdealFunctionality.toProtocol, fHComAnd] at hst₀
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hst₀
    supp_cases hst₀ with ⟨_, _, hst₀'⟩
    rw [congrArg Prod.snd hst₀']
    exact ⟨fun _ _ h => by simp [HComAndState.init, HCom2State.init] at h,
      fun _ _ _ h => by rcases h with h | h <;> simp [HComAndState.init] at h⟩
  change (Machine.closeEval ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).runFrom
      (comAndCheatPrefix >>= fun _ => comAndCheatTail) st₀)).map Prod.fst = PMF.pure false
  rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨_, st₁⟩ hmem => ?_
  have hc1 : AndConsistent st₁.2 :=
    Machine.mem_support_closeEval_runFrom_invariant
      (execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}) (fun q => q.isRight = true)
      (fun s₁ s₂ => AndConsistent s₁.2 → AndConsistent s₂.2)
      (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) comAndCheatPrefix
      (queryAdvSeq_queriesSatisfy _) st₀ hmem (fun q st {y} hq hy hc' => by
        rcases q with _ | q
        · cases hq
        · dsimp only [execMachine, Machine.liftRight, Machine.comp, StateT.run] at hy
          rw [Machine.closeEval_map] at hy
          rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨⟨⟨_, _⟩, sF₁⟩, hrf, hEq⟩
          exact (congrArg (fun p : _ × _ => p.2.2) hEq) ▸
            andConsistent_corruptRouter_runFrom (fun _ => 3) κ {0} _ st.2 hc' hrf) hc0
  exact eval_ideal_comAndCheat_tail st₁ hc1

private def cheatF2State : HCom2State :=
  cheatF2Steps.foldl stepF2 (HCom2State.init 3)

private theorem cheatF2State_queryOpen :
    (cheatF2State.stepInput 1 (.queryOpen [0])).1 = some (.openedLin [0] true) ∧
      (cheatF2State.stepInput 1 (.queryOpen [1])).1 = some (.openedLin [1] true) ∧
      (cheatF2State.stepInput 1 (.queryOpen [2])).1 = some (.openedLin [2] false) := by
  simp [cheatF2State, cheatF2Steps, stepF2, HCom2State.init, HCom2State.stepInput,
    HCom2State.stepBackdoor, HComState.stepSender, HComState.stepReceiver, HComState.stepBackdoor,
    HComState.allCommitted, xorBits]

private theorem closeEval_comAndProtocol_cheatF2Steps {α : Type}
    (qs : List ((Fin 2 × HComInput) ⊕ HCom2Backdoor))
    (hq : ∀ q ∈ qs, match q with | .inl (p, _) => p ∈ ({0} : Finset (Fin 2)) | .inr _ => True)
    (st₁ : ComAndHybridState) (st₂ : HCom2State) (cont : Unit → ProbOracleComp (execSpec 2
      HComAndInput HComAndOutput (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)) α) :
    Machine.closeEval ((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).runFrom
      (queryAdvSeq (qs.map Sum.inr) >>= cont) (st₁, st₂)) = Machine.closeEval ((corruptRouter {0}
      (comAndProtocol (fun _ => 3) 0 {0})).runFrom (cont ()) (st₁, qs.foldl stepF2 st₂)) := by
  induction qs generalizing st₂ with
  | nil =>
    simp only [List.map_nil, queryAdvSeq, pure_bind]
    rfl
  | cons q qs ih =>
    simp only [List.map_cons, queryAdvSeq, queryAdv, bind_assoc]
    have hstep : Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
        (.inr (.inr (.inr q)))).run (st₁, st₂)) = PMF.pure (.inr (.inr (match q with
          | .inl q' => .inl (st₂.stepInput q'.1 q'.2).1
          | .inr bq => .inr (st₂.stepBackdoor bq).1)), (st₁, stepF2 st₂ q)) := by
      refine (closeEval_comAndProtocol_subNet (fun _ => 3) 0 {0} q (st₁, st₂)).trans ?_
      rcases q with ⟨p, x⟩ | bq
      · simp only [routedPure, routeNet, hq (.inl (p, x)) (List.mem_cons_self ..), ↓reduceIte,
          stepF2]
        rfl
      · rfl
    refine (Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ hstep).trans ?_
    exact ih (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) (stepF2 st₂ q)

private theorem closeEval_comAndProtocol_comAndCheat_tail :
    PMF.map Prod.fst (Machine.closeEval ((corruptRouter {0}
      (comAndProtocol (fun _ => 3) 0 {0})).runFrom
      (queryAdvSeq [.inl (.sendChallenge 0 0 1 2), .inl (.finishVerify 0 2)] >>=
        fun _ => comAndCheatTail) ({}, cheatF2State))) = PMF.pure true := by
  let sC1 : ComAndHybridState := ({} : ComAndHybridState).setVerifier 0 2 (.challenged 0 1 [])
  let sC2 : ComAndHybridState := sC1.setVerifier 0 2 (.verified 0 1)
  have h0mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1not : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hsb0 : (sampleBits 0).eval = PMF.pure ([] : List Bool) := by
    rw [eval_sampleBits 0]
    refine PMF.ext fun xs => by
      simp only [PMF.map_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_eq_single
        (Fin.elim0 : Fin 0 → Bool) (fun b hb => (hb (Subsingleton.elim b _)).elim)]
      cases xs <;> simp [List.ofFn_zero]
  have hchal : Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
        (.inr (.inr (.inl (.sendChallenge 0 0 1 2))))).run ({}, cheatF2State)) =
      PMF.pure (.inr (.inl (.challenge (some []))), (sC1, cheatF2State)) := by
    rw [closeEval_real_sendChallenge 0 0 1 2 {} cheatF2State rfl, hsb0]
    simp [h1not, h0mem, cheatF2State, cheatF2Steps, stepF2, evalCheckAuxCom, HCom2State.init,
      HCom2State.stepInput, HCom2State.stepBackdoor, HComState.stepSender, HComState.stepBackdoor]
    rfl
  have hfin : Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
        (.inr (.inr (.inl (.finishVerify 0 2))))).run (sC1, cheatF2State)) =
      PMF.pure (.inr (.inl .ack), (sC2, cheatF2State)) := by
    rw [closeEval_real_finishVerify 0 2 sC1 cheatF2State rfl]
    simp [h1not, sC1, sC2, cheatF2State, cheatF2Steps, stepF2, evalVerifyAux, HCom2State.init,
      HCom2State.stepInput, HCom2State.stepBackdoor, HComState.stepSender, HComState.stepBackdoor,
      ComAndHybridState.setVerifier]
    rfl
  have hqOpen : ∀ id : ℕ, id < 3 →
      Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
          (.inl (1, .queryOpen [id]))).run (sC2, cheatF2State)) =
        PMF.pure ((cheatF2State.stepInput 1 (.queryOpen [id])).1.map HComOutput.toAnd,
          (sC2, cheatF2State)) := fun id hid => by
    rw [closeEval_real_queryOpen h1not [id] sC2 cheatF2State]
    simp only [show ([id] : List ℕ).all (· < 3) = true by simp [hid], ↓reduceIte]
    rfl
  have hqAnd : Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
        (.inl (1, .queryAnd 0 1 2))).run (sC2, cheatF2State)) =
      PMF.pure (some (.andVerified 0 0 1 2), (sC2, cheatF2State)) := by
    rw [closeEval_real_queryAnd h1not 0 1 2 sC2 cheatF2State]
    simp only [Fin.reduceSub, sC2, ComAndHybridState.setVerifier, Function.update_self,
      Bool.and_self]
    rfl
  dsimp only [queryAdvSeq, bind_assoc, queryAdv, comAndCheatTail, queryParty]
  refine (congrArg (PMF.map Prod.fst)
    ((Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ hchal).trans
    ((Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ hfin).trans
    ((Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hqOpen 0 (by decide))).trans
    ((Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hqOpen 1 (by decide))).trans
    ((Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hqOpen 2 (by decide))).trans
    ((Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ hqAnd).trans
      (Machine.closeEval_pure _)))))))).trans ((PMF.pure_map _ _).trans ?_)
  simp only [cheatF2State_queryOpen.1, cheatF2State_queryOpen.2.1, cheatF2State_queryOpen.2.2,
    Option.map_some, HComOutput.toAnd]
  rfl

/-- **Real cheating success (`κ = 0`):** on `comAndCheatEnv 0 z` under `C = {0}`,
`comAndProtocol (fun _ => 3)` accepts the false AND proof with probability `1`. -/
theorem eval_exec_comAndProtocol_comAndCheatEnv_eq_pure_true (z : List Bool) :
    (exec (comAndProtocol (fun _ => 3)) (dummyAdversary 2 _ _) {0}
      comAndCheatEnv 0 z).eval = PMF.pure true := by
  rw [exec_dummyAdversary (π := comAndProtocol (fun _ => 3)),
    Machine.eval_run_eq_bind_closeEval, realMachine_init_eval]
  refine (PMF.pure_bind (({} : ComAndHybridState), HCom2State.init (extCap (fun _ => 3) 0))
    _).trans ?_
  dsimp only [comAndCheatEnv, comAndCheatPrefix]
  rw [queryAdvSeq_append, bind_assoc, show extCap (fun _ => 3) 0 = 3 from rfl]
  refine (congrArg (PMF.map Prod.fst) (closeEval_comAndProtocol_cheatF2Steps cheatF2Steps
    (by simp [cheatF2Steps]) {} (HCom2State.init 3) _)).trans ?_
  exact closeEval_comAndProtocol_comAndCheat_tail

/-- **Exact `1`-advantage soundness sharpness at `κ = 0`, `C = {0}`:** against every simulator `S`,
`comAndCheatEnv` distinguishes `comAndProtocol (fun _ => 3)` from `(fHComAnd (fun _ => 3))`
with advantage `1`. -/
theorem advantage_comAndCheatEnv_eq_one
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    (z : List Bool) :
    advantage (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
      (dummyAdversary 2 _ _) S {0} comAndCheatEnv 0 z = 1 := by
  rw [advantage]
  change Game.advantage
      (exec (comAndProtocol (fun _ => 3)) (dummyAdversary 2 _ _) {0} comAndCheatEnv 0 z).eval
      (exec (fHComAnd (fun _ => 3)).toProtocol S {0} comAndCheatEnv 0 z).eval = 1
  rw [eval_exec_comAndProtocol_comAndCheatEnv_eq_pure_true z,
    eval_exec_fHComAnd_comAndCheatEnv_eq_pure_false S 0 z]
  apply NNReal.eq
  rw [Game.coe_advantage]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false]
  norm_num

/-- **Concrete `Game.IndistinguishableWithin` refutation (`κ = 0`, `C = {0}`):** no simulator `S`
achieves `ε 0 q < 1` for `q ≥ 18`. -/
theorem not_indistinguishableWithin_comAndCheatEnv
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    {q : ℕ} (hq : 18 ≤ q) {ε : ℕ → ℕ → ℝ≥0} (hlt : ε 0 q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (comAndProtocol (fun _ => 3)))
      (ucGame (fHComAnd (fun _ => 3)).toProtocol S) ucWithinCalls ε := by
  intro hInd
  refine Game.IndistinguishableWithin.not_of_lt 0 q ⟨{0}, comAndCheatEnv, []⟩
    ((comAndCheatEnv_isQueryBounded 0 []).mono hq) ?_ hInd
  dsimp only [ucDummyGame, ucGame]
  change ε 0 q < advantage (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
    (dummyAdversary 2 _ _) S {0} comAndCheatEnv 0 []
  rwa [advantage_comAndCheatEnv_eq_one S []]

private theorem not_lt_of_comAndCheatEnv_bound
    {A₀ : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
    (hA0 : A₀ 0 {0} = dummyAdversary 2 _ _ 0 {0})
    (S₀ : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    {ε : ℝ≥0}
    (hbd : Game.advantage
      (Computational.sampled (exec (comAndProtocol (fun _ => 3)) A₀ {0} comAndCheatEnv)
        (fun _ => pure []) 0)
      (Computational.sampled (exec (fHComAnd (fun _ => 3)).toProtocol S₀ {0} comAndCheatEnv)
        (fun _ => pure []) 0) ≤ ε)
    (hlt : ε < 1) : False := by
  have hadv : Game.advantage
      (Computational.sampled (exec (comAndProtocol (fun _ => 3)) A₀ {0} comAndCheatEnv)
        (fun _ => pure []) 0)
      (Computational.sampled (exec (fHComAnd (fun _ => 3)).toProtocol S₀ {0} comAndCheatEnv)
        (fun _ => pure []) 0) = 1 := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    have hex : exec (comAndProtocol (fun _ => 3)) A₀ {0} comAndCheatEnv 0 [] =
        exec (comAndProtocol (fun _ => 3)) (dummyAdversary 2 _ _) {0} comAndCheatEnv 0 [] := by
      unfold exec execMachine
      rw [hA0]
    rw [hex]
    exact advantage_comAndCheatEnv_eq_one S₀ []
  rw [hadv] at hbd
  exact not_lt_of_ge hbd hlt

/-- **Concrete `ConcreteWitness` refutation (`κ = 0`, `C = {0}`):** no simulator `S₀`
witnesses `ConcreteWitness` against `comAndCheatEnv` whenever `ε 0 q < 1` and `18 ≤ q`. -/
theorem not_concreteWitness_comAndCheatEnv {qA qS : ℕ → ℕ} {Φ : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (S₀ : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    {q : ℕ} (hq : 18 ≤ q) (hlt : ε 0 q < 1) :
    ¬ Computational.ConcreteWitness
      (ucCallProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR _ _ qA)
      (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) _ _ qS)
      (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
      (dummyAdversary 2 _ _) S₀ Φ ε := fun hw =>
  not_lt_of_comAndCheatEnv_bound (A₀ := dummyAdversary 2 _ _) rfl S₀
    (hw.bound 0 q {0} comAndCheatEnv (fun _ => pure []) fun z =>
      (comAndCheatEnv_isQueryBounded 0 z).mono hq) hlt

/-- **Concrete `ConcreteEmulates` refutation (`κ = 0`):** no simulator achieves
`ConcreteEmulates` between `comAndProtocol (fun _ => 3)` and `(fHComAnd (fun _ => 3)).toProtocol`
with `ε 0 q < 1` and `1 ≤ qA 0` for `q ≥ 18`. -/
theorem not_concreteEmulates_comAndCheatEnv {qA qS : ℕ → ℕ} {Φ : ℕ → ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0} (hqA : 1 ≤ qA 0) {q : ℕ} (hq : 18 ≤ q) (hlt : ε 0 q < 1) :
    ¬ Computational.ConcreteEmulates
      (ucCallProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR) qA)
      (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR) qS)
      (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol Φ ε := by
  intro hem
  let A₀ : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR) :=
    fun κ C => match κ with
      | 0 => dummyAdversary 2 _ _ 0 C
      | _ + 1 =>
        { State := Unit
          init := pure ()
          handle := fun _ => pure (Sum.inl none) }
  have hA₀ : ∀ κ C, (A₀ κ C).IsBounded (qA κ) := by
    rintro (_ | κ) C
    · exact (dummyAdversary_polyBounded 2 _ _ 0 C).mono (by simp [hqA])
    · refine ⟨OracleComp.IsCostBounded.pure () (qA (κ + 1)), fun _ s => ?_⟩
      dsimp only [A₀]
      rw [StateT.run_pure]
      exact OracleComp.IsCostBounded.pure (Sum.inl none, s) (qA (κ + 1))
  obtain ⟨S₀, hw⟩ := hem A₀ hA₀
  exact not_lt_of_comAndCheatEnv_bound (A₀ := A₀) rfl S₀
    (hw.bound 0 q {0} comAndCheatEnv (fun _ => pure []) fun z =>
      (comAndCheatEnv_isQueryBounded 0 z).mono hq) hlt

end NonVacuityAndSharpness

end Cslib.Crypto.Protocols.UC
