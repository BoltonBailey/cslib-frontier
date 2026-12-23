/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.LevinCircuits
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMN
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime

/-!
# Minimal `True(Π₁⁰)` Detachment, Deductive Systems, and Unconditional r.e. Incompleteness

This module formalizes:
* minimal single-premise `True(Π₁⁰)` detachment (`Pi1TrueDetaches`), equivalences for `SAT ∉ P`
  and `L ∉ P/poly`, and conditional massive-interval `DTIME` / `SIZE` / Natural Proofs steps
  (`SAT_mem_blockIO_DTIME_of_provesSatBlockImpliesHard`,
  `circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
  `circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
  `not_eventually_mem_useful_of_provesCircuitBlockImpliesHard`, `not_isLarge_singleton_slices`);
* the streamlined `ArithDeductiveSystem` interface, its `True(Π₁⁰)` extension `pi1TrueExtension`,
  and unconditional r.e. incompleteness for `Π₁⁰`, `Σ₂⁰`, and `T + True(Π₁⁰)` on `Π₂⁰`
  (`not_isRE_pi1True`, `not_isRE_sigma2Holds`, `exists_pi2NegHolds_not_pi1TrueDetaches_of_isRE`);
* the sound, `Σ₁`-complete r.e. deductive system constructor `reArithSystem`, concrete r.e.
  `SAT` and circuit bridge axiom schemas (`satBlockBridgeAx`, `circuitBlockBridgeAx`), and a
  nontrivial non-collapsing r.e. witness (`exists_sigma1Complete_unprovable_true_Sigma2`).
-/

public section

namespace Cslib.Complexity.Independence

open Cslib Cslib.Circuits Cslib.Logic.PL Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Minimal `True(Π₁⁰)` detachment and conditional bridge steps -/

/-- Single-premise `True(Π₁⁰)` detachment over a `Π₁⁰`-conditional provability relation
`R : Pi1Form → Sigma2Form → Prop`: some semantically true `Π₁⁰` sentence `φ` derives `s` under `R`
(without requiring finite-conjunction closure on `Pi1Form`). -/
@[expose] def Pi1TrueDetaches (R : Pi1Form → Sigma2Form → Prop) (s : Sigma2Form) : Prop :=
  ∃ φ : Pi1Form, Pi1True φ ∧ R φ s

/-- Minimal-hypothesis `Σ₂⁰` completeness of single-premise `True(Π₁⁰)` detachment: any sound
relation `ProvesPi1ImpSigma2` admitting existential introduction from `s.fiber c` detaches a uniform
`Σ₂⁰` sentence `s` iff `s.Holds`. -/
theorem pi1TrueDetaches_iff_holds {ProvesPi1ImpSigma2 : Pi1Form → Sigma2Form → Prop}
    (hSound : ∀ φ s, ProvesPi1ImpSigma2 φ s → Pi1True φ → s.Holds)
    (hExists : ∀ (s : Sigma2Form) (c : ℕ), ProvesPi1ImpSigma2 (s.fiber c) s) (s : Sigma2Form) :
    Pi1TrueDetaches ProvesPi1ImpSigma2 s ↔ s.Holds :=
  ⟨fun ⟨φ, hφ, hp⟩ => hSound φ s hp hφ,
    fun ⟨c, hc⟩ => ⟨s.fiber c, (s.pi1True_fiber_iff c).mpr hc, hExists s c⟩⟩

/-- Minimal-hypothesis equivalence between `SAT ∉ P encCNF` and unprovability of `levinSatForm`
under `Pi1TrueDetaches ProvesPi1ImpSigma2` (after Aaronson 2003, unrefereed *Bull. EATCS* 81 survey
column, §5, pp. 14-15 of author PDF). -/
theorem SAT_notMem_P_iff_not_pi1TrueDetaches {ProvesPi1ImpSigma2 : Pi1Form → Sigma2Form → Prop}
    (hSound : ∀ φ s, ProvesPi1ImpSigma2 φ s → Pi1True φ → s.Holds)
    (hExists : ∀ (s : Sigma2Form) (c : ℕ), ProvesPi1ImpSigma2 (s.fiber c) s) :
    SAT ∉ P encCNF ↔ ¬ Pi1TrueDetaches ProvesPi1ImpSigma2 levinSatForm :=
  (not_congr levinSatForm_holds_iff_SAT_mem_P.symm).trans
    (not_congr (pi1TrueDetaches_iff_holds hSound hExists levinSatForm).symm)

/-- Minimal-hypothesis equivalence between `L ∉ PPoly` and unprovability of `circuitEasyForm L hDec`
under `Pi1TrueDetaches ProvesPi1ImpSigma2` (after Aaronson 2003, unrefereed *Bull. EATCS* 81 survey
column, §5, pp. 14-15 of author PDF). -/
theorem notMem_PPoly_iff_not_pi1TrueDetaches {ProvesPi1ImpSigma2 : Pi1Form → Sigma2Form → Prop}
    (hSound : ∀ φ s, ProvesPi1ImpSigma2 φ s → Pi1True φ → s.Holds)
    (hExists : ∀ (s : Sigma2Form) (c : ℕ), ProvesPi1ImpSigma2 (s.fiber c) s)
    (L : Language Bool) (hDec : IsDecidable L encBits) :
    L ∉ Boolean.PPoly ↔ ¬ Pi1TrueDetaches ProvesPi1ImpSigma2 (circuitEasyForm L hDec) :=
  (not_congr (circuitEasyForm_holds_iff_mem_PPoly L hDec).symm).trans
    (not_congr (pi1TrueDetaches_iff_holds hSound hExists (circuitEasyForm L hDec)).symm)

/-- Explicit proof-theoretic bridge hypothesis for the uniform `SAT` deduction step: for every `M`,
`ProvesPi1ImpPi2` relates `satBlockHardPi1 H.desc H.total M` to `levinSatForm` (in first-order
`PA`/`ZFC`, this obligation corresponds to internal provable totality of `H̃ ∘ H̃` and monotonicity
of `SAT.levinStage`, which is assumed here). -/
@[expose] def ProvesSatBlockImpliesHard (ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop)
    (H : TotalGrowthDesc) : Prop :=
  ∀ M : ℕ, ProvesPi1ImpPi2 (satBlockHardPi1 H.desc H.total M) levinSatForm

/-- Explicit proof-theoretic bridge hypothesis for the non-uniform circuit deduction step: for
every `M`, `ProvesPi1ImpPi2` relates `circuitBlockHardPi1 H.desc H.total L hDec M` to
`circuitEasyForm L hDec` (abstract bridge assumption without first-order `PA`/`ZFC`
instantiation). -/
@[expose] def ProvesCircuitBlockImpliesHard (ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop)
    (H : TotalGrowthDesc) (L : Language Bool) (hDec : IsDecidable L encBits) : Prop :=
  ∀ M : ℕ, ProvesPi1ImpPi2 (circuitBlockHardPi1 H.desc H.total L hDec M)
    (circuitEasyForm L hDec)

/-- Minimal-hypothesis predicate-level conditional deduction step for `SAT` (after Ben-David and
Halevi 1992, unrefereed Technion TR 714, locator not verified, and Aaronson 2003, unrefereed survey
column, §5, pp. 14-15, Lemma 3, p. 15 of author PDF; single-relation contrapositive over
`Pi1TrueDetaches`, not the full first-order `PA`/`ZFC` theorem; see `SAT_mem_blockIO_DTIME` for the
unconditional algorithmic core): if `ProvesSatBlockImpliesHard ProvesPi1ImpPi2 H` holds and
`Pi1TrueDetaches ProvesPi1ImpPi2` fails to derive `levinSatForm`, then every
`satBlockHardPi1 H.desc H.total M` is false and `SAT` admits a zero-false-positive (`B ⊆ SAT`)
native Levin-search decider in
`DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1)))` agreeing with `SAT` on
infinitely many inhabited intervals `[H̃ k, H̃ (H̃ k)]`. Applies directly to `T.ProvesPi1ImpPi2` for
any `T : ArithDeductiveSystem` since `(pi1TrueExtension T).ProvesPi2 = Pi1TrueDetaches
T.ProvesPi1ImpPi2`. -/
theorem SAT_mem_blockIO_DTIME_of_provesSatBlockImpliesHard
    {ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop} (H : TotalGrowthDesc)
    (hBridge : ProvesSatBlockImpliesHard ProvesPi1ImpPi2 H)
    (hUnprov : ¬ Pi1TrueDetaches ProvesPi1ImpPi2 levinSatForm) :
    ∃ (C : ℕ) (B : Set (CNF ℕ)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1))) ∧
      (∀ M : ℕ, ∃ k ≥ M,
        M ≤ H.clockedGrowth k ∧
        (∃ φ : CNF ℕ, H.clockedGrowth k ≤ (encCNF φ).length ∧
          (encCNF φ).length ≤ H.clockedGrowth (H.clockedGrowth k)) ∧
        ∀ φ : CNF ℕ,
          H.clockedGrowth k ≤ (encCNF φ).length →
          (encCNF φ).length ≤ H.clockedGrowth (H.clockedGrowth k) →
          (φ ∈ SAT ↔ φ ∈ B)) ∧
      SAT ∈ BlockInfinitelyOften encCNF H.clockedGrowth
        (DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1)))) :=
  SAT_mem_blockIO_DTIME_of_forall_not_pi1True_satBlockHard H.desc H.total
    fun M hTrue => hUnprov ⟨satBlockHardPi1 H.desc H.total M, hTrue, hBridge M⟩

/-- Minimal-hypothesis predicate-level conditional deduction step for non-uniform Boolean circuits
(after Ben-David and Halevi 1992, unrefereed Technion TR 714, locator not verified, and Aaronson
2003, unrefereed survey column, §5, pp. 14-15, Lemma 3, p. 15 of author PDF; single-relation
contrapositive over `Pi1TrueDetaches`, without first-order `PA`/`ZFC` instantiation; see
`circuit_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard` for the unconditional formula-level
core): if `ProvesCircuitBlockImpliesHard ProvesPi1ImpPi2 H L hDec` holds and
`Pi1TrueDetaches ProvesPi1ImpPi2` fails to derive `circuitEasyForm L hDec`, then on infinitely many
massive intervals `[H̃ k, H̃ (H̃ k)]`, every slice `L.slice n` has De Morgan circuit complexity at
most `slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n)`. -/
theorem circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard
    {ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop} (H : TotalGrowthDesc)
    (L : Language Bool) (hDec : IsDecidable L encBits)
    (hBridge : ProvesCircuitBlockImpliesHard ProvesPi1ImpPi2 H L hDec)
    (hUnprov : ¬ Pi1TrueDetaches ProvesPi1ImpPi2 (circuitEasyForm L hDec)) :
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n → n ≤ H.clockedGrowth (H.clockedGrowth k) →
      complexity Boolean.interpretation (single (L.slice n)) ≤
        slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) :=
  circuit_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard H.desc H.total L hDec
    fun M hTrue => hUnprov ⟨circuitBlockHardPi1 H.desc H.total L hDec M, hTrue, hBridge M⟩

/-- Minimal-hypothesis predicate-level conditional step phrasing
`circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard` directly in
`BlockInfinitelyOften encBits H.clockedGrowth` on `Cslib.Circuits.Boolean.SIZE`. -/
theorem circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard
    {ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop} (H : TotalGrowthDesc)
    (L : Language Bool) (hDec : IsDecidable L encBits)
    (hBridge : ProvesCircuitBlockImpliesHard ProvesPi1ImpPi2 H L hDec)
    (hUnprov : ¬ Pi1TrueDetaches ProvesPi1ImpPi2 (circuitEasyForm L hDec)) :
    (L : Set (List Bool)) ∈ BlockInfinitelyOften encBits H.clockedGrowth
      (Boolean.SIZE (fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1)) :=
  circuit_mem_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard H.desc H.total L hDec
    fun M hTrue => hUnprov ⟨circuitBlockHardPi1 H.desc H.total L hDec M, hTrue, hBridge M⟩

/-- Auxiliary observation on [RazborovRudich1997]: for any language `L : Language Bool`, the
singleton slice property `fun n => {L.slice n}` has cardinality `1` at each `n` and therefore fails
`Cslib.Circuits.Boolean.NaturalProof.IsLarge`. -/
theorem not_isLarge_singleton_slices (L : Language Bool) :
    ¬ Boolean.NaturalProof.IsLarge (fun n => {L.slice n}) := by
  rintro ⟨c, hc⟩
  obtain ⟨n, h1, h2⟩ := (hc.and (PolynomiallyBounded.eventually_lt_two_pow
    (f := fun n => c * n) (by fun_prop))).exists
  rw [Set.ncard_singleton, mul_one] at h1
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  omega

/-- Minimal-hypothesis conditional step on Natural Proofs usefulness across massive intervals (after
Ben-David and Halevi 1992, unrefereed Technion TR 714, locator not verified, and
[RazborovRudich1997]): if `C` is useful against
`SIZE (fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1)`,
`ProvesCircuitBlockImpliesHard ProvesPi1ImpPi2 H L hDec` holds, and
`Pi1TrueDetaches ProvesPi1ImpPi2` fails to derive `circuitEasyForm L hDec`, then `L.slice n ∉ C n`
across infinitely many massive intervals `[H̃ k, H̃ (H̃ k)]`. -/
theorem not_eventually_mem_useful_of_provesCircuitBlockImpliesHard
    {ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop} (H : TotalGrowthDesc)
    (L : Language Bool) (hDec : IsDecidable L encBits)
    (hBridge : ProvesCircuitBlockImpliesHard ProvesPi1ImpPi2 H L hDec)
    (hUnprov : ¬ Pi1TrueDetaches ProvesPi1ImpPi2 (circuitEasyForm L hDec))
    {C : ∀ n, Set (Cslib.BooleanFunction n)}
    (hUse : Boolean.NaturalProof.IsUseful
      (Boolean.SIZE (fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1)) C) :
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n → n ≤ H.clockedGrowth (H.clockedGrowth k) → L.slice n ∉ C n :=
  not_eventually_mem_useful_of_forall_not_pi1True_circuitBlockHard H.desc H.total L hDec
    (fun M hTrue => hUnprov ⟨circuitBlockHardPi1 H.desc H.total L hDec M, hTrue, hBridge M⟩) hUse

/-! ### `ArithDeductiveSystem` and its `True(Π₁⁰)` extension -/

private def pi1NonEmptyTrue : Pi1Form :=
  { tapes := 0
    q₀ := 0
    table := [(⟨0, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit true), none⟩)] }

private theorem pi1True_pi1NonEmptyTrue : Pi1True pi1NonEmptyTrue :=
  pi1True_of_noFalseEmit (by decide)

/-- Streamlined `Π₁⁰`/`Σ₁⁰`/`Σ₂⁰`/`Π₂⁰` deductive interface recording soundness on `Π₁⁰`, `Σ₁⁰`,
and `Π₁⁰`-conditional judgements, together with modus ponens, existential fiber introduction, and
weakening (soundness of unconditional `Σ₂⁰`/`Π₂⁰` theorems is derived via weakening from any true
`Π₁⁰` sentence; without first-order `PA`/`ZFC` instantiation). -/
structure ArithDeductiveSystem where
  /-- `T` proves the `Π₁⁰` sentence `d`. -/
  ProvesPi1 : Pi1Form → Prop
  /-- `T` proves the `Σ₁⁰` negation `¬ Pi1True d`. -/
  ProvesNotPi1 : Pi1Form → Prop
  /-- `T` proves the uniform `Σ₂⁰` sentence `s` (`∃ c, s.FiberTrue c`). -/
  ProvesSigma2 : Sigma2Form → Prop
  /-- `T` proves the `Π₂⁰` sentence `¬ s` (`∀ c, ¬ s.FiberTrue c`). -/
  ProvesPi2 : Sigma2Form → Prop
  /-- `T` proves `φ → s` (`T + φ ⊢ s`) for a single `Π₁⁰` premise `φ`. -/
  ProvesPi1ImpSigma2 : Pi1Form → Sigma2Form → Prop
  /-- `T` proves `φ → ¬ s` (`T + φ ⊢ ¬ s`) for a single `Π₁⁰` premise `φ`. -/
  ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop
  /-- Soundness on `Π₁⁰` theorems. -/
  sound_pi1 : ∀ d, ProvesPi1 d → Pi1True d
  /-- Soundness on `Σ₁⁰` theorems. -/
  sound_notPi1 : ∀ d, ProvesNotPi1 d → ¬ Pi1True d
  /-- Soundness of `Π₁⁰`-conditional `Σ₂⁰` proofs. -/
  sound_pi1ImpSigma2 : ∀ φ s, ProvesPi1ImpSigma2 φ s → Pi1True φ → s.Holds
  /-- Soundness of `Π₁⁰`-conditional `Π₂⁰` proofs. -/
  sound_pi1ImpPi2 : ∀ φ s, ProvesPi1ImpPi2 φ s → Pi1True φ → Pi2NegHolds s
  /-- Modus ponens from a proved `Π₁⁰` sentence to a `Σ₂⁰` conclusion. -/
  mp_sigma2 : ∀ φ s, ProvesPi1 φ → ProvesPi1ImpSigma2 φ s → ProvesSigma2 s
  /-- Modus ponens from a proved `Π₁⁰` sentence to a `Π₂⁰` conclusion. -/
  mp_pi2 : ∀ φ s, ProvesPi1 φ → ProvesPi1ImpPi2 φ s → ProvesPi2 s
  /-- Existential introduction from the `c`-th `Π₁⁰` fiber `s.fiber c` of `s`. -/
  exists_intro : ∀ (s : Sigma2Form) (c : ℕ), ProvesPi1ImpSigma2 (s.fiber c) s
  /-- Weakening of unconditional `Σ₂⁰` theorems under any `Π₁⁰` premise. -/
  weaken_sigma2 : ∀ φ s, ProvesSigma2 s → ProvesPi1ImpSigma2 φ s
  /-- Weakening of unconditional `Π₂⁰` theorems under any `Π₁⁰` premise. -/
  weaken_pi2 : ∀ φ s, ProvesPi2 s → ProvesPi1ImpPi2 φ s

/-- Derived soundness on `Σ₂⁰` theorems (via `weaken_sigma2` and `sound_pi1ImpSigma2`). -/
theorem ArithDeductiveSystem.sound_sigma2 (T : ArithDeductiveSystem) (s : Sigma2Form)
    (h : T.ProvesSigma2 s) : s.Holds :=
  T.sound_pi1ImpSigma2 pi1NonEmptyTrue s (T.weaken_sigma2 pi1NonEmptyTrue s h)
    pi1True_pi1NonEmptyTrue

/-- Derived soundness on `Π₂⁰` theorems (via `weaken_pi2` and `sound_pi1ImpPi2`). -/
theorem ArithDeductiveSystem.sound_pi2 (T : ArithDeductiveSystem) (s : Sigma2Form)
    (h : T.ProvesPi2 s) : Pi2NegHolds s :=
  T.sound_pi1ImpPi2 pi1NonEmptyTrue s (T.weaken_pi2 pi1NonEmptyTrue s h)
    pi1True_pi1NonEmptyTrue

/-- A deductive system `T` is `Σ₁`-complete when it proves every true `Σ₁⁰` sentence
`¬ Pi1True d`. -/
@[expose] def ArithDeductiveSystem.IsSigma1Complete (T : ArithDeductiveSystem) : Prop :=
  ∀ d : Pi1Form, ¬ Pi1True d → T.ProvesNotPi1 d

/-- In any sound `Σ₁`-complete deductive system, `T.ProvesNotPi1 d` coincides with `¬ Pi1True d`. -/
theorem ArithDeductiveSystem.provesNotPi1_iff_of_isSigma1Complete (T : ArithDeductiveSystem)
    (hComp : T.IsSigma1Complete) (d : Pi1Form) : T.ProvesNotPi1 d ↔ ¬ Pi1True d :=
  ⟨T.sound_notPi1 d, hComp d⟩

/-- If `T` proves the `c`-th `Π₁⁰` fiber `s.fiber c`, then `T` proves `s` (by `mp_sigma2` and
`exists_intro`). -/
theorem ArithDeductiveSystem.provesSigma2_of_provesPi1_fiber (T : ArithDeductiveSystem)
    {s : Sigma2Form} {c : ℕ} (h : T.ProvesPi1 (s.fiber c)) : T.ProvesSigma2 s :=
  T.mp_sigma2 (s.fiber c) s h (T.exists_intro s c)

/-- Contrapositive of `mp_pi2`: if `T` proves `φ → ¬ s` without proving `¬ s`, then `T` cannot
prove `φ`. -/
theorem ArithDeductiveSystem.not_provesPi1_of_provesPi1ImpPi2_not_provesPi2
    (T : ArithDeductiveSystem) {φ : Pi1Form} {s : Sigma2Form}
    (hImp : T.ProvesPi1ImpPi2 φ s) (hNot : ¬ T.ProvesPi2 s) : ¬ T.ProvesPi1 φ :=
  fun hφ => hNot (T.mp_pi2 φ s hφ hImp)

/-- A deductive system `T` is recursively enumerable (`IsRE`) when all six of its provability
relations are recursively enumerable (`Turing.MultiTapeTM.IsRE`) under `Universal.eDesc` and
`encSigma2Form`. -/
@[expose] def ArithDeductiveSystem.IsRE (T : ArithDeductiveSystem) : Prop :=
  Turing.MultiTapeTM.IsRE {d : Pi1Form | T.ProvesPi1 d} Universal.eDesc ∧
  Turing.MultiTapeTM.IsRE {d : Pi1Form | T.ProvesNotPi1 d} Universal.eDesc ∧
  Turing.MultiTapeTM.IsRE {s : Sigma2Form | T.ProvesSigma2 s} encSigma2Form ∧
  Turing.MultiTapeTM.IsRE {s : Sigma2Form | T.ProvesPi2 s} encSigma2Form ∧
  Turing.MultiTapeTM.IsRE {p : Pi1Form × Sigma2Form | T.ProvesPi1ImpSigma2 p.1 p.2}
    (encProd Universal.eDesc encSigma2Form) ∧
  Turing.MultiTapeTM.IsRE {p : Pi1Form × Sigma2Form | T.ProvesPi1ImpPi2 p.1 p.2}
    (encProd Universal.eDesc encSigma2Form)

/-- Single-premise `True(Π₁⁰)` extension of `T : ArithDeductiveSystem`: sets `ProvesPi1 := Pi1True`,
leaves `ProvesNotPi1` unchanged (`T.ProvesNotPi1`), and sets `ProvesSigma2` / `ProvesPi2` to
`Pi1TrueDetaches T.ProvesPi1ImpSigma2` / `Pi1TrueDetaches T.ProvesPi1ImpPi2`. -/
@[expose] def pi1TrueExtension (T : ArithDeductiveSystem) : ArithDeductiveSystem where
  ProvesPi1 d := Pi1True d
  ProvesNotPi1 d := T.ProvesNotPi1 d
  ProvesSigma2 := Pi1TrueDetaches T.ProvesPi1ImpSigma2
  ProvesPi2 := Pi1TrueDetaches T.ProvesPi1ImpPi2
  ProvesPi1ImpSigma2 ψ s :=
    T.ProvesPi1ImpSigma2 ψ s ∨ Pi1TrueDetaches T.ProvesPi1ImpSigma2 s
  ProvesPi1ImpPi2 ψ s :=
    T.ProvesPi1ImpPi2 ψ s ∨ Pi1TrueDetaches T.ProvesPi1ImpPi2 s
  sound_pi1 _ h := h
  sound_notPi1 := T.sound_notPi1
  sound_pi1ImpSigma2 ψ s h hψ := h.elim (fun h1 => T.sound_pi1ImpSigma2 ψ s h1 hψ)
    (fun ⟨φ, hφ, himp⟩ => T.sound_pi1ImpSigma2 φ s himp hφ)
  sound_pi1ImpPi2 ψ s h hψ := h.elim (fun h1 => T.sound_pi1ImpPi2 ψ s h1 hψ)
    (fun ⟨φ, hφ, himp⟩ => T.sound_pi1ImpPi2 φ s himp hφ)
  mp_sigma2 ψ _ hψ h := h.elim (fun h1 => ⟨ψ, hψ, h1⟩) id
  mp_pi2 ψ _ hψ h := h.elim (fun h1 => ⟨ψ, hψ, h1⟩) id
  exists_intro s c := Or.inl (T.exists_intro s c)
  weaken_sigma2 _ _ h := Or.inr h
  weaken_pi2 _ _ h := Or.inr h

/-- `pi1TrueExtension T` extends `T` on `Π₁⁰` theorems (by `sound_pi1`). -/
theorem ArithDeductiveSystem.provesPi1_in_pi1TrueExtension (T : ArithDeductiveSystem)
    {d : Pi1Form} (h : T.ProvesPi1 d) : (pi1TrueExtension T).ProvesPi1 d :=
  T.sound_pi1 d h

/-- `pi1TrueExtension T` extends `T` on `Σ₂⁰` theorems (by `weaken_sigma2`). -/
theorem ArithDeductiveSystem.provesSigma2_in_pi1TrueExtension (T : ArithDeductiveSystem)
    {s : Sigma2Form} (h : T.ProvesSigma2 s) : (pi1TrueExtension T).ProvesSigma2 s :=
  ⟨pi1NonEmptyTrue, pi1True_pi1NonEmptyTrue, T.weaken_sigma2 pi1NonEmptyTrue s h⟩

/-- `pi1TrueExtension T` extends `T` on `Π₂⁰` theorems (by `weaken_pi2`). -/
theorem ArithDeductiveSystem.provesPi2_in_pi1TrueExtension (T : ArithDeductiveSystem)
    {s : Sigma2Form} (h : T.ProvesPi2 s) : (pi1TrueExtension T).ProvesPi2 s :=
  ⟨pi1NonEmptyTrue, pi1True_pi1NonEmptyTrue, T.weaken_pi2 pi1NonEmptyTrue s h⟩

/-! ### Unconditional r.e. incompleteness for `Π₁⁰`, `Σ₂⁰`, and `T + True(Π₁⁰)` on `Π₂⁰` -/

private def selfHardwire (w : List Bool) : Universal.Desc :=
  Universal.hardwire (Universal.decodeDesc w) (delimit w)

private theorem computableInPolyTime_selfHardwire :
    ComputableInPolyTime selfHardwire encBits Universal.eDesc := by
  have _ := Universal.descDecoder.computableInPolyTime
  polytime [selfHardwire]

private def ladnerDecode {α : Type} {enc : α ↪ List Bool} (dec : Decoder enc) (m : ℕ) : α × ℕ :=
  let u := Ladner.word m
  (dec.decode (undelimit u), (dropDelimited u).length)

@[local simp]
private theorem ladnerDecode_index {α : Type} {enc : α ↪ List Bool} (dec : Decoder enc)
    (a : α) (t : ℕ) :
    ladnerDecode dec (Ladner.index (encProd enc encUnary (a, t))) = (a, t) := by
  simp [ladnerDecode, Ladner.word_index, encProd_apply, encUnary_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, dec.decode_enc]

private theorem computableInPolyTime_ladnerDecode {α : Type} {enc : α ↪ List Bool}
    (dec : Decoder enc) :
    ComputableInPolyTime (ladnerDecode dec) encUnary (encProd enc encUnary) := by
  have _ := Ladner.computableInPolyTime_word
  have _ := dec.computableInPolyTime
  polytime [ladnerDecode]

private def pi1CheckStep (d : Pi1Form) (m : ℕ) : Bool :=
  let p := ladnerDecode Decoder.nat m
  !(Universal.runBool d (encNat p.1) p.2 == some false)

private theorem pi1True_iff_forall_pi1CheckStep (d : Pi1Form) :
    Pi1True d ↔ ∀ m : ℕ, pi1CheckStep d m = true :=
  ⟨fun htrue m => by
      simp only [pi1CheckStep, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      exact htrue _ _,
   fun hall n t => by
      simpa only [pi1CheckStep, ladnerDecode_index Decoder.nat,
        Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] using
        hall (Ladner.index (encProd encNat encUnary (n, t)))⟩

private theorem computableInPolyTime_pi1CheckStep :
    ComputableInPolyTime (fun q : Pi1Form × ℕ => pi1CheckStep q.1 q.2)
      (encProd Universal.eDesc encUnary) encBool := by
  have _ := computableInPolyTime_ladnerDecode Decoder.nat
  have _ : ComputableInPolyTime
      (fun q : Pi1Form × ℕ => encNat (ladnerDecode Decoder.nat q.2).1)
      (encProd Universal.eDesc encUnary) encBits := encoding_comp (by polytime)
  exact bool_not.comp (ComputableInPolyTime.beq (by polytime) (.const (some false)))

private theorem isComputable_bitsNatPair_to_unary :
    IsComputable (id : List Bool × (ℕ × ℕ) → List Bool × (ℕ × ℕ))
      (encProd encBits (encProd encNat encNat))
      (encProd encBits (encProd encUnary encUnary)) := by
  have h := isComputable_prodMap (isComputable_id encBits) isComputable_natPair_to_unary
  rwa [show Prod.map (id : List Bool → List Bool) (id : ℕ × ℕ → ℕ × ℕ) = id from
    funext fun ⟨_, ⟨_, _⟩⟩ => rfl] at h

/-- The set of true `Π₁⁰` sentences `{d : Pi1Form | Pi1True d}` is not recursively enumerable
(`¬ IsRE`), proved by direct self-application diagonalization via `Universal.hardwire`. -/
theorem not_isRE_pi1True : ¬ IsRE {d : Pi1Form | Pi1True d} Universal.eDesc := by
  intro hRE
  obtain ⟨d_R, hd_R⟩ := exists_desc_of_isRE hRE
  let diagCheck : List Bool × ℕ → Bool := fun q =>
    !(Universal.runWord d_R (Universal.eDesc (selfHardwire q.1)) q.2).isSome
  have hcomp : IsComputable diagCheck (encProd encBits encNat) encBool := by
    have htoU := isComputable_prodMap (isComputable_id encBits) isComputable_natToUnary
    have _ : ComputableInPolyTime (fun q : List Bool × ℕ => Universal.eDesc (selfHardwire q.1))
        (encProd encBits encUnary) encBits :=
      encoding_comp (computableInPolyTime_selfHardwire.comp (fst encBits encUnary))
    have h := (by polytime [diagCheck] : ComputableInPolyTime diagCheck
      (encProd encBits encUnary) encBool).isComputable.comp htoU
    rwa [show diagCheck ∘ Prod.map id (fun n => n) = diagCheck from funext fun ⟨_, _⟩ => rfl] at h
  obtain ⟨d_diag, hsound, hcompD⟩ := hcomp.exists_runBool
  let w₀ : List Bool := Universal.eDesc d_diag
  let dStar : Pi1Form := Universal.hardwire d_diag (delimit w₀)
  have hfix : Pi1True dStar ↔ ¬ Pi1True dStar :=
    (ComputesBool.hardwire ⟨hsound, hcompD⟩ w₀).pi1True_iff.trans <|
      (by simp only [diagCheck, selfHardwire, w₀, Universal.decodeDesc_eDesc, dStar,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ← not_exists] :
        (∀ u : ℕ, diagCheck (w₀, u) = true) ↔
          ¬ ∃ u : ℕ, (Universal.runWord d_R (Universal.eDesc dStar) u).isSome = true).trans
        (not_congr (hd_R dStar)).symm
  exact (fun h => hfix.mp h h) (hfix.mpr fun h => hfix.mp h h)

/-- The set of true uniform `Σ₂⁰` sentences `{s : Sigma2Form | s.Holds}` is not recursively
enumerable (`¬ IsRE`), proved by reducing `Pi1True` into `Sigma2Form.Holds` via
`Universal.hardwire`. -/
theorem not_isRE_sigma2Holds : ¬ IsRE {s : Sigma2Form | s.Holds} encSigma2Form := by
  intro hRE
  let embedCheck : List Bool × (ℕ × ℕ) → Bool := fun q =>
    pi1CheckStep (Universal.decodeDesc q.1) q.2.2
  have hcomp : IsComputable embedCheck (encProd encBits (encProd encNat encNat)) encBool := by
    have _ := Universal.descDecoder.computableInPolyTime
    have _ := computableInPolyTime_pi1CheckStep
    simpa only [Function.comp_id] using
      (by polytime [embedCheck] : ComputableInPolyTime embedCheck
        (encProd encBits (encProd encUnary encUnary)) encBool).isComputable.comp
        isComputable_bitsNatPair_to_unary
  obtain ⟨d_emb, hsound, hcompE⟩ := hcomp.exists_runBool
  let embed : Pi1Form → Sigma2Form := fun d =>
    ⟨Universal.hardwire d_emb (delimit (Universal.eDesc d))⟩
  have hembed_poly : ComputableInPolyTime embed Universal.eDesc encSigma2Form := by
    have _ : ComputableInPolyTime Universal.eDesc Universal.eDesc encBits := encoding_comp id'
    polytime [embed]
  have hEq : {d : Pi1Form | Pi1True d} = {d : Pi1Form | embed d ∈ {s : Sigma2Form | s.Holds}} := by
    ext d
    have hfib (c : ℕ) : (embed d).FiberTrue c ↔ Pi1True d :=
      ((ComputesBool.hardwire ⟨hsound, hcompE⟩ (Universal.eDesc d)).fiberTrue_iff c).trans <|
        by simpa only [embedCheck, Universal.decodeDesc_eDesc] using
          (pi1True_iff_forall_pi1CheckStep d).symm
    exact ⟨fun h => ⟨0, (hfib 0).mpr h⟩, fun ⟨c, hc⟩ => (hfib c).mp hc⟩
  exact not_isRE_pi1True (hEq ▸ isRE_preimage_of_computableInPolyTime hembed_poly hRE)

private def diagSelfCheck (d_R : Universal.Desc) : List Bool × (ℕ × ℕ) → Bool := fun q =>
  let p := ladnerDecode Universal.descDecoder q.2.1
  (Universal.runWord d_R (encProd Universal.eDesc encSigma2Form (p.1, ⟨selfHardwire q.1⟩))
    p.2).isSome && pi1CheckStep p.1 q.2.2

private theorem isComputable_diagSelfCheck (d_R : Universal.Desc) :
    IsComputable (diagSelfCheck d_R) (encProd encBits (encProd encNat encNat)) encBool := by
  let encU := encProd encBits (encProd encUnary encUnary)
  have _ := computableInPolyTime_selfHardwire
  have _ := computableInPolyTime_ladnerDecode Universal.descDecoder
  have _ := computableInPolyTime_pi1CheckStep
  have _ : ComputableInPolyTime
      (fun q : List Bool × (ℕ × ℕ) => encProd Universal.eDesc encSigma2Form
        ((ladnerDecode Universal.descDecoder q.2.1).1, ⟨selfHardwire q.1⟩)) encU encBits :=
    encoding_comp (by polytime)
  simpa only [Function.comp_id] using
    (by polytime [diagSelfCheck] : ComputableInPolyTime (diagSelfCheck d_R) encU encBool
      ).isComputable.comp isComputable_bitsNatPair_to_unary

/-- **Gödel/Post `Π₂⁰` incompleteness of `T + True(Π₁⁰)` for every sound r.e. relation**: for ANY
recursively enumerable `Π₁⁰`-conditional `Π₂⁰` provability relation `ProvesPi1ImpPi2` that is sound
(`∀ φ s, ProvesPi1ImpPi2 φ s → Pi1True φ → Pi2NegHolds s`), single-premise `True(Π₁⁰)` detachment
`Pi1TrueDetaches ProvesPi1ImpPi2` strictly fails to collapse to semantic truth `Pi2NegHolds`: there
exists a true `Π₂⁰` sentence `S` (`Pi2NegHolds S`) unprovable under `Pi1TrueDetaches`. -/
theorem exists_pi2NegHolds_not_pi1TrueDetaches_of_isRE
    {ProvesPi1ImpPi2 : Pi1Form → Sigma2Form → Prop}
    (hRE : IsRE {p : Pi1Form × Sigma2Form | ProvesPi1ImpPi2 p.1 p.2}
      (encProd Universal.eDesc encSigma2Form))
    (hSound : ∀ φ s, ProvesPi1ImpPi2 φ s → Pi1True φ → Pi2NegHolds s) :
    ∃ S : Sigma2Form, Pi2NegHolds S ∧ ¬ Pi1TrueDetaches ProvesPi1ImpPi2 S := by
  obtain ⟨d_R, hd_R⟩ := exists_desc_of_isRE hRE
  obtain ⟨d_diag, hsound, hcompD⟩ := (isComputable_diagSelfCheck d_R).exists_runBool
  let w₀ : List Bool := Universal.eDesc d_diag
  let S : Sigma2Form := ⟨Universal.hardwire d_diag (delimit w₀)⟩
  have hfib : ∀ c : ℕ, S.FiberTrue c ↔ ∀ m : ℕ, diagSelfCheck d_R (w₀, (c, m)) = true :=
    (ComputesBool.hardwire ⟨hsound, hcompD⟩ w₀).fiberTrue_iff
  have hfix : S.Holds ↔ Pi1TrueDetaches ProvesPi1ImpPi2 S := by
    refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨φ, hφ, hR⟩ => ?_⟩
    · have hall := (hfib c).mp hc
      simp only [diagSelfCheck, selfHardwire, w₀, Universal.decodeDesc_eDesc,
        Bool.and_eq_true] at hall
      let p := ladnerDecode Universal.descDecoder c
      exact ⟨p.1, (pi1True_iff_forall_pi1CheckStep p.1).mpr fun m => (hall m).2,
        (hd_R (p.1, S)).mpr ⟨p.2, (hall 0).1⟩⟩
    · obtain ⟨u, hu⟩ := (hd_R (φ, S)).mp hR
      refine ⟨Ladner.index (encProd Universal.eDesc encUnary (φ, u)), (hfib _).mpr fun m => ?_⟩
      simp only [diagSelfCheck, selfHardwire, w₀, Universal.decodeDesc_eDesc,
        ladnerDecode_index Universal.descDecoder, Bool.and_eq_true]
      exact ⟨hu, (pi1True_iff_forall_pi1CheckStep φ).mp hφ m⟩
  have hUnprov : ¬ Pi1TrueDetaches ProvesPi1ImpPi2 S := fun hDet =>
    let ⟨φ, hφ, hR⟩ := hDet
    let ⟨c, hc⟩ := hfix.mpr hDet
    hSound φ S hR hφ c hc
  exact ⟨S, fun c hc => hUnprov (hfix.mp ⟨c, hc⟩), hUnprov⟩

/-- Every sound recursively enumerable `ArithDeductiveSystem` fails to prove some true uniform
`Σ₂⁰` sentence `S` (`S.Holds`) that becomes provable in `pi1TrueExtension T`. -/
theorem ArithDeductiveSystem.exists_unprovable_true_Sigma2_of_isRE (T : ArithDeductiveSystem)
    (hRE : T.IsRE) :
    ∃ S : Sigma2Form, S.Holds ∧ ¬ T.ProvesSigma2 S ∧ (pi1TrueExtension T).ProvesSigma2 S := by
  rcases hRE with ⟨_, _, hSigma2, _, _, _⟩
  by_contra h
  push Not at h
  have hEq : {s : Sigma2Form | s.Holds} = {s : Sigma2Form | T.ProvesSigma2 s} := by
    ext s
    refine ⟨fun hs => ?_, T.sound_sigma2 s⟩
    by_contra hnot
    exact h s hs hnot ((pi1TrueDetaches_iff_holds T.sound_pi1ImpSigma2 T.exists_intro s).mpr hs)
  exact not_isRE_sigma2Holds (hEq ▸ hSigma2)

/-- For every sound recursively enumerable `ArithDeductiveSystem`, `(pi1TrueExtension T).ProvesPi2`
strictly fails to collapse to semantic truth `Pi2NegHolds`. -/
theorem ArithDeductiveSystem.exists_unprovable_true_Pi2_of_isRE
    (T : ArithDeductiveSystem) (hRE : T.IsRE) :
    ∃ S : Sigma2Form, Pi2NegHolds S ∧ ¬ (pi1TrueExtension T).ProvesPi2 S := by
  rcases hRE with ⟨_, _, _, _, _, hImpPi2⟩
  exact exists_pi2NegHolds_not_pi1TrueDetaches_of_isRE hImpPi2 T.sound_pi1ImpPi2

/-! ### Nontrivial sound `Σ₁`-complete r.e. deductive system constructor (`reArithSystem`) -/

/-- **Recursively enumerable sound `Σ₁`-complete deductive system constructor**: given ANY sound
collection of `Π₁⁰ → Π₂⁰` bridge axioms `Ax : Pi1Form → Sigma2Form → Prop`, builds a sound
`ArithDeductiveSystem` with syntactic `Π₁⁰`/`Σ₂⁰` proof rule `noFalseEmit`, 1-step syntactic `Π₂⁰`
proof rule `emitsFalseStep1`, full `Σ₁`-completeness via `¬ Pi1True`, computable fiber
introduction via `Sigma2Form.fiber`, and modus ponens closure over `Ax`. Whenever `Ax` is `IsRE`,
all six provability relations are `IsRE` (`reArithSystem_isRE`). -/
@[expose] def reArithSystem (Ax : Pi1Form → Sigma2Form → Prop)
    (hSound : ∀ φ s, Ax φ s → Pi1True φ → Pi2NegHolds s) : ArithDeductiveSystem where
  ProvesPi1 d := noFalseEmit d = true
  ProvesNotPi1 d := ¬ Pi1True d
  ProvesSigma2 s := noFalseEmit s.desc = true
  ProvesPi2 s := emitsFalseStep1 s.desc = true ∨ ∃ φ : Pi1Form, noFalseEmit φ = true ∧ Ax φ s
  ProvesPi1ImpSigma2 φ s := (∃ c : ℕ, φ = s.fiber c) ∨ noFalseEmit s.desc = true
  ProvesPi1ImpPi2 φ s :=
    Ax φ s ∨ (emitsFalseStep1 s.desc = true ∨ ∃ ψ : Pi1Form, noFalseEmit ψ = true ∧ Ax ψ s)
  sound_pi1 _ h := pi1True_of_noFalseEmit h
  sound_notPi1 _ h := h
  sound_pi1ImpSigma2 _ s h hφ := by
    rcases h with ⟨c, rfl⟩ | hnf
    · exact ⟨c, (s.pi1True_fiber_iff c).mp hφ⟩
    · exact ⟨0, (s.pi1True_fiber_iff 0).mp
        (pi1True_of_noFalseEmit (by simp [Sigma2Form.fiber, hnf]))⟩
  sound_pi1ImpPi2 φ s h hφ := by
    rcases h with hAx | h1 | ⟨ψ, hψ, hAx⟩
    · exact hSound φ s hAx hφ
    · exact pi2NegHolds_of_emitsFalseStep1 h1
    · exact hSound ψ s hAx (pi1True_of_noFalseEmit hψ)
  mp_sigma2 _ s hφ h := by
    rcases h with ⟨c, rfl⟩ | hnf
    · simpa [Sigma2Form.fiber] using hφ
    · exact hnf
  mp_pi2 φ s hφ h := h.elim (fun hAx => Or.inr ⟨φ, hφ, hAx⟩) id
  exists_intro _ c := Or.inl ⟨c, rfl⟩
  weaken_sigma2 _ _ h := Or.inr h
  weaken_pi2 _ _ h := Or.inr h

/-- `reArithSystem Ax hSound` is always `Σ₁`-complete. -/
theorem reArithSystem_isSigma1Complete (Ax : Pi1Form → Sigma2Form → Prop)
    (hSound : ∀ φ s, Ax φ s → Pi1True φ → Pi2NegHolds s) :
    (reArithSystem Ax hSound).IsSigma1Complete :=
  fun _ h => h

/-- Exact characterization of `Π₂⁰` provability in `pi1TrueExtension (reArithSystem Ax hSound)`:
a `Π₂⁰` sentence `¬ s` is proved iff `emitsFalseStep1 s.desc = true` or `Pi1TrueDetaches Ax s`. -/
theorem pi1TrueExtension_reArithSystem_provesPi2_iff (Ax : Pi1Form → Sigma2Form → Prop)
    (hSound : ∀ φ s, Ax φ s → Pi1True φ → Pi2NegHolds s) (s : Sigma2Form) :
    (pi1TrueExtension (reArithSystem Ax hSound)).ProvesPi2 s ↔
      emitsFalseStep1 s.desc = true ∨ Pi1TrueDetaches Ax s := by
  constructor
  · rintro ⟨φ, hφ, hAx | h1 | ⟨ψ, hψ, hAx⟩⟩
    · exact Or.inr ⟨φ, hφ, hAx⟩
    · exact Or.inl h1
    · exact Or.inr ⟨ψ, pi1True_of_noFalseEmit hψ, hAx⟩
  · rintro (h1 | ⟨φ, hφ, hAx⟩)
    · exact ⟨pi1NonEmptyTrue, pi1True_pi1NonEmptyTrue, Or.inr (Or.inl h1)⟩
    · exact ⟨φ, hφ, Or.inl hAx⟩

private theorem isRE_exists_noFalseEmit_ax {Ax : Pi1Form → Sigma2Form → Prop}
    (hAxRE : IsRE {p : Pi1Form × Sigma2Form | Ax p.1 p.2} (encProd Universal.eDesc encSigma2Form)) :
    IsRE {s : Sigma2Form | ∃ φ : Pi1Form, noFalseEmit φ = true ∧ Ax φ s} encSigma2Form := by
  obtain ⟨d_Ax, hd_Ax⟩ := exists_desc_of_isRE hAxRE
  let P : Sigma2Form → ℕ → Bool := fun s m =>
    let p := ladnerDecode Universal.descDecoder m
    noFalseEmit p.1 &&
      (Universal.runWord d_Ax (encProd Universal.eDesc encSigma2Form (p.1, s)) p.2).isSome
  have hP : ComputableInPolyTime (fun q : Sigma2Form × ℕ => P q.1 q.2)
      (encProd encSigma2Form encUnary) encBool := by
    have _ := computableInPolyTime_ladnerDecode Universal.descDecoder
    have _ := computableInPolyTime_noFalseEmit
    have _ : ComputableInPolyTime
        (fun q : Sigma2Form × ℕ => encProd Universal.eDesc encSigma2Form
          ((ladnerDecode Universal.descDecoder q.2).1, q.1))
        (encProd encSigma2Form encUnary) encBits := encoding_comp (by polytime)
    polytime [P]
  have hEq : {s : Sigma2Form | ∃ φ : Pi1Form, noFalseEmit φ = true ∧ Ax φ s} =
      {s : Sigma2Form | ∃ m : ℕ, P s m = true} := by
    ext s
    simp only [Set.mem_ofPred_eq, P, Bool.and_eq_true]
    exact ⟨fun ⟨φ, hnf, hAx⟩ =>
        let ⟨t, ht⟩ := (hd_Ax (φ, s)).mp hAx
        ⟨Ladner.index (encProd Universal.eDesc encUnary (φ, t)), by
          simpa only [ladnerDecode_index Universal.descDecoder] using ⟨hnf, ht⟩⟩,
      fun ⟨m, hnf, hrun⟩ =>
        ⟨(ladnerDecode Universal.descDecoder m).1, hnf, (hd_Ax (_, s)).mpr ⟨_, hrun⟩⟩⟩
  exact hEq ▸ isRE_setOf_exists hP

private theorem isRE_fiber_graph :
    IsRE {p : Pi1Form × Sigma2Form | ∃ c : ℕ, p.1 = p.2.fiber c}
      (encProd Universal.eDesc encSigma2Form) := by
  let encPair := encProd Universal.eDesc encSigma2Form
  have _ := computableInPolyTime_fiber
  have _ : ComputableInPolyTime (fun q : (Pi1Form × Sigma2Form) × ℕ => Universal.eDesc q.1.1)
      (encProd encPair encUnary) encBits := encoding_comp (by polytime)
  have _ : ComputableInPolyTime
      (fun q : (Pi1Form × Sigma2Form) × ℕ => Universal.eDesc (q.1.2.fiber q.2))
      (encProd encPair encUnary) encBits := encoding_comp (by polytime)
  have hEq : {p : Pi1Form × Sigma2Form | ∃ c : ℕ, p.1 = p.2.fiber c} =
      {p : Pi1Form × Sigma2Form | ∃ c : ℕ,
        decide (Universal.eDesc p.1 = Universal.eDesc (p.2.fiber c)) = true} := by
    ext ⟨φ, s⟩
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Universal.eDesc.injective.eq_iff]
  exact hEq ▸ isRE_setOf_exists (by polytime : ComputableInPolyTime
    (fun q : (Pi1Form × Sigma2Form) × ℕ =>
      decide (Universal.eDesc q.1.1 = Universal.eDesc (q.1.2.fiber q.2)))
    (encProd encPair encUnary) encBool)

/-- Whenever the bridge axiom set `Ax` is recursively enumerable (`IsRE`), `reArithSystem Ax hSound`
is recursively enumerable across all six provability relations (`ArithDeductiveSystem.IsRE`). -/
theorem reArithSystem_isRE {Ax : Pi1Form → Sigma2Form → Prop}
    (hSound : ∀ φ s, Ax φ s → Pi1True φ → Pi2NegHolds s)
    (hAxRE : IsRE {p : Pi1Form × Sigma2Form | Ax p.1 p.2} (encProd Universal.eDesc encSigma2Form)) :
    (reArithSystem Ax hSound).IsRE := by
  have _ := computableInPolyTime_noFalseEmit
  have _ := computableInPolyTime_emitsFalseStep1
  have hSigma2 : IsRE {s : Sigma2Form | noFalseEmit s.desc = true} encSigma2Form :=
    isRE_of_computableInPolyTime_decider (by polytime)
  have hPi2 : IsRE {s : Sigma2Form | (reArithSystem Ax hSound).ProvesPi2 s} encSigma2Form :=
    isRE_union (isRE_of_computableInPolyTime_decider (by polytime))
      (isRE_exists_noFalseEmit_ax hAxRE)
  exact ⟨isRE_of_computableInPolyTime_decider computableInPolyTime_noFalseEmit,
    isRE_not_pi1True, hSigma2, hPi2,
    isRE_union isRE_fiber_graph (isRE_preimage_of_computableInPolyTime (by polytime) hSigma2),
    isRE_union hAxRE (isRE_preimage_of_computableInPolyTime (by polytime) hPi2)⟩

private theorem isRE_singleTarget_schema {f : ℕ → Pi1Form}
    (hf : ComputableInPolyTime f encNat Universal.eDesc) (s₀ : Sigma2Form) :
    IsRE {p : Pi1Form × Sigma2Form | p.2 = s₀ ∧ ∃ M : ℕ, p.1 = f M}
      (encProd Universal.eDesc encSigma2Form) := by
  let encPair := encProd Universal.eDesc encSigma2Form
  have _ : ComputableInPolyTime (fun q : (Pi1Form × Sigma2Form) × ℕ => encSigma2Form q.1.2)
      (encProd encPair encUnary) encBits := encoding_comp (by polytime)
  have _ : ComputableInPolyTime (fun q : (Pi1Form × Sigma2Form) × ℕ => Universal.eDesc q.1.1)
      (encProd encPair encUnary) encBits := encoding_comp (by polytime)
  have _ : ComputableInPolyTime (fun q : (Pi1Form × Sigma2Form) × ℕ => Universal.eDesc (f q.2))
      (encProd encPair encUnary) encBits := encoding_comp (by polytime)
  have hEq : {p : Pi1Form × Sigma2Form | p.2 = s₀ ∧ ∃ M : ℕ, p.1 = f M} =
      {p : Pi1Form × Sigma2Form | ∃ M : ℕ,
        (decide (encSigma2Form p.2 = encSigma2Form s₀) &&
          decide (Universal.eDesc p.1 = Universal.eDesc (f M))) = true} := by
    ext ⟨φ, s⟩
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
      encSigma2Form.injective.eq_iff, Universal.eDesc.injective.eq_iff, exists_and_left]
  exact hEq ▸ isRE_setOf_exists (by polytime : ComputableInPolyTime
    (fun q : (Pi1Form × Sigma2Form) × ℕ =>
      decide (encSigma2Form q.1.2 = encSigma2Form s₀) &&
        decide (Universal.eDesc q.1.1 = Universal.eDesc (f q.2)))
    (encProd encPair encUnary) encBool)

/-- Concrete r.e. `SAT` interval-hardness bridge axiom schema for `H : TotalGrowthDesc`:
`{(satBlockHardPi1 H.desc H.total M, levinSatForm) | M : ℕ}`. -/
@[expose] def satBlockBridgeAx (H : TotalGrowthDesc) : Pi1Form → Sigma2Form → Prop :=
  fun φ s => s = levinSatForm ∧ ∃ M : ℕ, φ = satBlockHardPi1 H.desc H.total M

/-- Soundness of `satBlockBridgeAx H`. -/
theorem satBlockBridgeAx_sound (H : TotalGrowthDesc) (φ : Pi1Form) (s : Sigma2Form)
    (hAx : satBlockBridgeAx H φ s) (hφ : Pi1True φ) : Pi2NegHolds s := by
  obtain ⟨rfl, M, rfl⟩ := hAx
  exact pi2NegHolds_levinSatForm_of_pi1True_satBlockHard H.desc H.total M hφ

/-- `satBlockBridgeAx H` is recursively enumerable (`IsRE`) under
`encProd Universal.eDesc encSigma2Form`. -/
theorem isRE_satBlockBridgeAx (H : TotalGrowthDesc) :
    IsRE {p : Pi1Form × Sigma2Form | satBlockBridgeAx H p.1 p.2}
      (encProd Universal.eDesc encSigma2Form) :=
  isRE_singleTarget_schema (computableInPolyTime_satBlockHardPi1 H.desc H.total) levinSatForm

/-- `reArithSystem (satBlockBridgeAx H) (satBlockBridgeAx_sound H)` satisfies
`ProvesSatBlockImpliesHard`. -/
theorem reArithSystem_satBlockBridgeAx_provesSatBlockImpliesHard (H : TotalGrowthDesc) :
    ProvesSatBlockImpliesHard
      (reArithSystem (satBlockBridgeAx H) (satBlockBridgeAx_sound H)).ProvesPi1ImpPi2 H :=
  fun M => Or.inl ⟨rfl, M, rfl⟩

/-- Concrete r.e. circuit interval-hardness bridge axiom schema for `H : TotalGrowthDesc` and a
decidable language `L`:
`{(circuitBlockHardPi1 H.desc H.total L hDec M, circuitEasyForm L hDec) | M : ℕ}`. -/
@[expose] def circuitBlockBridgeAx (H : TotalGrowthDesc) (L : Language Bool)
    (hDec : IsDecidable L encBits) : Pi1Form → Sigma2Form → Prop :=
  fun φ s => s = circuitEasyForm L hDec ∧ ∃ M : ℕ, φ = circuitBlockHardPi1 H.desc H.total L hDec M

/-- Soundness of `circuitBlockBridgeAx H L hDec`. -/
theorem circuitBlockBridgeAx_sound (H : TotalGrowthDesc) (L : Language Bool)
    (hDec : IsDecidable L encBits) (φ : Pi1Form) (s : Sigma2Form)
    (hAx : circuitBlockBridgeAx H L hDec φ s) (hφ : Pi1True φ) : Pi2NegHolds s := by
  obtain ⟨rfl, M, rfl⟩ := hAx
  exact pi2NegHolds_circuitEasyForm_of_pi1True_circuitBlockHard H.desc H.total L hDec M hφ

/-- `circuitBlockBridgeAx H L hDec` is recursively enumerable (`IsRE`) under
`encProd Universal.eDesc encSigma2Form`. -/
theorem isRE_circuitBlockBridgeAx (H : TotalGrowthDesc) (L : Language Bool)
    (hDec : IsDecidable L encBits) :
    IsRE {p : Pi1Form × Sigma2Form | circuitBlockBridgeAx H L hDec p.1 p.2}
      (encProd Universal.eDesc encSigma2Form) :=
  isRE_singleTarget_schema
    (computableInPolyTime_circuitBlockHardPi1 H.desc H.total L hDec)
    (circuitEasyForm L hDec)

/-- `reArithSystem (circuitBlockBridgeAx H L hDec) (circuitBlockBridgeAx_sound H L hDec)` satisfies
`ProvesCircuitBlockImpliesHard`. -/
theorem reArithSystem_circuitBlockBridgeAx_provesCircuitBlockImpliesHard (H : TotalGrowthDesc)
    (L : Language Bool) (hDec : IsDecidable L encBits) :
    ProvesCircuitBlockImpliesHard
      (reArithSystem (circuitBlockBridgeAx H L hDec)
        (circuitBlockBridgeAx_sound H L hDec)).ProvesPi1ImpPi2 H L hDec :=
  fun M => Or.inl ⟨rfl, M, rfl⟩

/-! ### Nontrivial r.e. witness on `ArithDeductiveSystem` -/

private def pi1UnreachableFalse : Pi1Form :=
  { tapes := 0, q₀ := 0, table :=
      [ (⟨0, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit true), none⟩),
        (⟨1, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit false), none⟩) ] }

private theorem pi1True_pi1UnreachableFalse : Pi1True pi1UnreachableFalse := fun n t => by
  cases hbits : (encNat n).map Universal.eBit with
  | nil =>
    exact Universal.runBool_ne_some_of_stepOut_halt (c := ⟨none, 1, []⟩)
      (out := [Universal.eBit true])
      (by rw [hbits]; simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
        Universal.Act.apply, Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
        pi1UnreachableFalse]) rfl (by simp [Universal.eBit]) t
  | cons hd tl =>
    exact Universal.runBool_ne_some_of_stepOut_halt (c := ⟨none, 1, []⟩) (out := [])
      (by rw [hbits]; simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
        Universal.inputSymbol, pi1UnreachableFalse]) rfl (by simp) t

private def pi2DelayedFalseDesc : Universal.Desc :=
  let s1 : Universal.Act := ⟨SignType.zero, [], none, some 1⟩
  let sf : Universal.Act := ⟨SignType.zero, [], some (Universal.eBit false), none⟩
  { tapes := 0, q₀ := 0, table :=
      [ (⟨0, none, []⟩, s1), (⟨0, some (Universal.eBit false), []⟩, s1),
        (⟨0, some (Universal.eBit true), []⟩, s1), (⟨1, none, []⟩, sf),
        (⟨1, some (Universal.eBit false), []⟩, sf), (⟨1, some (Universal.eBit true), []⟩, sf) ] }

private theorem runBool_pi2DelayedFalseDesc_two (w : List Bool) :
    Universal.runBool pi2DelayedFalseDesc w 2 = some false :=
  Universal.runBool_eq_some_iff.mpr <| by
    rcases w with _ | ⟨_ | _, _⟩ <;>
      simp [Universal.universal, Universal.simulate, Function.iterate_succ_apply,
        Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key, Universal.Act.apply,
        Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
        pi2DelayedFalseDesc, Universal.eBit]

/-- Nontrivial r.e. witness on `ArithDeductiveSystem`: there exists a sound, recursively enumerable
(`IsRE`), `Σ₁`-complete `T : ArithDeductiveSystem` that proves non-empty-table `Π₁⁰` and `Σ₂⁰`
sentences, proves a nontrivial `Π₁⁰ → Π₂⁰` implication strictly separating `T.ProvesPi2` from
`(pi1TrueExtension T).ProvesPi2`, leaves a true `Σ₂⁰` sentence unproved in `T` (yet proved in
`pi1TrueExtension T`), and leaves a true `Π₂⁰` sentence unproved even in `pi1TrueExtension T`
(so `(pi1TrueExtension T).ProvesPi2` strictly fails to collapse to `Pi2NegHolds`). -/
theorem exists_sigma1Complete_unprovable_true_Sigma2 :
    ∃ T : ArithDeductiveSystem,
      T.IsRE ∧
      T.IsSigma1Complete ∧
      (∃ d : Pi1Form, d.table ≠ [] ∧ T.ProvesPi1 d) ∧
      (∃ s : Sigma2Form, s.desc.table ≠ [] ∧ T.ProvesSigma2 s) ∧
      (∃ φ s, T.ProvesPi1ImpPi2 φ s ∧ Pi1True φ ∧ ¬ T.ProvesPi2 s ∧
        (pi1TrueExtension T).ProvesPi2 s) ∧
      (∃ S : Sigma2Form, S.Holds ∧ ¬ T.ProvesSigma2 S ∧
        (pi1TrueExtension T).ProvesSigma2 S) ∧
      (∃ S : Sigma2Form, Pi2NegHolds S ∧ ¬ (pi1TrueExtension T).ProvesPi2 S) := by
  let S₂ : Sigma2Form := ⟨pi2DelayedFalseDesc⟩
  let Ax : Pi1Form → Sigma2Form → Prop := fun φ s => s = S₂ ∧ ∃ _ : ℕ, φ = pi1UnreachableFalse
  have hSound : ∀ φ s, Ax φ s → Pi1True φ → Pi2NegHolds s := by
    rintro _ _ ⟨rfl, _, rfl⟩ _ _ hc
    exact hc 0 2 (runBool_pi2DelayedFalseDesc_two _)
  let T := reArithSystem Ax hSound
  have hRE : T.IsRE := reArithSystem_isRE hSound
    (isRE_singleTarget_schema (.const pi1UnreachableFalse) S₂)
  have hnf_true : noFalseEmit pi1NonEmptyTrue = true := by decide
  have hNotPi2 : ¬ T.ProvesPi2 S₂ := by
    rintro (h1 | ⟨φ, hnf, -, _, rfl⟩)
    · exact absurd h1 (by decide)
    · exact absurd hnf (by decide)
  exact ⟨T, hRE, reArithSystem_isSigma1Complete Ax hSound,
    ⟨pi1NonEmptyTrue, by simp [pi1NonEmptyTrue], hnf_true⟩,
    ⟨⟨pi1NonEmptyTrue⟩, by simp [pi1NonEmptyTrue], hnf_true⟩,
    ⟨pi1UnreachableFalse, S₂, Or.inl ⟨rfl, 0, rfl⟩, pi1True_pi1UnreachableFalse, hNotPi2,
      ⟨pi1UnreachableFalse, pi1True_pi1UnreachableFalse, Or.inl ⟨rfl, 0, rfl⟩⟩⟩,
    T.exists_unprovable_true_Sigma2_of_isRE hRE,
    T.exists_unprovable_true_Pi2_of_isRE hRE⟩

end Cslib.Complexity.Independence
