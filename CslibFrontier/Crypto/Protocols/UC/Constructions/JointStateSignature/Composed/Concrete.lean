/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Converse
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerComparison
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete UC security and separations for `jucSigPlainProtocol`

Library infrastructure and concrete UC theorems (original formalization in this library's word-port
UC model, not cited ITM-UC theorems) establishing corrupted-signer security, child EUF-CMA
call-budgeted and reply-cut reductions, non-necessity of untagged `EUFCMA` against honest
verifiers, and parameterized UC separations for the plain-model composed joint-state signature
protocol `jucSigPlainProtocol m S = UC.compose (jucSigHybrid m) (sigProtocol S)` against
`fsig.multiSession (Fin m)`.

The per-session tagged EUF-CMA converse (`tagForger`, `jucPlainForgerEnv`,
`eufCmaOnTagged_of_jucSigPlain_emulatesOn`) lives in
`CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Converse`
(re-exported publicly here).

**Scope and model boundaries.** All results target fixed `m ≥ 1` (`[NeZero m]` for word ports and
emulation/PPT theorems), two parties `{0, 1}` (signer `0`, verifier `1`), static corruption,
pull-based execution (#8377), profile-restricted uniform strict-PPT word-port UC (#5293, #6043),
and local lowered-step simulator certificates. On corrupted-signer executions (`0 ∈ C`), the
protocol inherits the sealed-key boundary of `sigProtocol S` (`sigResource S` keeps `(pk, sk)`
sealed). On `untaggedBypassSig m S`, honest-verifier emulation holds only for `1 ∉ C` and does
**not** cover `C = {1}` (corrupt verifier).

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigPlainCorruptSource`: corrupted-signer computational profile
  (`0 ∈ C`) requiring no `ReplyCap` or `S.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.zeroPairForger`: canonical `0`-query constant forger returning
  `([], [])`.
* `Cslib.Crypto.Protocols.UC.untaggedBypassSig`: scheme accepting untagged messages while
  behaving identically to `S` on session-tagged messages.
* `Cslib.Crypto.Protocols.UC.jucSigPlainHonestVerifierSource`: honest-verifier (`1 ∉ C`) source
  profile.
* `Cslib.Crypto.Protocols.UC.dyadicBrokenSig`: broken signature scheme parameterized by a base
  scheme `S` and dyadic break fraction `(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)`.
* `Cslib.Crypto.Protocols.UC.dyadicBranchForger`: forger wrapper targeting the `false`-branch base
  scheme `S` inside `dyadicBrokenSig S b num`.

## Main results

### 1. Unconditional `0`-error corrupted-signer security (`(0 : Fin 2) ∈ C`)
* `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_of_mem`,
  `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_dummy_of_mem`: exact PMF equality between
  `jucSigPlainProtocol m S` and `fsig.multiSession (Fin m)` with `jucSigPlainDummySim m S` whenever
  signer `0` is statically corrupted (sealed-key boundary; no efficiency, `ReplyCap`, or
  `S.EUFCMA` hypotheses).
* `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_indistinguishableWithin`: `0`-error
  `Game.IndistinguishableWithin` over arbitrary `{Resource}` admission predicates `Within`.
* `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_concreteWitness_ppt`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_concreteEmulates_ppt`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_concreteEmulates_runtime`: unconditional `0`-error
  `PPTEnvBudget` and `RuntimeBudget` realizations on `jucSigPlainCorruptSource m control`.

### 2. Concrete child reduction and query/cut-forger bounds (`C` unrestricted)
* `Cslib.Crypto.Protocols.UC.jucSigHybrid_isBounded`: `jucSigHybrid m` makes at most `3` child UC
  queries per activation.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_ucForger_innerTester`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_withinCalls_le`: concrete EUF-CMA advantage and
  signing-query-count bounds `ucAbsorbBound (ucAbsorbBound qZ qA) 3` for all corruption sets `C`
  (`0 ∈ C` yields advantage `0`).
* `Cslib.Crypto.Protocols.UC.isOraclePPT_jucPlainCutForger`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_le_sigCutForger_of_repliesFitOn`: conditional
  strict-PPT `sigCutForger` reduction helper across all `C`, requiring a child `RepliesFitOn`
  certificate only in the `0 ∉ C` branch.

### 3. Non-necessity of untagged `EUFCMA`
* `Cslib.Crypto.Protocols.UC.isOraclePPT_zeroPairForger`,
  `Cslib.Crypto.Protocols.UC.not_eufCma_untaggedBypassSig`,
  `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_untaggedBypassSig_eq`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_honestVerifier_emulatesOn_untaggedBypassSig`:
  `untaggedBypassSig m S` breaks unrestricted `EUFCMA` with probability `1` via `zeroPairForger`
  yet preserves all honest-verifier (`1 ∉ C`) UC executions identically and still realizes
  `fsig.multiSession (Fin m)` on `jucSigPlainHonestVerifierSource m (untaggedBypassSig m S) control`
  whenever `S.EUFCMA` holds (`C = {1}` is not covered).

### 4. Parameterized `< 1` and `= 1` UC separations (`dyadicBrokenSig`)
* `Cslib.Crypto.Protocols.UC.succProbability_eufCmaGame_dyadicBrokenSig`,
  `Cslib.Crypto.Protocols.UC.succProbability_eufCmaGame_tagForger_dyadicBrokenSig`,
  `Cslib.Crypto.Protocols.UC.succProbability_eufCmaGame_dyadicBrokenSig_le`: `zeroPairForger`
  achieves exact probability `(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)`, while for every
  `forger : Forger` its `eufCmaGame` success probability is upper-bounded by
  `(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` plus the base scheme's `S.eufCmaGame` success
  probability on `dyadicBranchForger forger` (yielding an asymptotic `< 1` bound for uniform
  oracle-PPT forgers when `S.EUFCMA` holds and `0 < num < 2 ^ b`).
* `Cslib.Crypto.Protocols.UC.not_jucSigPlain_indistinguishableWithin_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_concreteWitness_ppt_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_concreteEmulates_ppt_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_concreteEmulates_runtime_dyadic`,
  `Cslib.Crypto.Protocols.UC.not_jucSigPlain_emulatesOn_dyadic`: refutations of
  `Game.IndistinguishableWithin`, statistical `PPTEnvBudget` (`WithinPPTEnv`, covering `queries`,
  `reqLen`, `replyCap`, `auxLen`) realizations, finite-control PTM `RuntimeBudget` (`WithinRuntime`,
  covering `env`, `sampler`, `replyCap`, `auxLen`) realizations, and `Computational.EmulatesOn` for
  every simulator.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729.
* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Cryptology ePrint Archive 2003/239, August 15, 2004 revision (preliminary version in CSFW 2004).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), 2020.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Unconditional `0`-error corrupted-signer security (`(0 : Fin 2) ∈ C`) -/

/-- Whenever signer `0` is corrupted, `jucSigPlainProtocol m S` with any adversary `A` has the
exact same output PMF as `fsig.multiSession (Fin m)` with simulator
`compSim (jucSigPlainDummySim m S) A`, inheriting the `sigResource S` sealed-key boundary
(`(pk, sk)` remains sealed inside `sigResource S`, so a corrupted signer neither learns `sk` nor
chooses `pk`), with no efficiency, `ReplyCap`, or `S.EUFCMA` assumptions. -/
theorem eval_exec_jucSigPlain_of_mem (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m S) A C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, jucSigPlainProtocol, exec_compose_dummy]
  rw [eval_exec_sigProtocol_of_mem S (dummyAdversary 2 _ _) h0
    (absorbHybrid C (jucSigHybrid m) (absorbAdversary C A Z)) κ z]
  rw [exec_compSim, absorbAdversary_dummy, ← eval_exec_compose_hybridSim]
  change (exec (jucSigProtocol m) (hybridSim (sigSim S)) C (absorbAdversary C A Z) κ z).eval = _
  rw [← exec_compSim (φ := jucSigProtocol m)]
  rw [exec_eq_exec_dummy (jucSigProtocol m), eval_exec_jucSig_eq, ← exec_compSim]
  exact (JucPlainInternal.eval_exec_compSim_plainDummySim_eq m S A C Z κ z).symm

private theorem sampled_eval_eq (P₁ P₂ : Run) (draw : Sampler) (κ : ℕ)
    (heq : ∀ z, (P₁ κ z).eval = (P₂ κ z).eval) :
    sampled P₁ draw κ = sampled P₂ draw κ := by
  unfold sampled
  congr 1
  funext z
  exact heq z

/-- Dummy-adversary specialization of `eval_exec_jucSigPlain_of_mem`: when `0 ∈ C`,
`jucSigPlainProtocol m S` with `dummyAdversary` matches `fsig.multiSession (Fin m)` with
`jucSigPlainDummySim m S` identically at the PMF level (sealed-key `sigResource S` boundary). -/
theorem eval_exec_jucSigPlain_dummy_of_mem (m : ℕ) (S : WordSignatureScheme)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S) C Z κ z).eval := by
  rw [eval_exec_jucSigPlain_of_mem m S (dummyAdversary 2 _ _) h0 Z κ z, exec_compSim,
    absorbAdversary_dummy]

/-- Unconditional `0`-error dummy-adversary `Game.IndistinguishableWithin` over any `{Resource}`
admission predicate `Within` enforcing `(0 : Fin 2) ∈ test.corrupted` (sealed-key `sigResource S`
boundary: a corrupted signer neither learns `sk` nor chooses `pk`). -/
theorem jucSigPlain_corrupt_dummy_indistinguishableWithin (m : ℕ) (S : WordSignatureScheme)
    {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR →
      Prop)
    (hWithin : ∀ κ r test, Within κ r test → (0 : Fin 2) ∈ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (jucSigPlainProtocol m S))
      (ucGame (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S)) Within 0 := by
  intro κ r test ht
  simp only [ucDummyGame, ucGame, Pi.zero_apply,
    eval_exec_jucSigPlain_dummy_of_mem m S (hWithin κ r test ht), Game.advantage_self, le_rfl]

/-- Unconditional `0`-error arbitrary-adversary `Game.IndistinguishableWithin` over any
`{Resource}` admission predicate `Within` enforcing `(0 : Fin 2) ∈ test.corrupted` (sealed-key
`sigResource S` boundary: a corrupted signer neither learns `sk` nor chooses `pk`). -/
theorem jucSigPlain_corrupt_indistinguishableWithin (m : ℕ) (S : WordSignatureScheme)
    {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R → Prop)
    (hWithin : ∀ κ r test, Within κ r test → (0 : Fin 2) ∈ test.corrupted) :
    Game.IndistinguishableWithin
      (ucGame (jucSigPlainProtocol m S) A)
      (ucGame (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A))
      Within 0 := by
  intro κ r test ht
  simp only [ucGame, Pi.zero_apply,
    eval_exec_jucSigPlain_of_mem m S A (hWithin κ r test ht), Game.advantage_self, le_rfl]

/-- Corrupted-signer computational profile for `jucSigPlainProtocol m S` over control port
`control`: admits `SteadyAdversaryAdmissible` adversaries and tests with `(0 : Fin 2) ∈ C`, with no
`ReplyCap` or `EUFCMA` requirement on honest execution. -/
@[expose] def jucSigPlainCorruptSource (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R where
  network := jucSigPlainNetPort m
  adversary A := SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A
  tester _ C _ := (0 : Fin 2) ∈ C

/-- Zero-error `PPTEnvBudget`-indexed `ConcreteWitness` for `jucSigPlainProtocol m S` against any
`SteadyAdversaryAdmissible` adversary when signer `0` is corrupted (sealed-key `sigResource S`
boundary), requiring no `S.EUFCMA`. -/
theorem jucSigPlain_corrupt_concreteWitness_ppt (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (hA : (jucSigPlainCorruptSource m control).Eligible control A) :
    ConcreteWitness
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigPlainCorruptSource m control) minCap₁)
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigTarget m Q R) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      A (compSim (jucSigPlainDummySim m S) A) (fun _ b => b) (fun _ _ => 0) := by
  refine ⟨⟨JucPlainInternal.isPPT_compSim_plainDummySim m S hA.2, trivial⟩,
    fun κ b C Z draw h => ⟨trivial, (hmin κ).trans h.2.1, h.2.2⟩,
    fun κ b C Z draw h => ?_⟩
  rw [sampled_eval_eq (exec (jucSigPlainProtocol m S) A C Z)
      (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A) C Z)
      draw κ (fun z => eval_exec_jucSigPlain_of_mem m S A h.1 Z κ z),
    Game.advantage_self]

/-- Zero-error `PPTEnvBudget`-indexed `ConcreteEmulates` for `jucSigPlainProtocol m S` on
`jucSigPlainCorruptSource m control` (sealed-key `sigResource S` boundary), requiring no
`S.EUFCMA`. -/
theorem jucSigPlain_corrupt_concreteEmulates_ppt (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    ConcreteEmulates
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigPlainCorruptSource m control) minCap₁)
      (ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigTarget m Q R) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨_, jucSigPlain_corrupt_concreteWitness_ppt m S control minCap₁ minCap₂ hmin A hA⟩

/-- Zero-error `RuntimeBudget`-indexed `ConcreteEmulates` for `jucSigPlainProtocol m S` on
`jucSigPlainCorruptSource m control` (sealed-key `sigResource S` boundary), obtained via
`ConcreteEmulates.of_pptBudget_runtime` with no `S.EUFCMA` assumption. -/
theorem jucSigPlain_corrupt_concreteEmulates_runtime (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    ConcreteEmulates
      (ConcreteProfile.ofRuntime (jucPartyPort m) control
        (jucSigPlainCorruptSource m control) minCap₁)
      (ConcreteProfile.ofRuntime (jucPartyPort m) control
        (jucSigTarget m Q R) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (fun _ b => b) (fun _ _ => 0) := by
  obtain ⟨_, _, _, _, h⟩ :=
    (jucSigPlain_corrupt_concreteEmulates_ppt m S control minCap₁ minCap₂ hmin).of_pptBudget_runtime
      hmin
  exact h

/-! ### 2. Concrete child reduction and query/cut-forger bounds -/

private theorem advantage_jucSigPlain_eq_sigProtocol (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (κ : ℕ) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ) =
      Game.advantage
        (sampled (exec (sigProtocol S) (dummyAdversary 2 _ _) C
          (innerTester (jucSigHybrid m) C A Z)) draw κ)
        (sampled (exec fsig.toProtocol (sigSim S) C
          (innerTester (jucSigHybrid m) C A Z)) draw κ) := by
  have hreal := sampled_eval_eq (exec (jucSigPlainProtocol m S) A C Z)
    (exec (sigProtocol S) (dummyAdversary 2 _ _) C (innerTester (jucSigHybrid m) C A Z)) draw κ
    fun z => by rw [exec_eq_exec_dummy, jucSigPlainProtocol, exec_compose_dummy]
  have hideal := sampled_eval_eq
    (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A) C Z)
    (exec fsig.toProtocol (sigSim S) C (innerTester (jucSigHybrid m) C A Z)) draw κ fun z => by
      rw [JucPlainInternal.eval_exec_compSim_plainDummySim_eq m S A C Z κ z,
        exec_compSim (φ := (fsig.multiSession (Fin m)).toProtocol), ← eval_exec_jucSig_eq,
        ← exec_eq_exec_dummy (jucSigProtocol m)]
      change (exec (compose (jucSigHybrid m) fsig.toProtocol)
        (compSim (hybridSim (sigSim S)) A) C Z κ z).eval = _
      rw [exec_compSim, eval_exec_compose_hybridSim]
  rw [hreal, hideal]

/-- `jucSigHybrid m` makes at most `3` child UC queries (`sigPoll 0`, `keyGen`, `pollKey` in
`.key j`) and zero private samples per activation. -/
theorem jucSigHybrid_isBounded (m κ : ℕ) (C : Finset (Fin 2)) :
    (jucSigHybrid m κ C).IsBounded 3 := by
  have hq : ∀ (q : Fin 2 × SigInput) {α : Type} {k : Option SigOutput →
      ProbOracleComp (partySpec 2 SigInput SigOutput) α} {n : ℕ},
      (∀ r, OracleComp.IsCostBounded (cost := fun _ => 1) (k r) n) →
      OracleComp.IsCostBounded (cost := fun _ => 1)
        (ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) q >>= k) (n + 1) :=
    fun q {_ _ _} hk => ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (Sum.inr q)).bind hk).mono (by omega)
  refine ⟨OracleComp.IsCostBounded.pure _ 3, fun q s => ?_⟩
  rcases q with ⟨i, req⟩ | (j | ⟨i, j⟩)
  · exact (hq _ fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  · refine hq _ fun r => ?_
    dsimp only
    split_ifs
    · exact hq _ fun _ => hq _ fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 2
  · refine hq _ fun r => ?_
    dsimp only
    cases ((s.side i).collect r).next i j
    · exact OracleComp.IsCostBounded.pure _ 2
    · exact (hq _ fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- Concrete signing-query upper bound `ucAbsorbBound (ucAbsorbBound qZ qA) 3` for the extracted
child forger `ucForger S C (innerTester (jucSigHybrid m) C A Z) draw` when `A` has call bound
`qA` and `Z` satisfies `ucWithinCalls κ qZ ⟨C, Z, z⟩` on the support of `draw κ`. -/
theorem isQueryBounded_ucForger_innerTester (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (C : Finset (Fin 2))
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (κ qA qZ : ℕ) (pk : List Bool)
    (hA : (A κ C).IsBounded qA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ucWithinCalls κ qZ ⟨C, Z, z⟩) :
    (ucForger S C (innerTester (jucSigHybrid m) C A Z) draw κ pk).IsQueryBounded
      (ucAbsorbBound (ucAbsorbBound qZ qA) 3) := by
  refine isQueryBounded_ucForger S C (innerTester (jucSigHybrid m) C A Z) draw κ
    (ucAbsorbBound (ucAbsorbBound qZ qA) 3) pk fun z hz => ?_
  have h1 : ucWithinCalls κ (ucAbsorbBound qZ qA) (ucAbsorbTest A ⟨C, Z, z⟩) :=
    ucWithinCalls_ucAbsorbTest hA (hZ z hz)
  have h2 : ucWithinCalls κ (ucAbsorbBound (ucAbsorbBound qZ qA) 3)
      (ucAbsorbHybridTest (jucSigHybrid m) (ucAbsorbTest A ⟨C, Z, z⟩)) :=
    ucWithinCalls_ucAbsorbHybridTest (jucSigHybrid_isBounded m κ C) h1
  dsimp only [ucWithinCalls, ucAbsorbHybridTest, ucAbsorbTest] at h2
  have h3 := h2.mul_of_le (c := 1) (cost' := Sum.elim (fun _ => 0) (fun _ => 1))
    (fun x => by cases x <;> simp)
  simpa only [Nat.mul_one] using h3

/-- Concrete EUF-CMA reduction: for any corruption set `C`, the sampled distinguishing advantage
of `jucSigPlainProtocol m S` against `compSim (jucSigPlainDummySim m S) A` is at most the EUF-CMA
success probability of `ucForger S C (innerTester (jucSigHybrid m) C A Z) draw` (vanishing when
`(0 : Fin 2) ∈ C`). -/
theorem advantage_jucSigPlain_le_eufCma (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (κ : ℕ) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ) ≤
      Game.succProbability
        (ProbComp.eval
          (S.eufCmaGame (ucForger S C (innerTester (jucSigHybrid m) C A Z) draw) κ)) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [sampled_eval_eq (exec (jucSigPlainProtocol m S) A C Z)
        (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A) C Z)
        draw κ (fun z => eval_exec_jucSigPlain_of_mem m S A h0 Z κ z),
      Game.advantage_self]
    exact bot_le
  · rw [advantage_jucSigPlain_eq_sigProtocol]
    have hle := advantage_sigProtocol_le_eufCma S (dummyAdversary 2 _ _) h0
      (innerTester (jucSigHybrid m) C A Z) draw κ
    unfold sampled at hle ⊢
    simp_rw [exec_compSim, absorbAdversary_dummy] at hle
    exact hle

/-- Concrete `ucWithinCalls` EUF-CMA bound bundling the call-budgeted advantage inequality with
the explicit `ucAbsorbBound (ucAbsorbBound qZ qA) 3` signing-query upper bound on `ucForger`, for
any corruption set `test.corrupted`. -/
theorem advantage_jucSigPlain_withinCalls_le (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (test : UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R) {κ qA qZ : ℕ}
    (hA : (A κ test.corrupted).IsBounded qA) (hZ : ucWithinCalls κ qZ test) :
    let forger := ucForger S test.corrupted
      (innerTester (jucSigHybrid m) test.corrupted A test.env) (fun _ => pure test.aux)
    (∀ pk, (forger κ pk).IsQueryBounded (ucAbsorbBound (ucAbsorbBound qZ qA) 3)) ∧
      Game.advantage
        (ucGame (jucSigPlainProtocol m S) A test κ)
        (ucGame (fsig.multiSession (Fin m)).toProtocol
          (compSim (jucSigPlainDummySim m S) A) test κ) ≤
        Game.succProbability (ProbComp.eval (S.eufCmaGame forger κ)) := by
  refine ⟨fun pk => isQueryBounded_ucForger_innerTester m S test.corrupted A test.env
    (fun _ => pure test.aux) κ qA qZ pk hA fun z hz => ?_, ?_⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hZ
  · simpa only [ucGame, sampled, ProbComp.eval_pure, PMF.pure_bind] using
      advantage_jucSigPlain_le_eufCma m S A test.corrupted test.env (fun _ => pure test.aux) κ

/-- When `A` is uniform strict PPT (`hA`), `Z` is strict PPT (`hZ`) and `A` satisfies `hcapA`,
`draw` is strict PPT (`hdraw`), and `cut`/`cap` are polynomial-time computable, the reply-cut child
forger `sigCutForger S C (innerTester (jucSigHybrid m) C A Z) draw cut cap` is uniform strict
oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_jucPlainCutForger (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (hA : A.IsPPT (jucSigPlainNetPort m) control)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hcapA : AdversaryCap (jucPartyPort m) (jucSigPlainNetPort m) control A C Z)
    (draw : Sampler) (hdraw : IsPPTOn encUnary encBits draw)
    (cut cap : EnvParam → ℕ) (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (sigCutForger S C (innerTester (jucSigHybrid m) C A Z) draw cut cap) := by
  have hinner : (innerTester (jucSigHybrid m) C A Z).IsPPT sigPartyPort sigRealNetPort :=
    innerTester_ppt_of_cuts (jucSigHybrid_isPPT m)
      (WordPort.computable_partyIndex (n := 2) (jucIOPort m)) hA hZ hcapA
      (jucSigHybrid_parentCap m A C Z)
  exact isOraclePPT_sigCutForger S C hinner hdraw hcut hcap

/-- Conditional reduction helper (not a standalone UC security theorem): for arbitrary `C`,
conditional on `(0 : Fin 2) ∉ C`, a child `RepliesFitOn` certificate `fit` at cut `cap` for
`innerTester (jucSigHybrid m) C A Z` yields a distinguishing advantage bound against `S.eufCmaGame`
with `sigCutForger` (for `0 ∈ C`, the advantage is `0` unconditionally without needing `fit`). -/
theorem advantage_jucSigPlain_le_sigCutForger_of_repliesFitOn (m : ℕ) (S : WordSignatureScheme)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (draw : Sampler) (cap : EnvParam → ℕ)
    (fit : (0 : Fin 2) ∉ C → ∀ (e : EnvParam) (State : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (corruptRouter C (sigProtocol S e.secParam C)).State),
      s0 ∈ (corruptRouter C (sigProtocol S e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (sigProtocol S e.secParam C))
        WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
        e.replyBound (cap e) o (innerTester (jucSigHybrid m) C A Z e.secParam e.aux) s0 sO)
    (κ : ℕ) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ) ≤
      Game.succProbability
        (ProbComp.eval
          (S.eufCmaGame
            (sigCutForger S C (innerTester (jucSigHybrid m) C A Z) draw cap cap) κ)) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [sampled_eval_eq (exec (jucSigPlainProtocol m S) A C Z)
        (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A) C Z)
        draw κ (fun z => eval_exec_jucSigPlain_of_mem m S A h0 Z κ z),
      Game.advantage_self]
    exact bot_le
  · refine (advantage_jucSigPlain_le_eufCma m S A C Z draw κ).trans ?_
    rw [eval_eufCmaGame_sigCutForger S C _ draw cap (fit h0) κ]

/-! ### 3. Non-necessity of untagged `EUFCMA` -/

/-- `0`-query constant forger outputting the fixed candidate pair `([], [])`. -/
@[expose] def zeroPairForger : Forger := fun _ _ => pure ([], [])

/-- `zeroPairForger` is uniform strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_zeroPairForger : IsOraclePPT (encProd encBits encBits) zeroPairForger :=
  IsOraclePPTOn.isOraclePPT
    ((ComputableInPolyTime.const ([], [])).isPPTOn (input := encProd encUnary encBits)
      (output := encProd encBits encBits)).isOraclePPTOn

private theorem untaggedBypassSig_verify_polyTime (m : ℕ) (S : WordSignatureScheme) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      (untagSession (m := m) p.2.1).isNone || S.verify p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBool := by
  by_cases hm : m = 0
  · have hconst : (fun p : List Bool × List Bool × List Bool =>
        (untagSession (m := m) p.2.1).isNone || S.verify p.1 p.2.1 p.2.2) =
        fun _ => true := by
      funext ⟨pk, msg, sig⟩
      subst hm
      simp [untagSession]
    rw [hconst]
    exact ComputableInPolyTime.const true
  · have : NeZero m := ⟨hm⟩
    have hid := ComputableInPolyTime.id'
      (encIn := encProd encBits (encProd encBits encBits))
    have hti : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => tagIndex m p.2.1)
        (encProd encBits (encProd encBits encBits)) (encSilentOption (encFinEnum (Fin m))) :=
      computable_tagIndex m hid.snd'.fst'
    have hnone : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => (tagIndex m p.2.1).isNone)
        (encProd encBits (encProd encBits encBits)) encBool := by
      realize_ppt
    have hver := S.verify_polyTime
    have hfn : (fun p : List Bool × List Bool × List Bool =>
        (untagSession (m := m) p.2.1).isNone || S.verify p.1 p.2.1 p.2.2) =
        fun p => (tagIndex m p.2.1).isNone || S.verify p.1 p.2.1 p.2.2 := by
      funext ⟨pk, msg, sig⟩
      have hmap := congrArg Option.isNone (untagSession_map_fst m msg)
      simp only [Option.isNone_map] at hmap
      rw [hmap]
    rw [hfn]
    realize_ppt

/-- Scheme modifying `S` so that verification accepts every word lacking a valid session tag
(`(untagSession (m := m) msg).isNone`), while behaving identically to `S` on every tagged
word `tagSession j msg`. -/
def untaggedBypassSig (m : ℕ) (S : WordSignatureScheme) : WordSignatureScheme where
  keyGen := S.keyGen
  sign := S.sign
  verify pk msg sig := (untagSession (m := m) msg).isNone || S.verify pk msg sig
  keyGen_ppt := S.keyGen_ppt
  sign_ppt := S.sign_ppt
  verify_polyTime := untaggedBypassSig_verify_polyTime m S
  verify_sign n pk sk hkeys msg sig hsig := by
    rw [S.verify_sign n pk sk hkeys msg sig hsig, Bool.or_true]

/-- `untaggedBypassSig m S` fails unrestricted `EUFCMA`: `zeroPairForger` succeeds with
probability `1` (`[]` has no session tag, so `verify pk [] [] = true`). -/
theorem not_eufCma_untaggedBypassSig (m : ℕ) (S : WordSignatureScheme) :
    ¬ (untaggedBypassSig m S).EUFCMA := by
  intro h
  have hneg := h.negligible zeroPairForger isOraclePPT_zeroPairForger
  have hsucc : ∀ κ,
      Game.succProbability (ProbComp.eval ((untaggedBypassSig m S).eufCmaGame zeroPairForger κ)) =
        1 := fun κ => by
    have hev : ProbComp.eval ((untaggedBypassSig m S).eufCmaGame zeroPairForger κ) =
        PMF.pure true := by
      simp only [WordSignatureScheme.eufCmaGame, zeroPairForger, untaggedBypassSig,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith,
        ProbOracleComp.runWith_pure, PMF.pure_bind, untagSession_nil, Option.isNone_none,
        Bool.true_or, List.contains_nil, Bool.not_false, Bool.true_and]
      exact PMF.bind_const _ _
    simp [Game.succProbability, hev]
  exact Cslib.Crypto.not_negligible_const one_ne_zero (by simpa only [hsucc] using hneg)

section UntaggedEq

private def TaggedChildQ (m : ℕ) :
    (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ → Prop
  | .inl (1, .verify _ w _) => (untagSession (m := m) w).isSome = true
  | _ => True

private def TaggedPendingVerify (m : ℕ) (st : SigSlots × (List Bool × List Bool) × Bool) : Prop :=
  ∀ pk w sig, st.1.pendingVerify = some (pk, w, sig) → (untagSession (m := m) w).isSome = true

private theorem sigSlots_onSigner_pendingVerify (reg : Option (List Bool)) (sl : SigSlots)
    (inp : SigInput) : (sl.onSigner reg inp).2.pendingVerify = sl.pendingVerify := by
  cases inp <;> simp [SigSlots.onSigner] <;> split_ifs <;> rfl

private theorem sigSlots_onInput_preserves_tv {m : ℕ} (sl : SigSlots) (reg : Option (List Bool))
    (i : Fin 2) (inp : SigInput)
    (hcur : ∀ pk w sig, sl.pendingVerify = some (pk, w, sig) →
      (untagSession (m := m) w).isSome = true)
    (hin : i = 1 → ∀ pk w sig, inp = .verify pk w sig → (untagSession (m := m) w).isSome = true) :
    ∀ pk w sig, (sl.onInput reg i inp).2.pendingVerify = some (pk, w, sig) →
      (untagSession (m := m) w).isSome = true := by
  intro pk w sig he
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact hcur pk w sig (sigSlots_onSigner_pendingVerify reg sl inp ▸ he)
  · rcases inp with _ | _ | _ | _ | ⟨pk', w', sig'⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        SigSlots.onVerifier] at he
    all_goals try exact hcur pk w sig he
    split_ifs at he
    · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj he
      exact hin rfl pk w sig rfl
    · exact hcur pk w sig he

private theorem jucHybrid_handle_taggedChildQ {m κ : ℕ} (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m) (js : JucState m) :
    (((routeCorrupt C (hybridWrap (NR := RoutedNetR SigOutput Unit)
        (jucSigHybrid m κ C))).handle q).run js).QueriesSatisfy (TaggedChildQ m) := by
  have hpoll : ∀ i : Fin 2, TaggedChildQ m (.inl (i, sigPoll i)) := fun i => by
    fin_cases i <;> simp [TaggedChildQ]
  rcases q with ⟨i, req⟩ | (⟨i, req⟩ | (⟨j⟩ | ⟨i, j⟩) | qadv)
  · by_cases hi : i ∈ C
    · simp only [routeCorrupt, hi, ↓reduceIte]
      exact OracleComp.QueriesSatisfy.pure _
    · simp only [routeCorrupt, hi, ↓reduceIte, hybridWrap, jucSigHybrid, liftParty, StateT.run]
      exact (ProbOracleComp.QueriesSatisfy.query (hpoll i)).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _
  · by_cases hi : i ∈ C
    · simp only [routeCorrupt, routeNet, hi, ↓reduceIte, hybridWrap, jucSigHybrid, liftParty,
        StateT.run, map_eq_bind_pure_comp, Function.comp_def]
      exact (ProbOracleComp.QueriesSatisfy.query (hpoll i)).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _
    · simp only [routeCorrupt, routeNet, hi, ↓reduceIte]
      exact OracleComp.QueriesSatisfy.pure _
  · simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
    simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
    refine (ProbOracleComp.QueriesSatisfy.query (hpoll 0)).bind fun r => ?_
    split_ifs
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure]
      exact (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ =>
        (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ =>
          OracleComp.QueriesSatisfy.pure _
    · simp only [OracleComp.interpret_pure]
      exact OracleComp.QueriesSatisfy.pure _
  · simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
    simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
    refine (ProbOracleComp.QueriesSatisfy.query (hpoll i)).bind fun r => ?_
    rcases h : ((js.side i).collect r).next i j with _ | x
    · simp only [OracleComp.interpret_pure]
      exact OracleComp.QueriesSatisfy.pure _
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure]
      refine (ProbOracleComp.QueriesSatisfy.query ?_).bind fun _ => OracleComp.QueriesSatisfy.pure _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · trivial
      · simp only [JucSide.next, SigSlots.unanswered_one] at h
        split_ifs at h
        rcases hpv : (((js.side 1).collect r).slots j).pendingVerify with _ | ⟨pk0, m0, s0⟩
        · simp [hpv] at h
        · simp only [hpv, Option.map_some, Option.some.injEq] at h
          subst h
          simp [TaggedChildQ]
  · rcases qadv with ⟨i, sreq⟩ | tk <;>
      simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, queryAdv,
        map_eq_bind_pure_comp] <;>
      exact (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _

private theorem innerTester_queriesSatisfy_taggedChildQ {m : ℕ} (C : Finset (Fin 2))
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (innerTester (jucSigHybrid m) C A Z κ z).QueriesSatisfy (TaggedChildQ m) := by
  let M := routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 SigInput SigNetQ)
    (NR := RoutedNetR SigOutput Unit) (jucSigHybrid m κ C))
  have hrun : ∀ (prog : ProbOracleComp (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) Bool) (js : M.State),
      (M.runFrom prog js).QueriesSatisfy (TaggedChildQ m) := by
    intro prog js
    induction prog generalizing js with
    | pure a => exact OracleComp.QueriesSatisfy.pure _
    | liftBind op cont ih =>
      cases op with
      | inl k =>
        change (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) js).QueriesSatisfy _
        rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
        exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun u => ih u js
      | inr q =>
        change (M.runFrom (ProbOracleComp.query q >>= cont) js).QueriesSatisfy _
        rw [Machine.runFrom_bind, Machine.runFrom_query]
        exact (jucHybrid_handle_taggedChildQ C q js).bind fun y => ih y.1 y.2
  dsimp only [innerTester, absorbHybrid, Machine.link]
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun js => ?_
  rw [OracleComp.queriesSatisfy_map_iff]
  exact hrun _ js

private theorem sigProtocol_handle_untaggedBypass_eq {m κ : ℕ} (S : WordSignatureScheme)
    (C : Finset (Fin 2)) (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
    (st : SigSlots × (List Bool × List Bool) × Bool)
    (hst : TaggedPendingVerify m st) :
    ((corruptRouter C (sigProtocol (untaggedBypassSig m S) κ C)).handle q).run st =
      ((corruptRouter C (sigProtocol S κ C)).handle q).run st := by
  rcases st with ⟨sl, keys, reg⟩
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | tk)
  · by_cases hi : i ∈ C <;>
      simp [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        sigHybrid, sigResource, Machine.comp, hi, StateT.run, Equiv.prodAssoc]
    rfl
  · by_cases hi : i ∈ C <;>
      simp [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, hi, StateT.run,
        Equiv.prodAssoc]
    rfl
  · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
      HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run_map]
    dsimp only [StateT.run]
    rcases tk with _ | _ | _
    · cases hkg : sl.keyGenPending <;>
        uc_norm [hkg, Bool.false_eq_true, ↓reduceIte, Equiv.prodAssoc, map_eq_bind_pure_comp]
    · cases hps : sl.pendingSign <;>
        uc_norm [hps, Equiv.prodAssoc, untaggedBypassSig, map_eq_bind_pure_comp]
    · rcases hpv : sl.pendingVerify with _ | ⟨pk', w', sig'⟩
      · uc_norm [hpv, Equiv.prodAssoc]
      · have hnone : (untagSession (m := m) w').isNone = false := by
          have hs := hst pk' w' sig' hpv
          cases hu : untagSession (m := m) w' <;> simp_all
        uc_norm [hpv, Equiv.prodAssoc, StateT.run, untaggedBypassSig, hnone,
          map_eq_bind_pure_comp]

private theorem sigRes_getKey_preserves_tv {m κ : ℕ} {β : Type}
    (S : WordSignatureScheme) (sl : SigSlots) (pk sk : List Bool) (reg : Bool)
    (i : Fin 2) (inp : SigInput)
    (e : (Option SigOutput × SigSlots) × ((List Bool × List Bool) × Bool) →
      β × (SigSlots × (List Bool × List Bool) × Bool))
    (he_snd : ∀ p, (e p).2 = (p.1.2, p.2))
    (htv : TaggedPendingVerify m
      ((sl.onInput (if reg then some pk else none) i inp).2, (pk, sk), reg)) :
    ∀ x ∈ (Machine.closeEval (e <$> (sigResource S κ).runFrom
        (ProbOracleComp.query SigResQ.getKey >>= fun vk => pure (sl.onInput vk i inp))
        ((pk, sk), reg))).support, TaggedPendingVerify m x.2 := by
  intro x hx
  simp only [sigResource, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    StateT.run, pure_bind, map_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hx
  exact ((congrArg Prod.snd hx).trans (he_snd _)) ▸ htv

private theorem sigProtocol_handle_preserves_tv {m κ : ℕ} (S : WordSignatureScheme)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
    (st : SigSlots × (List Bool × List Bool) × Bool)
    (hq : TaggedChildQ m q) (hst : TaggedPendingVerify m st) :
    ∀ x ∈ (Machine.closeEval (((corruptRouter C (sigProtocol S κ C)).handle q).run st)).support,
      TaggedPendingVerify m x.2 := by
  rcases st with ⟨sl, ⟨pk, sk⟩, reg⟩
  have hpure : ∀ {α : Type} {p : ProbOracleComp OracleSpec.empty (α × _)} {r : α} {st'},
      p = pure (r, st') → TaggedPendingVerify m st' →
      ∀ x ∈ (Machine.closeEval p).support, TaggedPendingVerify m x.2 := fun hp htv x hx =>
    (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (Machine.closeEval_pure _ ▸ hp ▸ hx))).2 ▸ htv
  simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp]
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | tk)
  · by_cases hi : i ∈ C
    · exact hpure (r := none)
        (congrFun (congrArg StateT.run (ite_eq_left_of_eq_true _ _ (eq_true hi))) _) hst
    · simp only [hi, ↓reduceIte, StateT.run]
      exact sigRes_getKey_preserves_tv S sl pk sk reg i inp _ (fun _ => rfl)
        (sigSlots_onInput_preserves_tv sl _ i inp hst fun hi1 pk' w sig he => by
          simpa [TaggedChildQ, hi1, he] using hq)
  · by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, StateT.run_map]
      dsimp only [StateT.run]
      rw [Functor.map_map]
      exact sigRes_getKey_preserves_tv S sl pk sk reg i inp _ (fun _ => rfl)
        (sigSlots_onInput_preserves_tv sl _ i inp hst fun hi1 =>
          absurd hi1 fun h => h1 (h ▸ hi))
    · exact hpure (r := .inl none)
        (congrFun (congrArg StateT.run (ite_eq_right_of_eq_false _ _ (eq_false hi))) _) hst
  · simp only [StateT.run_map]
    dsimp only [StateT.run]
    intro x hx
    rcases tk with _ | _ | _
    · cases hkg : sl.keyGenPending <;>
        · uc_norm [hkg, Bool.false_eq_true, ↓reduceIte] at hx
          supp_cases hx
          try split_ifs
          all_goals exact hst
    · cases hps : sl.pendingSign
      · uc_norm [hps] at hx
        supp_cases hx
        exact hst
      · uc_norm [hps] at hx
        supp_cases hx with ⟨⟨_ | sig, _⟩, -, rfl⟩ <;> exact hst
    · rcases hpv : sl.pendingVerify with _ | ⟨pk', w', sig'⟩
      · uc_norm [hpv] at hx
        supp_cases hx
        exact hst
      · uc_norm [hpv] at hx
        supp_cases hx
        intro _ _ _ h
        cases h

private theorem sigProtocol_init_taggedPendingVerify {m : ℕ} (S : WordSignatureScheme)
    (C : Finset (Fin 2)) (κ : ℕ) :
    ∀ st ∈ ((corruptRouter C (sigProtocol S κ C)).init.eval :
        PMF (SigSlots × (List Bool × List Bool) × Bool)).support,
      TaggedPendingVerify m st := by
  intro st hst
  simp only [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
    sigHybrid, sigResource, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] at hst
  supp_cases hst with ⟨_, -, rfl⟩
  intro _ _ _ h
  cases h

private theorem repliesFitOn_coin_inv
    {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b cap : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp E α} {s0 : m.State} {sO : State}
    (h : RepliesFitOn m iI iE b cap oracle
      (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont) s0 sO) :
    ∀ a, RepliesFitOn m iI iE b cap oracle (cont a) s0 sO := by
  cases h with
  | coin hnext => exact hnext

private theorem repliesFitOn_query_inv
    {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b cap : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {sO : State}
    (h : RepliesFitOn m iI iE b cap oracle
      (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont) s0 sO) :
    (∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) sO).support,
      (iE.reply q x.1.1).length ≤ cap) ∧
    (∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) sO).support,
      RepliesFitOn m iI iE b cap oracle (cont x.1.1) x.1.2 x.2) := by
  cases h with
  | query hfits hnext => exact ⟨hfits, hnext⟩

private theorem repliesFitOn_of_machine_handle_eq
    {St ιE α State : Type} {E : ιE → Type}
    {init₁ init₂ : ProbComp St}
    {handle₁ handle₂ : (q : ιE) → StateT St (ProbOracleComp OracleSpec.empty) (E q)}
    {iE : WordInterface E} {b cap : ℕ}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (Q : ιE → Prop) (Inv : St → Prop)
    (heq : ∀ q s0, Q q → Inv s0 → (handle₁ q).run s0 = (handle₂ q).run s0)
    (hinv : ∀ q s0, Q q → Inv s0 →
      ∀ x ∈ (Machine.closeEval ((handle₂ q).run s0)).support, Inv x.2)
    {prog : ProbOracleComp E α} (hprog : prog.QueriesSatisfy Q) {s0 : St} (hs0 : Inv s0)
    {sO : State}
    (hfit : RepliesFitOn ⟨St, init₁, handle₁⟩ WordInterface.empty iE b cap oracle prog s0 sO) :
    RepliesFitOn ⟨St, init₂, handle₂⟩ WordInterface.empty iE b cap oracle prog s0 sO := by
  induction prog generalizing s0 sO with
  | pure _ => exact RepliesFitOn.pure _ _ _
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hprog
    cases op with
    | inl _ =>
      exact RepliesFitOn.coin fun a =>
        ih a (hprog.2 a) hs0 (repliesFitOn_coin_inv hfit a)
    | inr q =>
      obtain ⟨hfits, hnext⟩ := repliesFitOn_query_inv hfit
      have hq := heq q s0 hprog.1 hs0
      refine RepliesFitOn.query (fun x hx => ?_) (fun x hx => ?_)
      · rw [← hq] at hx
        exact hfits x hx
      · have hx' := hx
        rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx'
        obtain ⟨⟨y, s'⟩, hy, hxy⟩ := hx'
        have hs' : x.1.2 = s' := congrArg (fun p => p.1.2) hxy.symm
        rw [← hq] at hx
        exact ih x.1.1 (hprog.2 x.1.1) (hs' ▸ hinv q s0 hprog.1 hs0 (y, s') hy) (hnext x hx)

private theorem repliesFitOn_sigProtocol_transport_untaggedBypass {m κ b cap : ℕ}
    (S : WordSignatureScheme) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp (protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) α)
    (hprog : prog.QueriesSatisfy (TaggedChildQ m))
    (s0 : (corruptRouter C (sigProtocol S κ C)).State) (hs0 : TaggedPendingVerify m s0)
    (sO : State)
    (hfit : RepliesFitOn (corruptRouter C (sigProtocol (untaggedBypassSig m S) κ C))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      prog s0 sO) :
    RepliesFitOn (corruptRouter C (sigProtocol S κ C))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      prog s0 sO :=
  repliesFitOn_of_machine_handle_eq oracle (TaggedChildQ m) (TaggedPendingVerify m)
    (fun q s0 _ hs => sigProtocol_handle_untaggedBypass_eq S C q s0 hs)
    (fun q s0 hq hs => sigProtocol_handle_preserves_tv S C h1 q s0 hq hs)
    hprog hs0 hfit

end UntaggedEq

/-- Exact execution identity for `untaggedBypassSig m S`: whenever the verifier party `1` is honest
(`(1 : Fin 2) ∉ C`), `jucSigHybrid m` only ever passes session-tagged messages (`tagSession j msg`)
to `sigProtocol`, so `jucSigPlainProtocol m (untaggedBypassSig m S)` has the **exact same output
PMF** as `jucSigPlainProtocol m S` on every `(A, Z, κ, z)`. -/
theorem eval_exec_jucSigPlain_untaggedBypassSig_eq (m : ℕ) (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m (untaggedBypassSig m S)) A C Z κ z).eval =
      (exec (jucSigPlainProtocol m S) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (jucSigPlainProtocol m (untaggedBypassSig m S)),
    exec_eq_exec_dummy (jucSigPlainProtocol m S),
    jucSigPlainProtocol, jucSigPlainProtocol, exec_compose_dummy, exec_compose_dummy,
    exec_dummyAdversary, exec_dummyAdversary,
    SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
  let stepU := fun q (st : SigSlots × (List Bool × List Bool) × Bool) =>
    Machine.closeEval
      (((corruptRouter C (sigProtocol (untaggedBypassSig m S) κ C)).handle q).run st)
  let stepS := fun q (st : SigSlots × (List Bool × List Bool) × Bool) =>
    Machine.closeEval (((corruptRouter C (sigProtocol S κ C)).handle q).run st)
  have hinit : ((corruptRouter C (sigProtocol (untaggedBypassSig m S) κ C)).init.eval :
        PMF (SigSlots × (List Bool × List Bool) × Bool)) =
      ((corruptRouter C (sigProtocol S κ C)).init.eval :
        PMF (SigSlots × (List Bool × List Bool) × Bool)) := rfl
  rw [hinit]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun st hst => ?_
  have htv := sigProtocol_init_taggedPendingVerify (m := m) S C κ st hst
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_queries stepU stepS PMF.pure
    (TaggedChildQ m) (TaggedPendingVerify m)
    (fun q s hq hs a s' hmem => by
      have heq := sigProtocol_handle_untaggedBypass_eq (κ := κ) S C q s hs
      dsimp only [stepU] at hmem
      rw [heq] at hmem
      exact sigProtocol_handle_preserves_tv S C h1 q s hq hs _ hmem)
    (fun q s _ hs => by
      dsimp only [stepU, stepS]
      rw [sigProtocol_handle_untaggedBypass_eq (κ := κ) S C q s hs]
      uc_norm
      exact PMF.bind_pure _)
    (innerTester (jucSigHybrid m) C A Z κ z) st
    (innerTester_queriesSatisfy_taggedChildQ C A Z κ z) htv
  dsimp only [stepU, stepS, innerTester] at hsim
  uc_norm at hsim
  exact hsim

/-- Honest-verifier computational profile (`(1 : Fin 2) ∉ C`) for `jucSigPlainProtocol m S`. -/
@[expose] def jucSigPlainHonestVerifierSource (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R where
  network := jucSigPlainNetPort m
  adversary A := SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A
  tester A C Z := (jucSigPlainSource m S control).tester A C Z ∧ (1 : Fin 2) ∉ C

/-- Non-necessity of unrestricted `EUFCMA`: whenever `S.EUFCMA` holds, `jucSigPlainProtocol m
(untaggedBypassSig m S)` realizes `(fsig.multiSession (Fin m)).toProtocol` on its own
honest-verifier source profile `jucSigPlainHonestVerifierSource m (untaggedBypassSig m S) control`
(`1 ∉ C`), even though `untaggedBypassSig m S` fails `EUFCMA` with probability `1`
(`not_eufCma_untaggedBypassSig`). Note that `C = {1}` (corrupt verifier) is **not** covered. -/
theorem jucSigPlain_honestVerifier_emulatesOn_untaggedBypassSig (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigPlainHonestVerifierSource m (untaggedBypassSig m S) control) (jucSigTarget m Q R)
      (jucSigPlainProtocol m (untaggedBypassSig m S)) (fsig.multiSession (Fin m)).toProtocol := by
  intro A hA
  obtain ⟨sim, hw⟩ := jucSigPlain_emulatesOn_admissible_of_eufcma m S hS control A hA
  have hfit_sub : ∀ C Z,
      (jucSigPlainHonestVerifierSource m (untaggedBypassSig m S) control).Tests
        (jucPartyPort m) control A C Z →
      (jucSigPlainSource m S control).Tests (jucPartyPort m) control A C Z := by
    intro C Z hZ
    obtain ⟨cap, hcap, hfit⟩ := hZ.2.1.2
    exact ⟨hZ.1, hZ.2.1.1, cap, hcap, fun e State oracle sO s0 hs0 =>
      repliesFitOn_sigProtocol_transport_untaggedBypass S C hZ.2.2 oracle _
        (innerTester_queriesSatisfy_taggedChildQ C A Z e.secParam e.aux)
        s0 (sigProtocol_init_taggedPendingVerify S C e.secParam s0 hs0) sO
        (hfit e State oracle sO s0 hs0)⟩
  refine ⟨sim, hw.eligible, fun C Z hZ => hw.carry C Z (hfit_sub C Z hZ), fun C Z hZ => ?_⟩
  refine Game.Indistinguishable.trans
    (Close.of_eval_eq (y := exec (jucSigPlainProtocol m S) A C Z) fun κ z =>
      eval_exec_jucSigPlain_untaggedBypassSig_eq m S A hZ.2.2 Z κ z)
    (hw.close C Z (hfit_sub C Z hZ))

/-! ### 4. Parameterized `< 1` and `= 1` UC separations (`dyadicBrokenSig`) -/

section DyadicPPT

private theorem computable_dyadicAccept (num : ℕ) :
    ComputableInPolyTime
      (fun xs : List Bool => decide (BitString.boundedBinaryValue num xs < num))
      encBits encBool := by
  have hval : ComputableInPolyTime (fun xs : List Bool => BitString.boundedBinaryValue num xs)
      encBits encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput (ComputableInPolyTime.const num)
      ComputableInPolyTime.id'
  realize_ppt

end DyadicPPT

/-- Parameterized dyadic-broken signature scheme `dyadicBrokenSig S b num`: samples `b` fair coins
via `BitString.sampleList b` and branches on `< num`: the `true` branch leaks trivial key
`([true], [true])` accepting any signature, while the `false` branch delegates to
`(false :: pkS, false :: skS)` from `S`, signing with `true :: sigS`. For any `S`, `zeroPairForger`
succeeds with exact probability `(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)`; whenever `S.EUFCMA` holds
and `0 < num < 2 ^ b`, every uniform oracle-PPT forger succeeds asymptotically with probability
bounded strictly below `1` (`≤ (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) + neg(κ)`). -/
noncomputable def dyadicBrokenSig (S : WordSignatureScheme) (b num : ℕ) :
    WordSignatureScheme where
  keyGen κ := do
    let xs ← BitString.sampleList b
    if decide (BitString.boundedBinaryValue num xs < num) then
      return ([true], [true])
    else
      let keys ← S.keyGen κ
      return ([false] ++ keys.1, [false] ++ keys.2)
  sign sk msg :=
    if sk[0]? == some false then
      (fun s => [true] ++ s) <$> S.sign sk.tail msg
    else
      pure []
  verify pk msg sig :=
    (pk == [true]) ||
      ((pk[0]? == some false) && (sig[0]? == some true) &&
        S.verify pk.tail msg sig.tail)
  keyGen_ppt := by
    have hsamp : IsPPTOn encUnary encBits (fun _ : ℕ => BitString.sampleList b) :=
      isPPTOn_sampleList.preprocess (ComputableInPolyTime.const b)
    have hacc := computable_dyadicAccept num
    have hS := S.keyGen_ppt
    realize_ppt
  sign_ppt := by
    have htail := ComputableInPolyTime.bitsTail
    have hS := S.sign_ppt
    realize_ppt
  verify_polyTime := by
    have htail := ComputableInPolyTime.bitsTail
    have hver := S.verify_polyTime
    realize_ppt
  verify_sign n pk sk hkeys msg sig hsig := by
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hkeys
    obtain ⟨xs, _, hbranch⟩ := hkeys
    by_cases hfl : BitString.boundedBinaryValue num xs < num
    · simp only [decide_eq_true hfl, ↓reduceIte, ProbComp.eval_pure] at hbranch
      rw [PMF.mem_support_pure_iff] at hbranch
      rcases hbranch with ⟨rfl, _⟩
      simp
    · simp only [decide_eq_false hfl, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hbranch
      obtain ⟨⟨pkS, skS⟩, hkS, heq⟩ := hbranch
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte, ProbComp.eval_map,
        PMF.mem_support_map_iff, List.tail_cons, List.singleton_append] at hsig
      obtain ⟨sigS, hsS, rfl⟩ := hsig
      simp [S.verify_sign n pkS skS hkS msg sigS hsS]

private theorem dyadicAccept_eval_true (b num : ℕ) :
    ((BitString.uniformList b).map
      (fun xs => decide (BitString.boundedBinaryValue num xs < num))) true =
      ((min (2 ^ b) num : ℕ) : ENNReal) / (2 ^ b : ℕ) := by
  have hcomp : (BitString.uniformList b).map
        (fun xs => decide (BitString.boundedBinaryValue num xs < num)) =
      ((BitString.uniformList b).map (BitString.boundedBinaryValue num)).map
        (fun v => decide (v < num)) := by
    rw [PMF.map_comp]
    rfl
  rw [hcomp, BitString.uniformList_boundedBinaryValue num b, PMF.map_comp]
  simpa [Function.comp_def, min_lt_iff] using uniformFin_decide_lt (2 ^ b) num

/-- Exact `0`-query EUF-CMA success probability of `dyadicBrokenSig S b num` against
`zeroPairForger`: equals `(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` for every base scheme `S`. -/
theorem succProbability_eufCmaGame_dyadicBrokenSig (S : WordSignatureScheme) (b num κ : ℕ) :
    Game.succProbability
        (ProbComp.eval ((dyadicBrokenSig S b num).eufCmaGame zeroPairForger κ)) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by
  have hev : ProbComp.eval ((dyadicBrokenSig S b num).eufCmaGame zeroPairForger κ) =
      (BitString.uniformList b).map
        (fun xs => decide (BitString.boundedBinaryValue num xs < num)) := by
    simp only [WordSignatureScheme.eufCmaGame, dyadicBrokenSig, BitString.eval_sampleList,
      ProbComp.eval_bind, ProbComp.eval_pure, zeroPairForger,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.map]
    refine congrArg (PMF.bind _) (funext fun xs => ?_)
    by_cases hfl : BitString.boundedBinaryValue num xs < num
    · simp [hfl, PMF.pure_bind]
    · have hf1 : ∀ ws : List Bool, (false :: ws == [true]) = false := fun _ => rfl
      have hf2 : (none == some true) = false := rfl
      simp only [decide_eq_false hfl, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.singleton_append,
        List.getElem?_nil, hf1, hf2, Bool.and_false, Bool.false_and, Bool.false_or,
        List.contains_nil, Bool.not_false, Bool.true_and]
      have hconst : ((S.keyGen κ).eval.bind fun _ => PMF.pure false) = PMF.pure false :=
        PMF.bind_const _ _
      rw [hconst]
      simp [decide_eq_false hfl]
  have htrue := dyadicAccept_eval_true b num
  rw [← hev] at htrue
  ennreal_to_nnreal [Game.succProbability] at htrue
  simpa [Nat.cast_min] using htrue

/-- Exact `0`-query EUF-CMA success probability of `dyadicBrokenSig S b num` against
`tagForger j zeroPairForger`. -/
theorem succProbability_eufCmaGame_tagForger_dyadicBrokenSig {m : ℕ} (j : Fin m)
    (S : WordSignatureScheme) (b num κ : ℕ) :
    Game.succProbability
        (ProbComp.eval
          ((dyadicBrokenSig S b num).eufCmaGame (tagForger j zeroPairForger) κ)) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by
  have hsame : ProbComp.eval
        ((dyadicBrokenSig S b num).eufCmaGame (tagForger j zeroPairForger) κ) =
      ProbComp.eval ((dyadicBrokenSig S b num).eufCmaGame zeroPairForger κ) := by
    simp [WordSignatureScheme.eufCmaGame, tagForger, zeroPairForger, dyadicBrokenSig]
  rw [hsame, succProbability_eufCmaGame_dyadicBrokenSig]

/-- Forger wrapper targeting the `false`-branch base scheme `S` inside `dyadicBrokenSig S b num`:
prepends `false` to the input verification key, prepends `true` to each signing-oracle reply, and
strips the leading tag bit from the candidate signature. -/
def dyadicBranchForger (forger : Forger) : Forger :=
  fun κ pkS => do
    let out ← ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        (fun s => ([true] ++ s : List Bool)) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req)
      (forger κ ([false] ++ pkS))
    return (out.1, out.2.tail)

/-- `dyadicBranchForger` preserves uniform strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_dyadicBranchForger {forger : Forger}
    (hf : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPT (encProd encBits encBits) (dyadicBranchForger forger) := by
  obtain ⟨k, Control, _, machine, c, d, hrealize⟩ := hf.on.exists_halting_polyClock
  let input := encProd encUnary encBits
  let prepare : ℕ × List Bool → ℕ × List Bool := fun p => (p.1, [false] ++ p.2)
  let fuel (a : ℕ × List Bool) : ℕ := c * ((input (prepare a)).length + 1) ^ d
  let handler : Unit × List Bool → FunctionOracleComp Unit (List Bool) := fun req =>
    (fun s => ([true] ++ s : List Bool)) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req
  let capped (a : ℕ × List Bool) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
    (fun s => ([true] ++ s : List Bool)) <$>
      (List.take (fuel a) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req)
  have hpre : ComputableInPolyTime prepare input input := by
    dsimp only [prepare, input]
    realize_ppt
  have hfuel : ComputableInPolyTime fuel input encUnary := by
    have hfuel0 :
        ComputableInPolyTime (fun x => c * ((input x).length + 1) ^ d) input encUnary := by
      polytime
    exact hfuel0.comp hpre
  have hq : IsOraclePPTOn (encStatelessHandlerCall input encUnit) encBits
      (fun p : (ℕ × List Bool) × Unit × List Bool =>
        List.take (fuel p.1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) p.2) :=
    IsOraclePPTOn.query_take ()
      ((ComputableInPolyTime.snd encUnit encBits).comp
        (ComputableInPolyTime.snd input (encProd encUnit encBits)))
      (hfuel.comp (ComputableInPolyTime.fst input (encProd encUnit encBits)))
  have hsim := (IsOraclePPTOn.of_machine (input := input) machine c d).isOraclePPTOn_simulate
    (operationEncoding := encUnit) (handler := capped) (prepare := prepare) hpre
    (hq.map (output := encBits) (f := fun s => ([true] ++ s : List Bool)) (by realize_ppt))
  have huncapped :
      IsOraclePPTOn input (encProd encBits encBits)
        (fun a => ProbOracleComp.simulate handler (forger a.1 ([false] ++ a.2))) := by
    refine IsOraclePPTOn.iff_encoded.mpr
      (hsim.congr fun a State oracle s => ?_)
    change ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (capped a) (machine.runOracle (fuel a) (input (prepare a)))) s =
      ProbOracleComp.runWith oracle
        ((encProd encBits encBits) <$>
          ProbOracleComp.simulate handler (forger a.1 ([false] ++ a.2))) s
    have hstep : ProbOracleComp.simulate (capped a)
          (machine.runOracle (fuel a) (input (prepare a))) =
        ProbOracleComp.simulate handler (machine.runOracle (fuel a) (input (prepare a))) := by
      rw [machine.runOracle_eq_simulate_take, ProbOracleComp.simulate_simulate,
        ProbOracleComp.simulate_simulate]
      congr 1 with req
      simp only [capped, handler, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
        Functor.map_map]
      congr 1 with reply
      cases fuel a <;> simp [List.take_take]
    rw [hstep, ProbOracleComp.runWith_simulate, ← (hrealize (prepare a) State _ s).1,
      ← ProbOracleComp.runWith_map, ← ProbOracleComp.runWith_simulate, ProbOracleComp.simulate_map]
  have htail := ComputableInPolyTime.bitsTail
  exact IsOraclePPTOn.isOraclePPT
    ((huncapped.map (output := encProd encBits encBits) (f := fun out => (out.1, out.2.tail))
      (by realize_ppt)).of_eq fun _ => by
      simp only [dyadicBranchForger, handler, map_eq_bind_pure_comp]
      rfl)

/-- **General EUF-CMA upper bound for `dyadicBrokenSig S b num`:** for every `S` and every
forger `forger`, forging probability against `dyadicBrokenSig S b num` is bounded by
`(min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` plus the forging probability against `S` itself. When
`S.EUFCMA` holds and `0 < num < 2 ^ b`, every uniform oracle-PPT forger succeeds with probability
asymptotically bounded strictly below `1`. -/
theorem succProbability_eufCmaGame_dyadicBrokenSig_le (S : WordSignatureScheme) (b num : ℕ)
    (forger : Forger) (κ : ℕ) :
    Game.succProbability (ProbComp.eval ((dyadicBrokenSig S b num).eufCmaGame forger κ)) ≤
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) +
        Game.succProbability (ProbComp.eval (S.eufCmaGame (dyadicBranchForger forger) κ)) := by
  have hfalse :
      ProbComp.eval (do
        let keys ← S.keyGen κ
        let keys' := ([false] ++ keys.1, [false] ++ keys.2)
        let out ← (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbComp.unifFin k))
          ((dyadicBrokenSig S b num).signingOracle keys'.2))
          (forger κ keys'.1)).run []
        match out.1 with
        | (msg, sig) =>
          pure (!out.2.contains msg && (dyadicBrokenSig S b num).verify keys'.1 msg sig))
        true ≤ ProbComp.eval (S.eufCmaGame (dyadicBranchForger forger) κ) true := by
    simp only [WordSignatureScheme.eufCmaGame, dyadicBranchForger, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_pure]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨pkS, skS⟩ _ => ?_
    have hsimEq : ProbOracleComp.runWith
        (fun q st => ((dyadicBrokenSig S b num).signingOracle ([false] ++ skS) q st).eval)
        (forger κ ([false] ++ pkS)) [] =
        ProbOracleComp.runWith
          (fun q => ProbOracleComp.runWith (fun q st => (S.signingOracle skS q st).eval)
            ((fun s => ([true] ++ s : List Bool)) <$> ProbOracleComp.query q))
          (forger κ ([false] ++ pkS)) [] := by
      congr 1 with q st
      simp [WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, dyadicBrokenSig, PMF.map]
    rw [hsimEq]
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨⟨msg, sig⟩, log⟩ _ => ?_
    have hne : (false :: pkS == [true]) = false := beq_false_of_ne (by simp)
    simp only [PMF.pure_apply, dyadicBrokenSig, List.singleton_append, List.getElem?_cons_zero,
      List.tail_cons, hne, Bool.false_or, beq_self_eq_true, Bool.true_and]
    cases log.contains msg <;> cases sig[0]? == some true <;>
      cases S.verify pkS msg sig.tail <;> simp
  have hmain : ProbComp.eval ((dyadicBrokenSig S b num).eufCmaGame forger κ) true ≤
      ((min (2 ^ b) num : ℕ) : ENNReal) / (2 ^ b : ℕ) +
        ProbComp.eval (S.eufCmaGame (dyadicBranchForger forger) κ) true := by
    rw [WordSignatureScheme.eufCmaGame]
    have hkg : (dyadicBrokenSig S b num).keyGen κ = (BitString.sampleList b >>= fun xs =>
        if decide (BitString.boundedBinaryValue num xs < num) then pure ([true], [true])
        else S.keyGen κ >>= fun keys => pure ([false] ++ keys.1, [false] ++ keys.2)) := rfl
    rw [hkg, bind_assoc, ProbComp.eval_bind, BitString.eval_sampleList]
    refine (Probability.PMF.bind_apply_le_add_on_support (BitString.uniformList b)
      (g₁ := fun xs => PMF.pure (decide (BitString.boundedBinaryValue num xs < num)))
      (g₂ := fun _ => ProbComp.eval (S.eufCmaGame (dyadicBranchForger forger) κ)) true
      fun xs _ => ?_).trans_eq ?_
    · by_cases hfl : BitString.boundedBinaryValue num xs < num
      · simp only [hfl, decide_true, ↓reduceIte, PMF.pure_apply]
        exact (PMF.coe_le_one _ _).trans le_self_add
      · simpa only [hfl, decide_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
          PMF.pure_apply, Bool.true_eq_false, zero_add] using hfalse
    · congr 1
      · exact dyadicAccept_eval_true b num
      · simp [PMF.bind_const]
  ennreal_to_nnreal [Game.succProbability] at hmain
  simpa [Nat.cast_min] using hmain

private theorem dyadic_dummy_eligible_and_fit (m : ℕ) [NeZero m] (j : Fin m)
    (S : WordSignatureScheme) (b num : ℕ) :
    (jucSigPlainSource m (dyadicBrokenSig S b num) (jucSigPlainNetPort m)).Eligible
      (jucSigPlainNetPort m) (dummyAdversary 2 _ _) ∧
      (jucSigPlainSource m (dyadicBrokenSig S b num) (jucSigPlainNetPort m)).tester
        (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j zeroPairForger) := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 2 (jucSigPlainNetPort m),
    steadyAdversaryAdmissible_dummy 2 (jucSigPlainNetPort m)⟩, ?_,
    jucPlainForgerEnv_protocolCap m j (dyadicBrokenSig S b num) isOraclePPT_zeroPairForger⟩
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    (Machine.isReplyBounded_id (n := 2)
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)))

private theorem dyadic_advantage_zeroPairForger {m : ℕ} (j : Fin m) (S : WordSignatureScheme)
    (b num κ : ℕ)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR) :
    Game.advantage
      (sampled (exec (jucSigPlainProtocol m (dyadicBrokenSig S b num))
        (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j zeroPairForger)) (fun _ => pure []) κ)
      (sampled (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
        (jucPlainForgerEnv m j zeroPairForger)) (fun _ => pure []) κ) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by
  simpa only [ucDummyGame, ucGame, sampled, ProbComp.eval_pure, PMF.pure_bind,
    succProbability_eufCmaGame_tagForger_dyadicBrokenSig] using
    advantage_jucSigPlain_jucPlainForgerEnv m j (dyadicBrokenSig S b num) sim zeroPairForger κ []

/-- **Parameterized `< 1` and `= 1` separation against arbitrary `Within`:** for any dyadic
broken scheme `dyadicBrokenSig S b num` and any `Within` admitting
`⟨∅, jucPlainForgerEnv m j zeroPairForger, []⟩` at `(κ, r)`, every simulator `sim` fails
`Game.IndistinguishableWithin` whenever `ε κ r < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)`. -/
theorem not_jucSigPlain_indistinguishableWithin_dyadic {m b num κ : ℕ} (j : Fin m)
    (S : WordSignatureScheme) {Resource : Type*}
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR →
      Prop)
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hadmit : Within κ r ⟨∅, jucPlainForgerEnv m j zeroPairForger, []⟩)
    (hlt : ε κ r < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucSigPlainProtocol m (dyadicBrokenSig S b num)))
        (ucGame (fsig.multiSession (Fin m)).toProtocol sim) Within ε := by
  intro hind
  have hle := hind κ r ⟨∅, jucPlainForgerEnv m j zeroPairForger, []⟩ hadmit
  have heq := advantage_jucSigPlain_jucPlainForgerEnv m j (dyadicBrokenSig S b num) sim
    zeroPairForger κ []
  rw [heq, succProbability_eufCmaGame_tagForger_dyadicBrokenSig] at hle
  exact not_lt_of_ge hle hlt

/-- Statistical `PPTEnvBudget` separation for `dyadicBrokenSig S b num` against a concrete
designated simulator (`ConcreteWitness` refutation), for any `b, num, κ, budget` whose
`WithinPPTEnv` budget (covering `queries`, `reqLen`, `replyCap`, and `auxLen`) admits
`jucPlainForgerEnv m j zeroPairForger` with `ε κ budget < (min (2 ^ b) num : ℝ≥0) / 2 ^ b`. -/
theorem not_jucSigPlain_concreteWitness_ppt_dyadic (m : ℕ) [NeZero m] (j : Fin m)
    (S : WordSignatureScheme) (b num κ : ℕ) (minCap₁ minCap₂ : ℕ → ℕ)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (Φ : ℕ → PPTEnvBudget → PPTEnvBudget) (ε : ℕ → PPTEnvBudget → ℝ≥0)
    (budget : PPTEnvBudget)
    (hWithin : WithinPPTEnv (jucPartyPort m) (jucSigPlainNetPort m) κ budget
      (jucPlainForgerEnv m j zeroPairForger) (fun _ => pure []))
    (hmin : minCap₁ κ ≤ budget.replyCap)
    (hlt : ε κ budget < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ ConcreteWitness
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigPlainSource m (dyadicBrokenSig S b num) (jucSigPlainNetPort m)) minCap₁)
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigTarget m _ _) minCap₂)
        (jucSigPlainProtocol m (dyadicBrokenSig S b num)) (fsig.multiSession (Fin m)).toProtocol
        (dummyAdversary 2 _ _) sim Φ ε := by
  intro w
  have hfit := (dyadic_dummy_eligible_and_fit m j S b num).2
  have hle := w.bound κ budget ∅ (jucPlainForgerEnv m j zeroPairForger) (fun _ => pure [])
    ⟨hfit, hmin, hWithin⟩
  rw [dyadic_advantage_zeroPairForger j S b num κ sim] at hle
  exact not_lt_of_ge hle hlt

/-- **Parameterized `< 1` and `= 1` statistical `PPTEnvBudget` separation (`ConcreteEmulates`):**
no simulator achieves error `< (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` at `κ` against
`jucSigPlainProtocol m (dyadicBrokenSig S b num)` whenever `budget` accommodates
`jucPlainForgerEnv m j zeroPairForger` (`minCap₁ κ ≤ budget.replyCap` and `WithinPPTEnv` holds
for `queries ≥ 9`, `reqLen`, `replyCap`, and `auxLen`). -/
theorem not_jucSigPlain_concreteEmulates_ppt_dyadic (m : ℕ) [NeZero m] (j : Fin m)
    (S : WordSignatureScheme) (b num κ : ℕ) (minCap₁ minCap₂ : ℕ → ℕ)
    (Φ : ℕ → PPTEnvBudget → PPTEnvBudget) (ε : ℕ → PPTEnvBudget → ℝ≥0)
    (budget : PPTEnvBudget)
    (hWithin : WithinPPTEnv (jucPartyPort m) (jucSigPlainNetPort m) κ budget
      (jucPlainForgerEnv m j zeroPairForger) (fun _ => pure []))
    (hmin : minCap₁ κ ≤ budget.replyCap)
    (hlt : ε κ budget < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ ConcreteEmulates
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigPlainSource m (dyadicBrokenSig S b num) (jucSigPlainNetPort m)) minCap₁)
        (ConcreteProfile.ofPPTBudget (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigTarget m _ _) minCap₂)
        (jucSigPlainProtocol m (dyadicBrokenSig S b num)) (fsig.multiSession (Fin m)).toProtocol
        Φ ε := by
  intro hemu
  obtain ⟨hel, _⟩ := dyadic_dummy_eligible_and_fit m j S b num
  obtain ⟨sim, hw⟩ := hemu (dummyAdversary 2 _ _) hel
  exact not_jucSigPlain_concreteWitness_ppt_dyadic m j S b num κ minCap₁ minCap₂
    sim Φ ε budget hWithin hmin hlt hw

/-- **Parameterized `< 1` and `= 1` finite-control `RuntimeBudget` separation:** no simulator
achieves error `< (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)` at `(κ, budget)` against
`jucSigPlainProtocol m (dyadicBrokenSig S b num)` whenever `WithinRuntime` holds (covering the
finite-control PTM budgets `env` and `sampler`, `replyCap`, and `auxLen`). -/
theorem not_jucSigPlain_concreteEmulates_runtime_dyadic (m : ℕ) [NeZero m] (j : Fin m)
    (S : WordSignatureScheme) (b num κ : ℕ) (minCap₁ minCap₂ : ℕ → ℕ)
    (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0)
    (budget : RuntimeBudget)
    (hWithin : WithinRuntime (jucPartyPort m) (jucSigPlainNetPort m) κ budget
      (jucPlainForgerEnv m j zeroPairForger) (fun _ => pure []))
    (hmin : minCap₁ κ ≤ budget.replyCap)
    (hlt : ε κ budget < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ ConcreteEmulates
        (ConcreteProfile.ofRuntime (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigPlainSource m (dyadicBrokenSig S b num) (jucSigPlainNetPort m)) minCap₁)
        (ConcreteProfile.ofRuntime (jucPartyPort m) (jucSigPlainNetPort m)
          (jucSigTarget m _ _) minCap₂)
        (jucSigPlainProtocol m (dyadicBrokenSig S b num)) (fsig.multiSession (Fin m)).toProtocol
        Φ ε := by
  intro hemu
  obtain ⟨hel, hfit⟩ := dyadic_dummy_eligible_and_fit m j S b num
  obtain ⟨sim, hw⟩ := hemu (dummyAdversary 2 _ _) hel
  have hle := hw.bound κ budget ∅ (jucPlainForgerEnv m j zeroPairForger) (fun _ => pure [])
    ⟨hfit, hmin, hWithin⟩
  rw [dyadic_advantage_zeroPairForger j S b num κ sim] at hle
  exact not_lt_of_ge hle hlt

/-- **Asymptotic UC separation:** for every base scheme `S`, every `b`, and every `0 < num`,
`jucSigPlainProtocol m (dyadicBrokenSig S b num)` fails `Computational.EmulatesOn` against
`(fsig.multiSession (Fin m)).toProtocol` (since constant positive success probability
`(min (2 ^ b) num : ℝ≥0) / 2 ^ b > 0` is not negligible). -/
theorem not_jucSigPlain_emulatesOn_dyadic (m : ℕ) (S : WordSignatureScheme) (b num : ℕ)
    [NeZero m] (hpos : 0 < num) :
    ¬ Computational.EmulatesOn (jucPartyPort m) (jucSigPlainNetPort m)
        (jucSigPlainSource m (dyadicBrokenSig S b num) (jucSigPlainNetPort m))
        (jucSigTarget m _ _)
        (jucSigPlainProtocol m (dyadicBrokenSig S b num))
        (fsig.multiSession (Fin m)).toProtocol := by
  intro hemu
  have hneg := eufCmaOnTagged_of_jucSigPlain_emulatesOn m (dyadicBrokenSig S b num) hemu
    0 zeroPairForger isOraclePPT_zeroPairForger
  have hc : ∀ κ, Game.succProbability (ProbComp.eval
      ((dyadicBrokenSig S b num).eufCmaGame (tagForger (0 : Fin m) zeroPairForger) κ)) =
      (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) :=
    succProbability_eufCmaGame_tagForger_dyadicBrokenSig 0 S b num
  have hconst : Negligible (fun _ : ℕ => (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) := by
    simpa only [hc] using hneg
  have hgt : 0 < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0) := by positivity
  exact Cslib.Crypto.not_negligible_const (ne_of_gt hgt) hconst

end Cslib.Crypto.Protocols.UC
