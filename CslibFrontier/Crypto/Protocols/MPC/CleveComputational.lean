/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.CleveComputational.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Computational Cleve Coin-Flipping Impossibility (Two-Party and Multiparty)

This module completes the computational impossibility theorems of [Cleve1986]
(Sections 2.2 and 3.1–3.2, pp. 365–368) on top of the model and uniform PPT strategy certificates
in `CslibFrontier.Crypto.Protocols.MPC.CleveComputational.Basic`:

1. **Two-party operational equivalence and impossibility ([Cleve1986], Section 2.2, pp. 365–367):**
   bridges `cleveFaultyA` and `cleveFaultyB` to `TwoPartyCoinFlip (2 * S.rounds n)`, proving the
   quantitative `(agree - 1 / 2) / (4 * S.rounds n + 1)` fail-stop bias lower bound
   (`cleve_twoParty_bias_lower_bound`) and asymptotic impossibility
   (`cleve_twoParty_impossibility`).
2. **Multiparty computational reduction and impossibility ([Cleve1986], Sections 3.1–3.2,
   pp. 367–368):** models fixed-`m` subset-shared-channel bit-selection schemes
   (`MultiBitSelectionScheme m`), simulates any two-coalition partition `side : Fin m → Fin 2` as a
   two-party `BitSelectionScheme` (`twoPartyOfMulti`) without exposing honest-only private channels,
   certifies uniform strict PPT (`isPPT_twoPartyOfMulti`), and derives the quantitative multiparty
   bias bound (`cleve_multiparty_partition_bias`) together with asymptotic impossibility against
   `⌈m / 2⌉` corruptions (`cleve_multiparty_half_impossibility`) and exact `n = 2 * t` with `t`
   corruptions (`cleve_multiparty_two_t_impossibility`).

## Scope and comparison with [Cleve1986]

* Two-party security (`BitSelectionScheme.IsSecure`) and multiparty coalition security
  (`MultiBitSelectionScheme.IsCoalitionSecure`) quantify over uniform strict PPT `FaultyParty`
  adversaries with polynomially bounded advice length (realizing the non-uniform poly-time faulty
  processors of [Cleve1986], pp. 365, 368).
* `MultiBitSelectionScheme m` fixes the number of parties `m : ℕ` and the per-round channel
  schedule `roundSteps : List (Fin m × (Fin m → Bool))` (matching Cleve's constant-`s` case on
  p. 367 and `n = 2 * t`, with denominator `4 * M.rounds n * M.roundSteps.length + 1` matching
  `4 * r(n) * s(n) * c(n) + 1` on p. 368).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.MultiBitSelectionScheme`,
  `.MultiBitSelectionScheme.IsPPT`: fixed-`m` subset-shared-channel computational schemes and their
  uniform PPT certificates.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.execMultiStep`, `.execMultiRounds`,
  `.MultiBitSelectionScheme.honestRun`, `.IsEpsConsistent`, `.IsCoalitionSecure`: multiparty
  execution, `ε`-consistency, and coalition-`t` computational security.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.coalitionInit`, `.coalitionParty`,
  `.twoPartyOfMulti`: two-coalition simulation preserving private honest-only channels.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_twoParty_ref_bias_lower_bound`,
  `.cleve_twoParty_bias_lower_bound`, `.cleve_twoParty_impossibility`: two-party reference-`p`
  and fair-coin quantitative bias bounds and asymptotic impossibility.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.isPPT_twoPartyOfMulti`,
  `.honestRun_twoPartyOfMulti_agree`: uniform strict PPT certificate and honest agreement
  preservation for the simulated two-coalition scheme.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_multiparty_partition_bias`,
  `.cleve_multiparty_half_impossibility`, `.cleve_multiparty_two_t_impossibility`: multiparty
  quantitative bias bound and asymptotic impossibility for `⌈m / 2⌉` (`m ≥ 2`) and `n = 2 * t`
  (`t ≥ 1`) corruptions.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2 and 3.1–3.2, pp. 364–368.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal

/-! ### Operational equivalence with half-round quit execution -/

private def execRoundsQuit (A B : InteractiveParty) (n : ℕ) (corrupt : Fin 2) :
    ℕ → ℕ → ℕ → A.State → B.State → A.State × B.State
  | _, 0, _, stA, stB => (stA, stB)
  | j, k + 1, q, stA, stB =>
    let (stA₁, msgAB) := if q = 0 ∧ corrupt = 0 then (stA, []) else A.send n j stA
    let stB₁ := B.recv n j stB msgAB
    let (stB₂, msgBA) := if q ≤ 1 ∧ corrupt = 1 then (stB₁, []) else B.send n j stB₁
    let stA₂ := A.recv n j stA₁ msgBA
    execRoundsQuit A B n corrupt (j + 1) k (q - 2) stA₂ stB₂

private theorem execRoundsQuit_ge (A B : InteractiveParty) (n : ℕ) (corrupt : Fin 2) :
    ∀ (rem j q : ℕ) (stA : A.State) (stB : B.State), 2 * rem ≤ q →
      execRoundsQuit A B n corrupt j rem q stA stB = execRounds A B n j rem stA stB
  | 0, _, _, _, _, _ => rfl
  | k + 1, j, q, stA, stB, hq => by
    have hq0 : q ≠ 0 := by omega
    have hq1 : ¬ q ≤ 1 := by omega
    simp only [execRoundsQuit, execRounds, hq0, hq1, false_and, ↓reduceIte]
    exact execRoundsQuit_ge A B n corrupt k (j + 1) (q - 2) _ _ (by omega)

private theorem execRoundsQuit_zero_fst (A B : InteractiveParty) (n : ℕ) :
    ∀ (rem j : ℕ) (stA : A.State) (stB : B.State),
      (execRoundsQuit A B n 1 j rem 0 stA stB).1 = localDefaultRunA A n j rem stA
  | 0, _, _, _ => rfl
  | k + 1, j, stA, stB => by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [execRoundsQuit, localDefaultRunA, h10, and_false, ↓reduceIte, Nat.zero_le,
      and_true, Nat.zero_sub]
    exact execRoundsQuit_zero_fst A B n k (j + 1) _ _

private theorem execRoundsQuit_zero_snd (A B : InteractiveParty) (n : ℕ) :
    ∀ (rem j : ℕ) (stA : A.State) (stB : B.State),
      (execRoundsQuit A B n 0 j rem 0 stA stB).2 = localDefaultRunB B n j rem stB
  | 0, _, _, _ => rfl
  | k + 1, j, stA, stB => by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [execRoundsQuit, localDefaultRunB, h01, and_false, ↓reduceIte, and_true,
      Nat.zero_sub]
    exact execRoundsQuit_zero_snd A B n k (j + 1) _ _

private theorem execRoundsQuit_even_fst (A B : InteractiveParty) (n : ℕ) :
    ∀ (rem j t : ℕ) (stA : A.State) (stB : B.State),
      (execRoundsQuit A B n 1 j rem (2 * t + 1) stA stB).1 =
        (execRoundsQuit A B n 1 j rem (2 * t) stA stB).1
  | 0, _, _, _, _ => rfl
  | k + 1, j, 0, stA, stB => by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [execRoundsQuit, Nat.mul_zero, Nat.zero_add, h10, and_false, ↓reduceIte,
      le_refl, Nat.zero_le, and_true, Nat.zero_sub]
  | k + 1, j, t + 1, stA, stB => by
    have h1 : ¬ 2 * (t + 1) + 1 ≤ 1 := by omega
    have h2 : ¬ 2 * (t + 1) ≤ 1 := by omega
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [execRoundsQuit, h10, and_false, h1, h2, false_and, ↓reduceIte]
    rw [show 2 * (t + 1) + 1 - 2 = 2 * t + 1 by omega, show 2 * (t + 1) - 2 = 2 * t by omega]
    exact execRoundsQuit_even_fst A B n k (j + 1) t _ _

private theorem execRoundsQuit_odd_snd (A B : InteractiveParty) (n : ℕ) :
    ∀ (rem j t : ℕ) (stA : A.State) (stB : B.State),
      (execRoundsQuit A B n 0 j rem (2 * t + 2) stA stB).2 =
        (execRoundsQuit A B n 0 j rem (2 * t + 1) stA stB).2
  | 0, _, _, _, _ => rfl
  | k + 1, j, 0, stA, stB => by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h2 : (2 : ℕ) ≠ 0 := by decide
    have h1 : (1 : ℕ) ≠ 0 := by decide
    simp only [execRoundsQuit, Nat.mul_zero, Nat.zero_add, h01, and_false, h2, h1, false_and,
      ↓reduceIte]
  | k + 1, j, t + 1, stA, stB => by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h1 : 2 * (t + 1) + 2 ≠ 0 := by omega
    have h2 : 2 * (t + 1) + 1 ≠ 0 := by omega
    simp only [execRoundsQuit, h01, and_false, h1, h2, false_and, ↓reduceIte]
    rw [show 2 * (t + 1) + 2 - 2 = 2 * t + 2 by omega,
      show 2 * (t + 1) + 1 - 2 = 2 * t + 1 by omega]
    exact execRoundsQuit_odd_snd A B n k (j + 1) t _ _

private theorem execRounds_cleveFaultyA_quit_snd (S : BitSelectionScheme) (n : ℕ)
    (adv : AbortAdvice) :
    ∀ (rem j : ℕ) (stA : S.partyA.State) (stB : S.partyB.State),
      (execRounds ((cleveFaultyA S).withAdvice adv) S.partyB n j rem ⟨adv, true, stA⟩ stB).2 =
        (execRoundsQuit S.partyA S.partyB n 0 j rem 0 stA stB).2
  | 0, _, _, _ => rfl
  | k + 1, j, stA, stB => by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hs : ((cleveFaultyA S).withAdvice adv).send n j ⟨adv, true, stA⟩ =
        (⟨adv, true, stA⟩, []) := rfl
    have hr : ∀ msg, ((cleveFaultyA S).withAdvice adv).recv n j ⟨adv, true, stA⟩ msg =
        ⟨adv, true, stA⟩ := fun _ => rfl
    simp only [execRounds, execRoundsQuit, hs, hr, h01, and_false, and_true, ↓reduceIte,
      Nat.zero_sub]
    rw [execRounds_cleveFaultyA_quit_snd, execRoundsQuit_zero_snd, execRoundsQuit_zero_snd]

private theorem execRounds_cleveFaultyB_quit_fst (S : BitSelectionScheme) (n : ℕ)
    (adv : AbortAdvice) :
    ∀ (rem j : ℕ) (stA : S.partyA.State) (stB : S.partyB.State),
      (execRounds S.partyA ((cleveFaultyB S).withAdvice adv) n j rem stA ⟨adv, true, stB⟩).1 =
        (execRoundsQuit S.partyA S.partyB n 1 j rem 0 stA stB).1
  | 0, _, _, _ => rfl
  | k + 1, j, stA, stB => by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hs : ((cleveFaultyB S).withAdvice adv).send n j ⟨adv, true, stB⟩ =
        (⟨adv, true, stB⟩, []) := rfl
    have hr : ∀ msg, ((cleveFaultyB S).withAdvice adv).recv n j ⟨adv, true, stB⟩ msg =
        ⟨adv, true, stB⟩ := fun _ => rfl
    simp only [execRounds, execRoundsQuit, hs, hr, h10, and_false, Nat.zero_le, and_true,
      ↓reduceIte, Nat.zero_sub]
    rw [execRounds_cleveFaultyB_quit_fst, execRoundsQuit_zero_fst, execRoundsQuit_zero_fst]

private theorem execRounds_succ_snd {pA pB : InteractiveParty} {n j rem : ℕ}
    {stA stA₁ stA₂ : pA.State} {stB : pB.State} {msgA : List Bool}
    (hsend : pA.send n j stA = (stA₁, msgA))
    (hrecv : pA.recv n j stA₁ (pB.send n j (pB.recv n j stB msgA)).2 = stA₂) :
    (execRounds pA pB n j (rem + 1) stA stB).2 =
      (execRounds pA pB n (j + 1) rem stA₂ (pB.send n j (pB.recv n j stB msgA)).1).2 := by
  change (execRounds pA pB n (j + 1) rem
    (pA.recv n j (pA.send n j stA).1 (pB.send n j (pB.recv n j stB (pA.send n j stA).2)).2)
    (pB.send n j (pB.recv n j stB (pA.send n j stA).2)).1).2 = _
  rw [hsend, hrecv]

private theorem execRounds_succ_fst {pA pB : InteractiveParty} {n j rem : ℕ}
    {stA : pA.State} {stB stB₁ stB₂ : pB.State} {msgB : List Bool}
    (hrecv : pB.recv n j stB (pA.send n j stA).2 = stB₁)
    (hsend : pB.send n j stB₁ = (stB₂, msgB)) :
    (execRounds pA pB n j (rem + 1) stA stB).1 =
      (execRounds pA pB n (j + 1) rem (pA.recv n j (pA.send n j stA).1 msgB) stB₂).1 := by
  change (execRounds pA pB n (j + 1) rem
    (pA.recv n j (pA.send n j stA).1
      (pB.send n j (pB.recv n j stB (pA.send n j stA).2)).2)
    (pB.send n j (pB.recv n j stB (pA.send n j stA).2)).1).1 = _
  rw [hrecv, hsend]

private theorem execRounds_cleveFaultyA_cond_snd (S : BitSelectionScheme) (n : ℕ) (trigger : Bool) :
    ∀ (rem j t : ℕ) (stA : S.partyA.State) (stB : S.partyB.State),
      j + rem = S.rounds n →
      let adv : AbortAdvice := ⟨true, j + t, trigger⟩
      (execRounds ((cleveFaultyA S).withAdvice adv) S.partyB n j rem ⟨adv, false, stA⟩ stB).2 =
        if S.partyA.output n (execRoundsQuit S.partyA S.partyB n 1 j rem (2 * t) stA stB).1 =
            trigger then
          (execRoundsQuit S.partyA S.partyB n 0 j rem (2 * t) stA stB).2
        else
          (execRoundsQuit S.partyA S.partyB n 0 j rem (2 * t + 1) stA stB).2
  | 0, _, _, _, _, _ => by
    dsimp only [execRounds, execRoundsQuit]
    exact (ite_self _).symm
  | k + 1, j, 0, stA, stB, hsum => by
    let adv : AbortAdvice := ⟨true, j, trigger⟩
    have hrem : S.rounds n - j = k + 1 := by omega
    have hrT : ∀ s msg, ((cleveFaultyA S).withAdvice adv).recv n j ⟨adv, true, s⟩ msg =
        ⟨adv, true, s⟩ := fun _ _ => rfl
    have hsend : ((cleveFaultyA S).withAdvice adv).send n j ⟨adv, false, stA⟩ =
        if S.partyA.output n (execRoundsQuit S.partyA S.partyB n 1 j (k + 1) 0 stA stB).1 =
            trigger then
          (⟨adv, true, stA⟩, [])
        else (⟨adv, true, (S.partyA.send n j stA).1⟩, (S.partyA.send n j stA).2) := by
      simp only [FaultyParty.withAdvice, cleveFaultyA, cleveFaultyWith, adv, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, hrem, beq_iff_eq]
      rw [← execRoundsQuit_zero_fst S.partyA S.partyB n (k + 1) j stA stB]
    dsimp only
    rw [show j + 0 = j from Nat.add_zero j]
    by_cases hdec :
        S.partyA.output n (execRoundsQuit S.partyA S.partyB n 1 j (k + 1) 0 stA stB).1 = trigger
    · simp only [hdec, ↓reduceIte] at hsend ⊢
      refine (execRounds_succ_snd hsend (hrT _ _)).trans ?_
      rw [execRounds_cleveFaultyA_quit_snd]
      simp only [Nat.mul_zero, execRoundsQuit, show (0 : Fin 2) ≠ 1 by decide, and_false, and_true,
        ↓reduceIte, Nat.zero_sub]
      rw [execRoundsQuit_zero_snd, execRoundsQuit_zero_snd]
    · simp only [hdec, ↓reduceIte] at hsend ⊢
      refine (execRounds_succ_snd hsend (hrT _ _)).trans ?_
      rw [execRounds_cleveFaultyA_quit_snd]
      simp only [Nat.mul_zero, Nat.zero_add, execRoundsQuit, show (1 : ℕ) ≠ 0 by decide, false_and,
        show (0 : Fin 2) ≠ 1 by decide, and_false, ↓reduceIte]
      rw [show (1 : ℕ) - 2 = 0 from rfl, execRoundsQuit_zero_snd, execRoundsQuit_zero_snd]
  | k + 1, j, t + 1, stA, stB, hsum => by
    let adv : AbortAdvice := ⟨true, j + (t + 1), trigger⟩
    have hne : (j == j + (t + 1)) = false := beq_false_of_ne (by omega)
    have hsend : ((cleveFaultyA S).withAdvice adv).send n j ⟨adv, false, stA⟩ =
        (⟨adv, false, (S.partyA.send n j stA).1⟩, (S.partyA.send n j stA).2) := by
      simp only [FaultyParty.withAdvice, cleveFaultyA, cleveFaultyWith, adv, Bool.false_eq_true,
        ↓reduceIte, hne]
    have hrecv : ((cleveFaultyA S).withAdvice adv).recv n j
          ⟨adv, false, (S.partyA.send n j stA).1⟩
          (S.partyB.send n j (S.partyB.recv n j stB (S.partyA.send n j stA).2)).2 =
        ⟨adv, false, S.partyA.recv n j (S.partyA.send n j stA).1
          (S.partyB.send n j (S.partyB.recv n j stB (S.partyA.send n j stA).2)).2⟩ := rfl
    dsimp only
    refine (execRounds_succ_snd hsend hrecv).trans ?_
    simp only [execRoundsQuit, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      show 2 * (t + 1) ≠ 0 by omega, show ¬ 2 * (t + 1) ≤ 1 by omega,
      show 2 * (t + 1) + 1 ≠ 0 by omega, false_and, and_false, ↓reduceIte]
    rw [show 2 * (t + 1) - 2 = 2 * t by omega, show 2 * (t + 1) + 1 - 2 = 2 * t + 1 by omega]
    dsimp only [adv]
    have hadv : (⟨true, (j + 1) + t, trigger⟩ : AbortAdvice) = ⟨true, j + (t + 1), trigger⟩ := by
      congr 1
      omega
    exact hadv ▸ execRounds_cleveFaultyA_cond_snd S n trigger k (j + 1) t _ _ (by omega)

private theorem execRounds_cleveFaultyB_cond_fst (S : BitSelectionScheme) (n : ℕ) (trigger : Bool) :
    ∀ (rem j t : ℕ) (stA : S.partyA.State) (stB : S.partyB.State),
      j + rem = S.rounds n →
      let adv : AbortAdvice := ⟨true, j + t, trigger⟩
      (execRounds S.partyA ((cleveFaultyB S).withAdvice adv) n j rem stA ⟨adv, false, stB⟩).1 =
        if S.partyB.output n (execRoundsQuit S.partyA S.partyB n 0 j rem (2 * t + 1) stA stB).2 =
            trigger then
          (execRoundsQuit S.partyA S.partyB n 1 j rem (2 * t + 1) stA stB).1
        else
          (execRoundsQuit S.partyA S.partyB n 1 j rem (2 * t + 2) stA stB).1
  | 0, _, _, _, _, _ => by
    dsimp only [execRounds, execRoundsQuit]
    exact (ite_self _).symm
  | k + 1, j, 0, stA, stB, hsum => by
    let adv : AbortAdvice := ⟨true, j, trigger⟩
    have hrem : S.rounds n - (j + 1) = k := by omega
    have hq0 : (execRoundsQuit S.partyA S.partyB n 0 j (k + 1) 1 stA stB).2 =
        localDefaultRunB S.partyB n (j + 1) k
          (S.partyB.send n j (S.partyB.recv n j stB (S.partyA.send n j stA).2)).1 := by
      simp only [execRoundsQuit, show (1 : ℕ) ≠ 0 by decide, false_and,
        show (0 : Fin 2) ≠ 1 by decide, and_false, ↓reduceIte]
      exact execRoundsQuit_zero_snd S.partyA S.partyB n k (j + 1) _ _
    have hsend : ((cleveFaultyB S).withAdvice adv).send n j
          ⟨adv, false, S.partyB.recv n j stB (S.partyA.send n j stA).2⟩ =
        if S.partyB.output n (execRoundsQuit S.partyA S.partyB n 0 j (k + 1) 1 stA stB).2 =
            trigger then
          (⟨adv, true, S.partyB.recv n j stB (S.partyA.send n j stA).2⟩, [])
        else
          let p := S.partyB.send n j (S.partyB.recv n j stB (S.partyA.send n j stA).2)
          (⟨adv, true, p.1⟩, p.2) := by
      simp only [FaultyParty.withAdvice, cleveFaultyB, cleveFaultyWith, adv, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, hrem, beq_iff_eq]
      rw [← hq0]
    dsimp only
    rw [show j + 0 = j from Nat.add_zero j]
    by_cases hdec :
        S.partyB.output n (execRoundsQuit S.partyA S.partyB n 0 j (k + 1) 1 stA stB).2 = trigger
    · simp only [hdec, ↓reduceIte] at hsend ⊢
      refine (execRounds_succ_fst rfl hsend).trans ?_
      rw [execRounds_cleveFaultyB_quit_fst]
      simp only [Nat.mul_zero, Nat.zero_add, execRoundsQuit, show (1 : Fin 2) ≠ 0 by decide,
        and_false, le_refl, and_true, ↓reduceIte]
    · simp only [hdec, ↓reduceIte] at hsend ⊢
      refine (execRounds_succ_fst rfl hsend).trans ?_
      rw [execRounds_cleveFaultyB_quit_fst]
      simp only [Nat.mul_zero, Nat.zero_add, execRoundsQuit, show (1 : Fin 2) ≠ 0 by decide,
        and_false, show ¬ (2 : ℕ) ≤ 1 by decide, false_and, ↓reduceIte, Nat.sub_self]
  | k + 1, j, t + 1, stA, stB, hsum => by
    let adv : AbortAdvice := ⟨true, j + (t + 1), trigger⟩
    have hne : (j == j + (t + 1)) = false := beq_false_of_ne (by omega)
    have hsend : ((cleveFaultyB S).withAdvice adv).send n j
          ⟨adv, false, S.partyB.recv n j stB (S.partyA.send n j stA).2⟩ =
        (⟨adv, false, (S.partyB.send n j (S.partyB.recv n j stB (S.partyA.send n j stA).2)).1⟩,
         (S.partyB.send n j (S.partyB.recv n j stB (S.partyA.send n j stA).2)).2) := by
      simp only [FaultyParty.withAdvice, cleveFaultyB, cleveFaultyWith, adv, Bool.false_eq_true,
        ↓reduceIte, hne]
    dsimp only
    refine (execRounds_succ_fst rfl hsend).trans ?_
    simp only [execRoundsQuit, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      show 2 * (t + 1) + 1 ≠ 0 by omega, show ¬ 2 * (t + 1) + 1 ≤ 1 by omega,
      show ¬ 2 * (t + 1) + 2 ≤ 1 by omega, false_and, and_false, ↓reduceIte]
    rw [show 2 * (t + 1) + 1 - 2 = 2 * t + 1 by omega,
      show 2 * (t + 1) + 2 - 2 = 2 * t + 2 by omega]
    dsimp only [adv]
    have hadv : (⟨true, (j + 1) + t, trigger⟩ : AbortAdvice) = ⟨true, j + (t + 1), trigger⟩ := by
      congr 1
      omega
    exact hadv ▸ execRounds_cleveFaultyB_cond_fst S n trigger k (j + 1) t _ _ (by omega)

/-! ### Bridge to `TwoPartyCoinFlip` and two-party computational impossibility -/

private noncomputable def twoPartyCoinFlipOfScheme (S : BitSelectionScheme) (n : ℕ) :
    TwoPartyCoinFlip (2 * S.rounds n) :=
  TwoPartyCoinFlip.ofProbComp (S.partyA.init n) (S.partyB.init n)
    (fun t => if t.val % 2 = 0 then 0 else 1)
    (fun t pair => S.partyA.output n
      (execRoundsQuit S.partyA S.partyB n 1 0 (S.rounds n) t.val pair.1 pair.2).1)
    (fun t pair => S.partyB.output n
      (execRoundsQuit S.partyA S.partyB n 0 0 (S.rounds n) t.val pair.1 pair.2).2)
    ⟨fun stA => S.partyA.output n (localDefaultRunA S.partyA n 0 (S.rounds n) stA),
      fun stA stB => by
        simp only [Fin.val_zero]
        rw [execRoundsQuit_zero_fst]⟩
    ⟨fun stB => S.partyB.output n (localDefaultRunB S.partyB n 0 (S.rounds n) stB),
      fun stA stB => by
        simp only [Fin.val_zero]
        rw [execRoundsQuit_zero_snd]⟩
    (fun t hs pair => by
      have heven : t.val % 2 = 0 := by
        by_contra h
        simp [h] at hs
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show t.val = 2 * (t.val / 2) by omega, execRoundsQuit_even_fst])
    (fun t hs pair => by
      have hodd : t.val % 2 = 1 := by
        by_contra h
        have heven : t.val % 2 = 0 := by omega
        simp [heven] at hs
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show t.val = 2 * (t.val / 2) + 1 by omega,
        show 2 * (t.val / 2) + 1 + 1 = 2 * (t.val / 2) + 2 by omega, execRoundsQuit_odd_snd])

private theorem disagreeProb_ofScheme (S : BitSelectionScheme) (n : ℕ) :
    (twoPartyCoinFlipOfScheme S n).disagreeProb =
      1 - (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal := by
  rw [twoPartyCoinFlipOfScheme, TwoPartyCoinFlip.disagreeProb_ofProbComp]
  simp only [Fin.val_last]
  have h1 : (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 ≠ ab.2)) true).toReal =
      1 - (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal := by
    simp only [ne_eq, decide_not, map_not_true]
    ennreal_to_real
  rw [← h1]
  congr 2
  simp only [BitSelectionScheme.honestRun, execInteractive, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def,
    execRoundsQuit_ge _ _ _ _ _ _ _ _ _ le_rfl]
  rfl

private theorem map_eq_of_pointwise {α β : Type} (μA : PMF α) (μB : PMF β)
    (f g : α × β → Bool) (hfg : ∀ a b, f (a, b) = g (a, b)) :
    (μA.bind fun a => μB.map (a, ·)).map f =
      μA.bind fun a => μB.bind fun b => PMF.pure (g (a, b)) := by
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  exact congrArg (PMF.bind μA) (funext fun a =>
    congrArg (PMF.bind μB) (funext fun b => congrArg PMF.pure (hfg a b)))

private theorem prob_eval_map_eq_of_pointwise {α β : Type} (μA : PMF α) (μB : PMF β)
    (f : α × β → Bool) (g : α → β → Bool) (μOut : PMF Bool)
    (hfg : ∀ a b, f (a, b) = g a b)
    (hOut : μOut = μA.bind fun a => μB.bind fun b => PMF.pure (g a b)) :
    (((μA.bind fun a => μB.map (a, ·)).map f) true).toReal = (μOut true).toReal := by
  rw [hOut, map_eq_of_pointwise μA μB f (fun p => g p.1 p.2) hfg]

private theorem prob_cleveFaultyA_of_init (S : BitSelectionScheme) (n : ℕ)
    (P : InteractiveParty) (g : S.partyA.State → P.State)
    (hinit : ProbComp.eval (P.init n) = (ProbComp.eval (S.partyA.init n)).map g)
    (f : S.partyA.State × S.partyB.State → Bool)
    (h : ∀ stA stB, f (stA, stB) =
      S.partyB.output n (execRounds P S.partyB n 0 (S.rounds n) (g stA) stB).2) :
    (((ProbComp.eval (S.partyA.init n)).bind fun stA =>
        (ProbComp.eval (S.partyB.init n)).map (stA, ·)).map f true).toReal =
      ((PMF.map Prod.snd (ProbComp.eval (execInteractive P S.partyB (S.rounds n) n)))
        true).toReal := by
  refine prob_eval_map_eq_of_pointwise _ _ f _ _ h ?_
  simp only [execInteractive, ProbComp.eval_bind, ProbComp.eval_pure, hinit,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem prob_cleveFaultyA_eq (S : BitSelectionScheme) (n : ℕ) (adv : AbortAdvice)
    (f : S.partyA.State × S.partyB.State → Bool)
    (h : ∀ stA stB, f (stA, stB) =
      S.partyB.output n (execRounds ((cleveFaultyA S).withAdvice adv) S.partyB n 0 (S.rounds n)
        ⟨adv, !adv.isCond, stA⟩ stB).2) :
    (((ProbComp.eval (S.partyA.init n)).bind fun stA =>
        (ProbComp.eval (S.partyB.init n)).map (stA, ·)).map f true).toReal =
      ((PMF.map Prod.snd (ProbComp.eval
        (execInteractive ((cleveFaultyA S).withAdvice adv) S.partyB (S.rounds n) n)))
          true).toReal :=
  prob_cleveFaultyA_of_init S n ((cleveFaultyA S).withAdvice adv)
    (fun st => ⟨adv, !adv.isCond, st⟩) (ProbComp.eval_map _ _) f h

private theorem prob_cleveFaultyB_of_init (S : BitSelectionScheme) (n : ℕ)
    (P : InteractiveParty) (g : S.partyB.State → P.State)
    (hinit : ProbComp.eval (P.init n) = (ProbComp.eval (S.partyB.init n)).map g)
    (f : S.partyA.State × S.partyB.State → Bool)
    (h : ∀ stA stB, f (stA, stB) =
      S.partyA.output n (execRounds S.partyA P n 0 (S.rounds n) stA (g stB)).1) :
    (((ProbComp.eval (S.partyA.init n)).bind fun stA =>
        (ProbComp.eval (S.partyB.init n)).map (stA, ·)).map f true).toReal =
      ((PMF.map Prod.fst (ProbComp.eval (execInteractive S.partyA P (S.rounds n) n)))
        true).toReal := by
  refine prob_eval_map_eq_of_pointwise _ _ f _ _ h ?_
  simp only [execInteractive, ProbComp.eval_bind, ProbComp.eval_pure, hinit,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem prob_cleveFaultyB_eq (S : BitSelectionScheme) (n : ℕ) (adv : AbortAdvice)
    (f : S.partyA.State × S.partyB.State → Bool)
    (h : ∀ stA stB, f (stA, stB) =
      S.partyA.output n (execRounds S.partyA ((cleveFaultyB S).withAdvice adv) n 0 (S.rounds n)
        stA ⟨adv, !adv.isCond, stB⟩).1) :
    (((ProbComp.eval (S.partyA.init n)).bind fun stA =>
        (ProbComp.eval (S.partyB.init n)).map (stA, ·)).map f true).toReal =
      ((PMF.map Prod.fst (ProbComp.eval
        (execInteractive S.partyA ((cleveFaultyB S).withAdvice adv) (S.rounds n) n)))
          true).toReal :=
  prob_cleveFaultyB_of_init S n ((cleveFaultyB S).withAdvice adv)
    (fun st => ⟨adv, !adv.isCond, st⟩) (ProbComp.eval_map _ _) f h

private theorem cleve_twoParty_strategy_bias (S : BitSelectionScheme) (n : ℕ)
    (strat : AbortStrategy (2 * S.rounds n)) :
    ∃ adv : AbortAdvice, adv.target ≤ S.rounds n ∧
      (0 < S.rounds n → adv.target < S.rounds n) ∧
      ((twoPartyCoinFlipOfScheme S n).abortProb strat =
        ((PMF.map Prod.snd (ProbComp.eval
          (execInteractive ((cleveFaultyA S).withAdvice adv) S.partyB (S.rounds n) n)))
            true).toReal ∨
       (twoPartyCoinFlipOfScheme S n).abortProb strat =
        ((PMF.map Prod.fst (ProbComp.eval
          (execInteractive S.partyA ((cleveFaultyB S).withAdvice adv) (S.rounds n) n)))
            true).toReal) := by
  let P := twoPartyCoinFlipOfScheme S n
  cases strat with
  | abortInitial corrupt =>
    fin_cases corrupt
    · refine ⟨⟨false, 0, false⟩, Nat.zero_le _, id, Or.inl ?_⟩
      change P.abortProb (.abortInitial 0) = _
      rw [show P.abortProb (.abortInitial 0) = _ from TwoPartyCoinFlip.abortProb_ofProbComp ..]
      exact prob_cleveFaultyA_eq S n ⟨false, 0, false⟩ _ fun stA stB =>
        (congrArg (S.partyB.output n)
          (execRounds_cleveFaultyA_quit_snd S n ⟨false, 0, false⟩ (S.rounds n) 0 stA stB)).symm
    · refine ⟨⟨false, 0, false⟩, Nat.zero_le _, id, Or.inr ?_⟩
      change P.abortProb (.abortInitial 1) = _
      rw [show P.abortProb (.abortInitial 1) = _ from TwoPartyCoinFlip.abortProb_ofProbComp ..]
      exact prob_cleveFaultyB_eq S n ⟨false, 0, false⟩ _ fun stA stB =>
        (congrArg (S.partyA.output n)
          (execRounds_cleveFaultyB_quit_fst S n ⟨false, 0, false⟩ (S.rounds n) 0 stA stB)).symm
  | condAbort t trigger =>
    have htl : t.val < 2 * S.rounds n := t.isLt
    have htle : t.val / 2 ≤ S.rounds n := by omega
    have htsub : 0 < S.rounds n → t.val / 2 < S.rounds n := fun _ => by omega
    by_cases heven : t.val % 2 = 0
    · refine ⟨⟨true, t.val / 2, trigger⟩, htle, htsub, Or.inl ?_⟩
      rw [show P.abortProb (.condAbort t trigger) = _ from TwoPartyCoinFlip.abortProb_ofProbComp ..]
      refine prob_cleveFaultyA_eq S n ⟨true, t.val / 2, trigger⟩ _ fun stA stB => ?_
      have hcond := execRounds_cleveFaultyA_cond_snd S n trigger (S.rounds n) 0 (t.val / 2)
        stA stB (Nat.zero_add _)
      dsimp only at hcond
      rw [Nat.zero_add] at hcond
      simp only [Bool.not_true, heven, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
      rw [hcond, show 2 * (t.val / 2) = t.val by omega]
      split_ifs <;> rfl
    · refine ⟨⟨true, t.val / 2, trigger⟩, htle, htsub, Or.inr ?_⟩
      rw [show P.abortProb (.condAbort t trigger) = _ from TwoPartyCoinFlip.abortProb_ofProbComp ..]
      refine prob_cleveFaultyB_eq S n ⟨true, t.val / 2, trigger⟩ _ fun stA stB => ?_
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hcond := execRounds_cleveFaultyB_cond_fst S n trigger (S.rounds n) 0 (t.val / 2)
        stA stB (Nat.zero_add _)
      dsimp only at hcond
      rw [Nat.zero_add] at hcond
      simp only [Bool.not_true, heven, h10, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
      rw [hcond, show 2 * (t.val / 2) + 1 = t.val by omega,
        show 2 * (t.val / 2) + 2 = t.val + 1 by omega]
      split_ifs <;> rfl

/-- Quantitative two-party computational fail-stop bias lower bound relative to an arbitrary
reference probability `p : ℝ`, after [Cleve1986] (generalizing Section 2.2, pp. 365–367;
unregistered companion to `cleve_twoParty_bias_lower_bound`): at every security parameter `n`,
either `cleveFaultyA S` or `cleveFaultyB S` with some advice `adv` (`adv.target ≤ S.rounds n`, and
`adv.target < S.rounds n` when `0 < S.rounds n`) shifts the honest party's output probability away
from `p` by at least `(agree - 1 / 2 - |p - 1 / 2|) / (4 * S.rounds n + 1)`. -/
theorem cleve_twoParty_ref_bias_lower_bound (S : BitSelectionScheme) (n : ℕ) (p : ℝ) :
    let agree :=
      (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal
    ∃ adv : AbortAdvice, adv.target ≤ S.rounds n ∧
      (0 < S.rounds n → adv.target < S.rounds n) ∧
      ((agree - 1 / 2 - |p - 1 / 2|) / (4 * S.rounds n + 1 : ℝ) ≤
        |((PMF.map Prod.snd (ProbComp.eval
          (execInteractive ((cleveFaultyA S).withAdvice adv) S.partyB (S.rounds n) n)))
            true).toReal - p| ∨
       (agree - 1 / 2 - |p - 1 / 2|) / (4 * S.rounds n + 1 : ℝ) ≤
        |((PMF.map Prod.fst (ProbComp.eval
          (execInteractive S.partyA ((cleveFaultyB S).withAdvice adv) (S.rounds n) n)))
            true).toReal - p|) := by
  dsimp only
  let P := twoPartyCoinFlipOfScheme S n
  rcases cleve_exists_biasing_abort P p with ⟨strat, hstrat⟩
  have hnum : ((((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal -
      1 / 2 - |p - 1 / 2|) / (4 * S.rounds n + 1 : ℝ) ≤ |P.abortProb strat - p| := by
    have habs : |2 * p - 1| = 2 * |p - 1 / 2| := by
      rw [show 2 * p - 1 = 2 * (p - 1 / 2) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_trans (le_of_eq ?_) hstrat
    rw [disagreeProb_ofScheme S n, habs]
    push_cast
    have hpos : (0 : ℝ) < 4 * S.rounds n + 1 := by positivity
    field_simp
    ring
  rcases cleve_twoParty_strategy_bias S n strat with ⟨adv, hadv, hsub, hEq | hEq⟩
  · exact ⟨adv, hadv, hsub, Or.inl (hnum.trans_eq (congrArg (fun x => |x - p|) hEq))⟩
  · exact ⟨adv, hadv, hsub, Or.inr (hnum.trans_eq (congrArg (fun x => |x - p|) hEq))⟩

/-- Quantitative two-party computational fail-stop bias lower bound ([Cleve1986], Section 2.2,
Theorem, pp. 365–367): at every security parameter `n`, either `cleveFaultyA S` or `cleveFaultyB S`
with some advice `adv` (`adv.target ≤ S.rounds n`, encoded length `≤ 2 * S.rounds n + 5`) biases
the honest party's output away from `1 / 2` by at least `(agree - 1 / 2) / (4 * S.rounds n + 1)`.
-/
theorem cleve_twoParty_bias_lower_bound (S : BitSelectionScheme) (n : ℕ) :
    let agree :=
      (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal
    ∃ adv : AbortAdvice, adv.target ≤ S.rounds n ∧
      ((agree - 1 / 2) / (4 * S.rounds n + 1 : ℝ) ≤ S.biasAgainstA (cleveFaultyA S) adv n ∨
       (agree - 1 / 2) / (4 * S.rounds n + 1 : ℝ) ≤ S.biasAgainstB (cleveFaultyB S) adv n) := by
  dsimp only
  obtain ⟨adv, hle, _, hbias⟩ := cleve_twoParty_ref_bias_lower_bound S n (1 / 2)
  norm_num only [sub_self, abs_zero, sub_zero] at hbias
  exact ⟨adv, hle, hbias⟩

/-- Cleve's Two-Party Coin-Flipping Impossibility Theorem ([Cleve1986], Section 2.2, Theorem,
pp. 365–367): no uniform strict PPT `ε`-consistent (`ε > 0`) two-party bit-selection scheme is
computationally secure (`BitSelectionScheme.IsSecure`, which quantifies over all uniform strict PPT
faulty parties with polynomial-length advice). The impossibility is witnessed by the explicit
fail-stop strategies `cleveFaultyA` and `cleveFaultyB`. -/
theorem cleve_twoParty_impossibility (S : BitSelectionScheme) (hPPT : S.IsPPT) {ε : ℝ}
    (hε : 0 < ε) (hcons : S.IsEpsConsistent ε) : ¬ S.IsSecure := by
  intro hsec
  let B : ℕ → ℕ := fun n => 2 * S.rounds n + 5
  have hr : PolynomiallyBounded S.rounds := hPPT.rounds_poly.polynomiallyBounded
  have hB : PolynomiallyBounded B := by
    dsimp [B]
    fun_prop
  obtain ⟨fA, hfA, hboundA⟩ := hsec (cleveFaultyA S) (isPPT_cleveFaultyA S hPPT) B hB
  obtain ⟨fB, hfB, hboundB⟩ := hsec (cleveFaultyB S) (isPPT_cleveFaultyB S hPPT) B hB
  have hsum : Negligible (fun n => fA n + fB n) := hfA.add hfB
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
  have hk_nat : 0 < k := by exact_mod_cast hkpos
  have heps_inv : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hkpos]
    have h1 := (div_lt_iff₀ hε).mp hk
    linarith
  let denom : ℕ → ℕ := fun n => k * (4 * S.rounds n + 1)
  have hdenom_poly : PolynomiallyBounded denom := by
    dsimp [denom]
    fun_prop
  obtain ⟨n, hn⟩ := (hsum.eventually_le_inv_polynomial hdenom_poly
    fun n => Nat.mul_pos hk_nat (by omega)).exists
  obtain ⟨adv, hadv_le, hbias⟩ := cleve_twoParty_bias_lower_bound S n
  have hlen : (encAbortAdvice adv).length ≤ B n := by
    rw [length_encAbortAdvice]
    dsimp [B]
    omega
  have hle_sum : ((((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal
      - 1 / 2) / (4 * S.rounds n + 1 : ℝ) ≤ ((fA n + fB n : ℝ≥0) : ℝ) := by
    have h1 := (hboundA n adv hlen).1
    have h2 := (hboundB n adv hlen).2
    have hfa0 : (0 : ℝ) ≤ (fA n : ℝ) := NNReal.coe_nonneg _
    have hfb0 : (0 : ℝ) ≤ (fB n : ℝ) := NNReal.coe_nonneg _
    rw [NNReal.coe_add]
    rcases hbias with hA | hB' <;> linarith
  have hcons_n : ε ≤
      (((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal -
        1 / 2 := by
    have := hcons n
    linarith
  have hpos_r : (0 : ℝ) < (4 * S.rounds n + 1 : ℝ) := by positivity
  have hstep1 : 1 / (denom n : ℝ) < ε / (4 * S.rounds n + 1 : ℝ) := by
    dsimp [denom]
    push_cast
    rw [← div_div]
    exact div_lt_div_of_pos_right heps_inv hpos_r
  have hstep2 : ε / (4 * S.rounds n + 1 : ℝ) ≤
      ((((ProbComp.eval (S.honestRun n)).map fun ab => decide (ab.1 = ab.2)) true).toReal - 1 / 2) /
        (4 * S.rounds n + 1 : ℝ) :=
    div_le_div_of_nonneg_right hcons_n hpos_r.le
  linarith

/-! ### Multiparty computational bit-selection schemes and reduction -/

/-- A fixed-`m` multiparty computational bit-selection scheme with subset-shared channels
([Cleve1986], Section 3.1, pp. 367–368): each of the `rounds n` full rounds executes the ordered
transmission schedule `roundSteps` of `(sender, channelMask)` pairs, delivering each sent message
to all parties `i ≠ sender` with `channelMask i = true`. -/
structure MultiBitSelectionScheme (m : ℕ) where
  /-- Number of full rounds `r(n)` at security parameter `n`. -/
  rounds : ℕ → ℕ
  /-- Ordered `(sender, channelMask)` communication steps executed per round. -/
  roundSteps : List (Fin m × (Fin m → Bool))
  /-- Individual interactive parties `0, …, m - 1`. -/
  party : Fin m → InteractiveParty

/-- Uniform strict PPT certificate for a `MultiBitSelectionScheme m`: `rounds` is unary
polynomial-time and every party `i : Fin m` is uniform strict PPT (which already provides
polynomially bounded outgoing message length and additive-in-message `recv` state growth). -/
structure MultiBitSelectionScheme.IsPPT {m : ℕ} (M : MultiBitSelectionScheme m) : Prop where
  /-- Round count `r(n)` is computable in polynomial time in unary. -/
  rounds_poly : ComputableInPolyTime M.rounds encUnary encUnary
  /-- Every party `i : Fin m` is uniform strict PPT. -/
  party_ppt : ∀ i, (M.party i).IsPPT

/-- Execute a single multiparty communication step `k` at security parameter `n`. -/
@[expose] def execMultiStep {m : ℕ} (M : MultiBitSelectionScheme m) (n k : ℕ)
    (st : ∀ i : Fin m, (M.party i).State) : ∀ i : Fin m, (M.party i).State :=
  if h : 0 < M.roundSteps.length then
    let (sender, chan) := M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ h⟩
    let (stS', msg) := (M.party sender).send n k (st sender)
    fun i =>
      if hi : i = sender then hi ▸ stS'
      else if chan i then (M.party i).recv n k (st i) msg
      else st i
  else st

/-- Execute `rem` consecutive multiparty communication steps starting from global step `start`. -/
@[expose] def execMultiRounds {m : ℕ} (M : MultiBitSelectionScheme m) (n : ℕ) :
    ℕ → ℕ → (∀ i : Fin m, (M.party i).State) → ∀ i : Fin m, (M.party i).State
  | _, 0, st => st
  | k, rem + 1, st => execMultiRounds M n (k + 1) rem (execMultiStep M n k st)

/-- Honest multiparty execution of `M` at security parameter `n`, returning all `m` output bits. -/
@[expose] def MultiBitSelectionScheme.honestRun {m : ℕ} (M : MultiBitSelectionScheme m) (n : ℕ) :
    ProbComp (Fin m → Bool) := do
  let st ← OracleComp.pi fun i : Fin m => (M.party i).init n
  let finSt := execMultiRounds M n 0 (M.rounds n * M.roundSteps.length) st
  pure fun i => (M.party i).output n (finSt i)

/-- `ε`-consistency of an `m`-party bit-selection scheme ([Cleve1986], Section 3.1, p. 368):
for every `n` and every pair of parties `i, j : Fin m`, `Pr[out_i = out_j] ≥ 1 / 2 + ε`. -/
@[expose] def MultiBitSelectionScheme.IsEpsConsistent {m : ℕ} (M : MultiBitSelectionScheme m)
    (ε : ℝ) : Prop :=
  ∀ n (i j : Fin m), 1 / 2 + ε ≤
    (((ProbComp.eval (M.honestRun n)).map fun out => decide (out i = out j)) true).toReal

/-- Independent initialization of all parties belonging to coalition `side i = c`. -/
@[expose] def coalitionInit {m : ℕ} (P : Fin m → InteractiveParty) (side : Fin m → Fin 2)
    (c : Fin 2) (n : ℕ) : ProbComp (∀ i : {i : Fin m // side i = c}, (P i.val).State) :=
  (fun (f : ∀ i : Fin m, side i = c → (P i).State) (i : {i : Fin m // side i = c}) =>
      f i.val i.property) <$>
    OracleComp.pi (α := fun i : Fin m => side i = c → (P i).State) fun i : Fin m =>
      if h : side i = c then (fun s _ => s) <$> (P i).init n
      else pure fun hb => (h hb).elim

/-- Simulated single `InteractiveParty` executing all parties in coalition `{i | side i = c}` with
output extracted from `rep` (`side rep = c`). Messages sent on channels with no recipient outside
coalition `c` are kept strictly internal (`[]` is sent across the coalition boundary). -/
@[expose] noncomputable def coalitionParty {m : ℕ} (M : MultiBitSelectionScheme m)
    (side : Fin m → Fin 2) (c : Fin 2) (rep : Fin m) (hrep : side rep = c) : InteractiveParty where
  State := ∀ i : {i : Fin m // side i = c}, (M.party i.val).State
  encState := encDPi fun i : {i : Fin m // side i = c} => (M.party i.val).encState
  init n := coalitionInit M.party side c n
  send n k st :=
    if h : 0 < M.roundSteps.length then
      let (sender, chan) := M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ h⟩
      if hs : side sender = c then
        let (stS', msg) := (M.party sender).send n k (st ⟨sender, hs⟩)
        let st' : ∀ i : {i : Fin m // side i = c}, (M.party i.val).State := fun i =>
          if hi : i.val = sender then hi ▸ stS'
          else if chan i.val then (M.party i.val).recv n k (st i) msg
          else st i
        let extMsg :=
          if (List.finRange m).any fun j => decide (side j ≠ c) && chan j then msg else []
        (st', extMsg)
      else (st, [])
    else (st, [])
  recv n k st msg :=
    if h : 0 < M.roundSteps.length then
      let (sender, chan) := M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ h⟩
      if side sender = c then st
      else fun i => if chan i.val then (M.party i.val).recv n k (st i) msg else st i
    else st
  output n st := (M.party rep).output n (st ⟨rep, hrep⟩)

/-- Two-party `BitSelectionScheme` simulating `M` across two-coalition partition `side` with
representatives `rep₀` (`side rep₀ = 0`) and `rep₁` (`side rep₁ = 1`). -/
@[expose] noncomputable def twoPartyOfMulti {m : ℕ} (M : MultiBitSelectionScheme m)
    (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) : BitSelectionScheme where
  rounds n := M.rounds n * M.roundSteps.length
  partyA := coalitionParty M side 0 rep₀ hrep₀
  partyB := coalitionParty M side 1 rep₁ hrep₁

/-- Coalition-`t` computational security of an `m`-party bit-selection scheme ([Cleve1986],
Section 3.1, p. 368): no uniform PPT coalition adversary `F` with polynomial-length advice
corrupting any side of size `≤ t` in a two-coalition partition `side` (with private intra-coalition
communication and no access to honest-only private channels) can inflict non-negligible bias on an
honest party on the opposite side. -/
@[expose] def MultiBitSelectionScheme.IsCoalitionSecure {m : ℕ} (M : MultiBitSelectionScheme m)
    (t : ℕ) : Prop :=
  ∀ (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) (F : FaultyParty), F.IsPPT →
    ∀ (B : ℕ → ℕ), PolynomiallyBounded B →
      ((Finset.univ.filter fun i => side i = 0).card ≤ t →
        ∃ f : ℕ → ℝ≥0, Negligible f ∧ ∀ n (adv : F.Advice), (F.encAdvice adv).length ≤ B n →
          (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).biasAgainstA F adv n ≤ (f n : ℝ)) ∧
      ((Finset.univ.filter fun i => side i = 1).card ≤ t →
        ∃ f : ℕ → ℝ≥0, Negligible f ∧ ∀ n (adv : F.Advice), (F.encAdvice adv).length ≤ B n →
          (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).biasAgainstB F adv n ≤ (f n : ℝ))

/-! ### PPT certification and operational equivalence of `twoPartyOfMulti` -/

private theorem isPPTOn_coalitionInit {m : ℕ} (P : Fin m → InteractiveParty)
    (hP : ∀ i, (P i).IsPPT) (side : Fin m → Fin 2) (c : Fin 2) :
    IsPPTOn encUnary (encDPi fun i : {i : Fin m // side i = c} => (P i.val).encState)
      (coalitionInit P side c) := by
  let Val (i : Fin m) : Type := side i = c → (P i).State
  let encV (i : Fin m) : Val i ↪ List Bool :=
    if h : side i = c then
      ⟨fun f => (P i).encState (f h), fun f g hfg =>
        funext fun h' => (P i).encState.injective hfg⟩
    else
      ⟨fun _ => [], fun f g _ => funext fun h' => (h h').elim⟩
  have hpi : IsPPTOn encUnary (encDPi encV)
      (fun n => OracleComp.pi (α := Val) fun i : Fin m =>
        if h : side i = c then (fun s _ => s) <$> (P i).init n
        else pure fun hb => (h hb).elim) := by
    refine IsPPTOn.dpi fun i => ?_
    by_cases h : side i = c
    · simp only [h, ↓reduceDIte]
      have hmap : ComputableInPolyTime (fun s : (P i).State => (fun _ : side i = c => s))
          (P i).encState (encV i) :=
        ComputableInPolyTime.id'.of_enc_eq fun s => by
          simp only [encV, h, ↓reduceDIte]
          rfl
      exact (hP i).init_ppt.map hmap
    · simp only [h, ↓reduceDIte]
      exact (ComputableInPolyTime.const (encIn := encUnary) (encOut := encV i)
        (fun hb => (h hb).elim)).isPPTOn
  have hproj : ComputableInPolyTime
      (fun (f : ∀ i : Fin m, Val i) (i : {i : Fin m // side i = c}) => f i.val i.property)
      (encDPi encV) (encDPi fun i : {i : Fin m // side i = c} => (P i.val).encState) := by
    refine ComputableInPolyTime.dpi fun i => ?_
    exact (ComputableInPolyTime.dpi_apply encV i.val).of_enc_eq fun f => by
      simp only [encV, i.property, ↓reduceDIte]
      rfl
  exact hpi.map hproj

private theorem coalitionParty_send_poly {m : ℕ} (M : MultiBitSelectionScheme m) (hPPT : M.IsPPT)
    (side : Fin m → Fin 2) (c : Fin 2) (rep : Fin m) (hrep : side rep = c) :
    let P := coalitionParty M side c rep hrep
    ComputableInPolyTime (fun x => P.send x.secParam x.round x.state)
      (encPartySendInput P.State P.encState) (encProd P.encState encBits) := by
  let Idx := {i : Fin m // side i = c}
  let encC : (∀ i : Idx, (M.party i.val).State) ↪ List Bool :=
    encDPi fun i : Idx => (M.party i.val).encState
  have hst := encPartySendInput_state_polyTime _ encC ComputableInPolyTime.id'
  have hnoop := hst.prod (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool))
  dsimp only [coalitionParty]
  by_cases hlen : 0 < M.roundSteps.length
  · simp only [hlen, ↓reduceDIte]
    have htag : ComputableInPolyTime
        (fun x : PartySendInput (∀ i : Idx, (M.party i.val).State) =>
          (⟨x.round % M.roundSteps.length, Nat.mod_lt _ hlen⟩ : Fin M.roundSteps.length))
        (encPartySendInput _ encC) (encFinEnum (Fin M.roundSteps.length)) := by
      have hr := encPartySendInput_round_polyTime _ encC ComputableInPolyTime.id'
      exact (show ComputableInPolyTime (fun x => x.round % M.roundSteps.length) _ encUnary by
        realize_ppt).of_enc_eq fun x => encFinEnum_fin_apply _
    refine ComputableInPolyTime.finite_cases
      (branch := fun s (x : PartySendInput (∀ i : Idx, (M.party i.val).State)) =>
        let step := M.roundSteps.get s
        if hs : side step.1 = c then
          let p := (M.party step.1).send x.secParam x.round (x.state ⟨step.1, hs⟩)
          (fun i : Idx =>
            if hi : i.val = step.1 then hi ▸ p.1
            else if step.2 i.val then (M.party i.val).recv x.secParam x.round (x.state i) p.2
            else x.state i,
           if ((List.finRange m).any fun j => decide (side j ≠ c) && step.2 j) then p.2 else [])
        else (x.state, []))
      htag fun s => ?_
    by_cases hs : side (M.roundSteps.get s).1 = c
    · simp only [hs, ↓reduceDIte]
      have hn := encPartySendInput_secParam_polyTime _ encC ComputableInPolyTime.id'
      have hk := encPartySendInput_round_polyTime _ encC ComputableInPolyTime.id'
      have hdpi (i : Idx) :=
        (ComputableInPolyTime.dpi_apply (fun j : Idx => (M.party j.val).encState) i).comp hst
      have hsendS := (hPPT.party_ppt (M.roundSteps.get s).1).send_poly.comp
        (encPartySendInput_mk_polyTime _ _ hn hk (hdpi ⟨(M.roundSteps.get s).1, hs⟩))
      have hmsgS := (ComputableInPolyTime.snd _ encBits).comp hsendS
      refine ComputableInPolyTime.prod (ComputableInPolyTime.dpi fun i => ?_) ?_
      · by_cases hi : i.val = (M.roundSteps.get s).1
        · rcases i with ⟨i, hi_side⟩
          dsimp only at hi ⊢
          subst hi
          simpa only [Function.comp_def, ↓reduceDIte] using
            (ComputableInPolyTime.fst _ encBits).comp hsendS
        · simp only [hi, ↓reduceDIte]
          by_cases hc : (M.roundSteps.get s).2 i.val
          · simp only [hc, ↓reduceIte]
            exact (hPPT.party_ppt i.val).recv_poly.comp
              (encPartyRecvInput_mk_polyTime _ _ hn hk (hdpi i) hmsgS)
          · simpa only [hc, Bool.false_eq_true, ↓reduceIte, Function.comp_def] using hdpi i
      · split_ifs
        · exact hmsgS
        · exact ComputableInPolyTime.const []
    · simpa only [hs, ↓reduceDIte] using hnoop
  · simpa only [hlen, ↓reduceDIte] using hnoop

private theorem coalitionParty_recv_poly {m : ℕ} (M : MultiBitSelectionScheme m) (hPPT : M.IsPPT)
    (side : Fin m → Fin 2) (c : Fin 2) (rep : Fin m) (hrep : side rep = c) :
    let P := coalitionParty M side c rep hrep
    ComputableInPolyTime (fun x => P.recv x.secParam x.round x.state x.msg)
      (encPartyRecvInput P.State P.encState) P.encState := by
  let Idx := {i : Fin m // side i = c}
  let encC : (∀ i : Idx, (M.party i.val).State) ↪ List Bool :=
    encDPi fun i : Idx => (M.party i.val).encState
  dsimp only [coalitionParty]
  by_cases hlen : 0 < M.roundSteps.length
  · simp only [hlen, ↓reduceDIte]
    have htag : ComputableInPolyTime
        (fun x : PartyRecvInput (∀ i : Idx, (M.party i.val).State) =>
          (⟨x.round % M.roundSteps.length, Nat.mod_lt _ hlen⟩ : Fin M.roundSteps.length))
        (encPartyRecvInput _ encC) (encFinEnum (Fin M.roundSteps.length)) := by
      have hmod : ComputableInPolyTime
          (fun x : PartyRecvInput (∀ i : Idx, (M.party i.val).State) =>
            x.round % M.roundSteps.length)
          (encPartyRecvInput _ encC) encUnary := by
        have hr := encPartyRecvInput_round_polyTime _ encC ComputableInPolyTime.id'
        realize_ppt
      exact hmod.of_enc_eq fun x => encFinEnum_fin_apply _
    refine ComputableInPolyTime.finite_cases
      (branch := fun s (x : PartyRecvInput (∀ i : Idx, (M.party i.val).State)) =>
        if side (M.roundSteps.get s).1 = c then x.state
        else fun i : Idx =>
          if (M.roundSteps.get s).2 i.val then
            (M.party i.val).recv x.secParam x.round (x.state i) x.msg
          else x.state i)
      htag fun s => ?_
    by_cases hs : side (M.roundSteps.get s).1 = c
    · simp only [hs, ↓reduceIte]
      exact encPartyRecvInput_state_polyTime _ encC ComputableInPolyTime.id'
    · simp only [hs, ↓reduceIte]
      have hn := encPartyRecvInput_secParam_polyTime _ encC ComputableInPolyTime.id'
      have hk := encPartyRecvInput_round_polyTime _ encC ComputableInPolyTime.id'
      have hst := encPartyRecvInput_state_polyTime _ encC ComputableInPolyTime.id'
      have hm := encPartyRecvInput_msg_polyTime _ encC ComputableInPolyTime.id'
      refine ComputableInPolyTime.dpi fun i => ?_
      by_cases hc : (M.roundSteps.get s).2 i.val
      · simp only [hc, ↓reduceIte]
        have hsti := (ComputableInPolyTime.dpi_apply
          (fun j : Idx => (M.party j.val).encState) i).comp hst
        exact (hPPT.party_ppt i.val).recv_poly.comp
          (encPartyRecvInput_mk_polyTime _ _ hn hk hsti hm)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact (ComputableInPolyTime.dpi_apply
          (fun j : Idx => (M.party j.val).encState) i).comp hst
  · simp only [hlen, ↓reduceDIte]
    exact encPartyRecvInput_state_polyTime _ encC ComputableInPolyTime.id'

private theorem coalitionParty_state_growth {m : ℕ} (M : MultiBitSelectionScheme m) (hPPT : M.IsPPT)
    (side : Fin m → Fin 2) (c : Fin 2) (rep : Fin m) (hrep : side rep = c) :
    let P := coalitionParty M side c rep hrep
    ∃ (C : ℕ) (g : ℕ → ℕ), PolynomiallyBounded g ∧
      (∀ n j st, (P.encState (P.send n j st).1).length ≤ (P.encState st).length + g n) ∧
      (∀ n j st, (P.send n j st).2.length ≤ g n) ∧
      (∀ n j st msg, (P.encState (P.recv n j st msg)).length ≤
        (P.encState st).length + C * msg.length + g n) := by
  let Idx := {i : Fin m // side i = c}
  choose cI gI hgI hgs hgm hgr using fun i => (hPPT.party_ppt i).state_growth
  have hgS : PolynomiallyBounded (fun n => ∑ i : Fin m, gI i n) := by
    suffices ∀ s : Finset (Fin m), PolynomiallyBounded (fun n => ∑ i ∈ s, gI i n) from this _
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty] using (by fun_prop : PolynomiallyBounded (fun _ => 0))
    | cons a s _ ih =>
      have := hgI a
      simpa only [Finset.sum_cons] using (by fun_prop : PolynomiallyBounded _)
  let cMax : ℕ := ∑ i : Fin m, cI i
  let gS : ℕ → ℕ := fun n => ∑ i : Fin m, gI i n
  have hcI_le (i : Fin m) : cI i ≤ cMax :=
    Finset.single_le_sum (f := cI) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hgI_le (i : Fin m) (n : ℕ) : gI i n ≤ gS n :=
    Finset.single_le_sum (f := fun j => gI j n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hbound_dpi (n : ℕ) (st st' : ∀ i : Idx, (M.party i.val).State) (B : ℕ)
      (hstep : ∀ i : Idx, ((M.party i.val).encState (st' i)).length ≤
        ((M.party i.val).encState (st i)).length + B) :
      (encDPi (fun i : Idx => (M.party i.val).encState) st').length ≤
        (encDPi (fun i : Idx => (M.party i.val).encState) st).length + 2 * m * B := by
    rw [length_encDPi, length_encDPi]
    have hsum : ∑ i : Idx, (2 * ((M.party i.val).encState (st' i)).length + 1) ≤
        (∑ i : Idx, (2 * ((M.party i.val).encState (st i)).length + 1)) +
          Fintype.card Idx * (2 * B) := by
      rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by linarith [hstep i]
    have hcard : Fintype.card Idx ≤ m := by simpa using Fintype.card_subtype_le fun i => side i = c
    linarith [Nat.mul_le_mul_right (2 * B) hcard]
  refine ⟨2 * m * cMax, fun n => (2 * m * (cMax + 1) + 1) * gS n, by fun_prop, ?_, ?_, ?_⟩
  · dsimp only [coalitionParty]
    intro n k st
    by_cases hlen : 0 < M.roundSteps.length
    · simp only [hlen, ↓reduceDIte]
      by_cases hs : side (M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ hlen⟩).1 = c
      · simp only [hs, ↓reduceDIte]
        refine (hbound_dpi n st _ ((cMax + 1) * gS n) fun i => ?_).trans ?_
        · by_cases hi : i.val = (M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ hlen⟩).1
          · rcases i with ⟨i, hi_side⟩
            dsimp only at hi ⊢
            have h2 := hgI_le i n
            subst hi
            simp only [↓reduceDIte]
            have h1 := hgs _ n k (st ⟨_, hi_side⟩)
            exact (h1.trans (Nat.add_le_add_left h2 _)).trans
              (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos cMax)) _)
          · simp only [hi, ↓reduceDIte]
            split_ifs
            · have h1 := hgr i.val n k (st i)
                ((M.party (M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ hlen⟩).1).send
                  n k (st ⟨_, hs⟩)).2
              have h2 := hgm _ n k (st ⟨_, hs⟩)
              have h3 := hcI_le i.val
              have h4 := hgI_le i.val n
              have h5 := hgI_le (M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ hlen⟩).1 n
              have hmul : cI i.val *
                  ((M.party (M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ hlen⟩).1).send
                    n k (st ⟨_, hs⟩)).2.length ≤ cMax * gS n :=
                Nat.mul_le_mul h3 (h2.trans h5)
              nlinarith
            · omega
        · exact Nat.add_le_add_left
            (Nat.mul_assoc _ _ _ ▸ Nat.mul_le_mul_right _ (Nat.le_succ _)) _
      · simpa only [hs, ↓reduceDIte] using Nat.le_add_right _ _
    · simpa only [hlen, ↓reduceDIte] using Nat.le_add_right _ _
  · dsimp only [coalitionParty]
    intro n k st
    split_ifs with hlen hs
    · dsimp only
      have h1 := hgm _ n k (st ⟨_, hs⟩)
      have h2 := hgI_le (M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ hlen⟩).1 n
      exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · dsimp only [coalitionParty]
    intro n k st msg
    split_ifs with hlen hs
    · omega
    · refine (hbound_dpi n st _ (cMax * msg.length + gS n) fun i => ?_).trans ?_
      · split_ifs
        · have h1 := hgr i.val n k (st i) msg
          have h2 := hcI_le i.val
          have h3 := hgI_le i.val n
          have hmul : cI i.val * msg.length ≤ cMax * msg.length := Nat.mul_le_mul_right _ h2
          omega
        · omega
      · rw [Nat.mul_add, ← Nat.mul_assoc (2 * m) cMax msg.length, ← Nat.add_assoc]
        exact Nat.add_le_add_left
          (Nat.mul_le_mul_right (gS n) (by nlinarith)) _
    · omega

/-- Uniform strict PPT certificate for `twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁`, derived
directly from `M.IsPPT`. -/
theorem isPPT_twoPartyOfMulti {m : ℕ} (M : MultiBitSelectionScheme m) (hPPT : M.IsPPT)
    (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) :
    (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).IsPPT := by
  have hrounds := hPPT.rounds_poly
  have hout : ∀ (c : Fin 2) (rep : Fin m) (hrep : side rep = c),
      let P := coalitionParty M side c rep hrep
      ComputableInPolyTime (fun x => P.output x.secParam x.state)
        (encPartyOutputInput P.State P.encState) encBool := fun c rep hrep => by
    dsimp only [coalitionParty]
    have hn := encPartyOutputInput_secParam_polyTime _
      (encDPi fun i : {i : Fin m // side i = c} => (M.party i.val).encState)
      ComputableInPolyTime.id'
    have hst := encPartyOutputInput_state_polyTime _
      (encDPi fun i : {i : Fin m // side i = c} => (M.party i.val).encState)
      ComputableInPolyTime.id'
    have hrepSt := (ComputableInPolyTime.dpi_apply
      (fun i : {i : Fin m // side i = c} => (M.party i.val).encState) ⟨rep, hrep⟩).comp hst
    exact (hPPT.party_ppt rep).output_poly.comp (encPartyOutputInput_mk_polyTime _ _ hn hrepSt)
  refine ⟨?_,
    ⟨isPPTOn_coalitionInit M.party hPPT.party_ppt side 0,
      coalitionParty_send_poly M hPPT side 0 rep₀ hrep₀,
      coalitionParty_recv_poly M hPPT side 0 rep₀ hrep₀,
      hout 0 rep₀ hrep₀, coalitionParty_state_growth M hPPT side 0 rep₀ hrep₀⟩,
    ⟨isPPTOn_coalitionInit M.party hPPT.party_ppt side 1,
      coalitionParty_send_poly M hPPT side 1 rep₁ hrep₁,
      coalitionParty_recv_poly M hPPT side 1 rep₁ hrep₁,
      hout 1 rep₁ hrep₁, coalitionParty_state_growth M hPPT side 1 rep₁ hrep₁⟩⟩
  dsimp only [twoPartyOfMulti]
  realize_ppt

private def mergeStates {m : ℕ} (P : Fin m → InteractiveParty) (side : Fin m → Fin 2)
    (pair : (∀ i : {i : Fin m // side i = 0}, (P i.val).State) ×
      (∀ i : {i : Fin m // side i = 1}, (P i.val).State)) (i : Fin m) : (P i).State :=
  if h : side i = 0 then pair.1 ⟨i, h⟩ else pair.2 ⟨i, by omega⟩

private theorem eval_pi_eq_coalitionInit_bind {m : ℕ} (P : Fin m → InteractiveParty)
    (side : Fin m → Fin 2) (n : ℕ) :
    ProbComp.eval (OracleComp.pi fun i : Fin m => (P i).init n) =
      ((ProbComp.eval (coalitionInit P side 0 n)).bind fun st₀ =>
        (ProbComp.eval (coalitionInit P side 1 n)).map (st₀, ·)).map (mergeStates P side) := by
  rw [eval_pi_eq_coalition_bind (fun i => (P i).init n) side]
  simp only [coalitionInit, ProbComp.eval_map, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  rfl

private theorem mergeStates_execRounds_twoPartyOfMulti {m : ℕ} (M : MultiBitSelectionScheme m)
    (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) (n : ℕ) :
    ∀ (rem k : ℕ)
      (st₀ : ∀ i : {i : Fin m // side i = 0}, (M.party i.val).State)
      (st₁ : ∀ i : {i : Fin m // side i = 1}, (M.party i.val).State),
      mergeStates M.party side
        (execRounds (coalitionParty M side 0 rep₀ hrep₀) (coalitionParty M side 1 rep₁ hrep₁)
          n k rem st₀ st₁) =
        execMultiRounds M n k rem (mergeStates M.party side (st₀, st₁))
  | 0, _, _, _ => rfl
  | rem + 1, k, st₀, st₁ => by
    have hstep :
        mergeStates M.party side
          (((coalitionParty M side 0 rep₀ hrep₀).recv n k
              ((coalitionParty M side 0 rep₀ hrep₀).send n k st₀).1
              ((coalitionParty M side 1 rep₁ hrep₁).send n k
                ((coalitionParty M side 1 rep₁ hrep₁).recv n k st₁
                  ((coalitionParty M side 0 rep₀ hrep₀).send n k st₀).2)).2),
           ((coalitionParty M side 1 rep₁ hrep₁).send n k
              ((coalitionParty M side 1 rep₁ hrep₁).recv n k st₁
                ((coalitionParty M side 0 rep₀ hrep₀).send n k st₀).2)).1) =
          execMultiStep M n k (mergeStates M.party side (st₀, st₁)) := by
      funext i
      by_cases hlen : 0 < M.roundSteps.length
      · rcases hget : M.roundSteps.get ⟨k % M.roundSteps.length, Nat.mod_lt _ hlen⟩ with
          ⟨sender, chan⟩
        have hsideS : side sender = 0 ∨ side sender = 1 := by omega
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rcases hsideS with hs0 | hs1
        · simp only [coalitionParty, execMultiStep, hlen, ↓reduceDIte, hget, hs0, h01, ↓reduceIte,
            mergeStates]
          by_cases hi0 : side i = 0
          · simp only [hi0, ↓reduceDIte]
          · have his : i ≠ sender := fun h => hi0 (h ▸ hs0)
            simp only [hi0, his, ↓reduceDIte]
            by_cases hc : chan i = true
            · have hany :
                  ((List.finRange m).any fun j => decide (side j ≠ 0) && chan j) = true := by
                rw [List.any_eq_true]
                exact ⟨i, List.mem_finRange i, by simp [hi0, hc]⟩
              simp only [hc, hany, ↓reduceIte]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        · simp only [coalitionParty, execMultiStep, hlen, ↓reduceDIte, hget, hs1, h10, ↓reduceIte,
            mergeStates]
          by_cases hi0 : side i = 0
          · have his : i ≠ sender := fun h => h10 (hs1.symm.trans (h ▸ hi0))
            simp only [hi0, his, ↓reduceDIte]
            by_cases hc : chan i = true
            · have hany :
                  ((List.finRange m).any fun j => decide (side j ≠ 1) && chan j) = true := by
                rw [List.any_eq_true]
                exact ⟨i, List.mem_finRange i, by simp [hi0, h01, hc]⟩
              simp only [hc, hany, ↓reduceIte]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          · simp only [hi0, ↓reduceDIte]
      · simp only [coalitionParty, execMultiStep, hlen, ↓reduceDIte]
    exact (mergeStates_execRounds_twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁ n rem (k + 1) _ _)
      |>.trans (congrArg (execMultiRounds M n (k + 1) rem) hstep)

/-- Honest execution agreement between representatives `rep₀` and `rep₁` is preserved when
simulating a multiparty scheme `M` as a two-coalition `BitSelectionScheme` via `twoPartyOfMulti`.
-/
theorem honestRun_twoPartyOfMulti_agree {m : ℕ} (M : MultiBitSelectionScheme m)
    (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) (n : ℕ) :
    (((ProbComp.eval ((twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁).honestRun n)).map
        fun ab => decide (ab.1 = ab.2)) true).toReal =
      (((ProbComp.eval (M.honestRun n)).map
        fun out => decide (out rep₀ = out rep₁)) true).toReal := by
  congr 2
  simp only [BitSelectionScheme.honestRun, MultiBitSelectionScheme.honestRun, twoPartyOfMulti,
    execInteractive, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [eval_pi_eq_coalitionInit_bind M.party side n]
  simp only [pmf_norm, Function.comp_def]
  have hinit0 : (coalitionParty M side 0 rep₀ hrep₀).init n = coalitionInit M.party side 0 n := rfl
  have hinit1 : (coalitionParty M side 1 rep₁ hrep₁).init n = coalitionInit M.party side 1 n := rfl
  have hout0 : ∀ s, (coalitionParty M side 0 rep₀ hrep₀).output n s =
      (M.party rep₀).output n (s ⟨rep₀, hrep₀⟩) := fun _ => rfl
  have hout1 : ∀ s, (coalitionParty M side 1 rep₁ hrep₁).output n s =
      (M.party rep₁).output n (s ⟨rep₁, hrep₁⟩) := fun _ => rfl
  rw [hinit0, hinit1]
  refine congrArg (PMF.bind _) (funext fun st₀ => congrArg (PMF.bind _) (funext fun st₁ => ?_))
  have hmerge := mergeStates_execRounds_twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁ n
    (M.rounds n * M.roundSteps.length) 0 st₀ st₁
  have h0 : (execMultiRounds M n 0 (M.rounds n * M.roundSteps.length)
      (mergeStates M.party side (st₀, st₁))) rep₀ =
      (execRounds (coalitionParty M side 0 rep₀ hrep₀) (coalitionParty M side 1 rep₁ hrep₁)
        n 0 (M.rounds n * M.roundSteps.length) st₀ st₁).1 ⟨rep₀, hrep₀⟩ := by
    rw [← hmerge]
    simp [mergeStates, hrep₀]
  have h1 : (execMultiRounds M n 0 (M.rounds n * M.roundSteps.length)
      (mergeStates M.party side (st₀, st₁))) rep₁ =
      (execRounds (coalitionParty M side 0 rep₀ hrep₀) (coalitionParty M side 1 rep₁ hrep₁)
        n 0 (M.rounds n * M.roundSteps.length) st₀ st₁).2 ⟨rep₁, hrep₁⟩ := by
    rw [← hmerge]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [mergeStates, hrep₁, h10]
  simp only [hout0, hout1, h0, h1]

/-! ### Multiparty computational bias lower bound and impossibility theorems -/

/-- Quantitative multiparty computational fail-stop bias lower bound for an arbitrary two-coalition
partition `side : Fin m → Fin 2` ([Cleve1986], Section 3.2, p. 368): either `cleveFaultyA` or
`cleveFaultyB` acting on `twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁` with advice length
`≤ 2 * M.rounds n * M.roundSteps.length + 5` biases the opposite representative away from `1 / 2`
by at least `(agree - 1 / 2) / (4 * M.rounds n * M.roundSteps.length + 1)`. -/
theorem cleve_multiparty_partition_bias {m : ℕ} (M : MultiBitSelectionScheme m)
    (side : Fin m → Fin 2) (rep₀ : Fin m) (hrep₀ : side rep₀ = 0)
    (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) (n : ℕ) :
    let S := twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁
    let agree :=
      (((ProbComp.eval (M.honestRun n)).map fun out => decide (out rep₀ = out rep₁)) true).toReal
    ∃ adv : AbortAdvice, adv.target ≤ M.rounds n * M.roundSteps.length ∧
      ((agree - 1 / 2) / (4 * (M.rounds n * M.roundSteps.length : ℕ) + 1 : ℝ) ≤
          S.biasAgainstA (cleveFaultyA S) adv n ∨
       (agree - 1 / 2) / (4 * (M.rounds n * M.roundSteps.length : ℕ) + 1 : ℝ) ≤
          S.biasAgainstB (cleveFaultyB S) adv n) := by
  dsimp only
  rw [← honestRun_twoPartyOfMulti_agree M side rep₀ hrep₀ rep₁ hrep₁ n]
  exact cleve_twoParty_bias_lower_bound (twoPartyOfMulti M side rep₀ hrep₀ rep₁ hrep₁) n

/-- Cleve's Multiparty Coin-Flipping Impossibility Theorem for `⌈m / 2⌉` corruptions ([Cleve1986],
Section 3.2, Theorem, p. 368): for every `m ≥ 2`, no uniform strict PPT `ε`-consistent (`ε > 0`)
`m`-party bit-selection scheme is `((m + 1) / 2)`-coalition-secure. -/
theorem cleve_multiparty_half_impossibility {m : ℕ} (hm : 2 ≤ m) (M : MultiBitSelectionScheme m)
    (hPPT : M.IsPPT) {ε : ℝ} (hε : 0 < ε) (hcons : M.IsEpsConsistent ε) :
    ¬ M.IsCoalitionSecure ((m + 1) / 2) := by
  intro hsec
  let rep₀ : Fin m := ⟨0, by omega⟩
  let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  have hrep₀ : halfSide m rep₀ = 0 := by
    simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
    omega
  have hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
  let S := twoPartyOfMulti M (halfSide m) rep₀ hrep₀ rep₁ hrep₁
  have hcard (c : Fin 2) :
      (Finset.univ.filter fun i : Fin m => halfSide m i = c).card ≤ (m + 1) / 2 := by
    rw [card_halfSide_filter]
    split_ifs <;> omega
  have hS_cons : S.IsEpsConsistent ε := fun n => by
    rw [honestRun_twoPartyOfMulti_agree M (halfSide m) rep₀ hrep₀ rep₁ hrep₁ n]
    exact hcons n rep₀ rep₁
  have hS_sec : S.IsSecure := by
    intro F hF B hB
    rcases hsec (halfSide m) rep₀ hrep₀ rep₁ hrep₁ F hF B hB with ⟨hA, hB'⟩
    obtain ⟨fA, hfA, hbA⟩ := hA (hcard 0)
    obtain ⟨fB, hfB, hbB⟩ := hB' (hcard 1)
    refine ⟨fun n => fA n + fB n, hfA.add hfB, fun n adv hadv => ⟨?_, ?_⟩⟩
    · exact (hbA n adv hadv).trans (by
        rw [NNReal.coe_add]
        exact le_add_of_nonneg_right (NNReal.coe_nonneg _))
    · exact (hbB n adv hadv).trans (by
        rw [NNReal.coe_add]
        exact le_add_of_nonneg_left (NNReal.coe_nonneg _))
  exact cleve_twoParty_impossibility S (isPPT_twoPartyOfMulti M hPPT (halfSide m) rep₀ hrep₀
    rep₁ hrep₁) hε hS_cons hS_sec

/-- Cleve's Multiparty Coin-Flipping Impossibility Theorem for `n = 2 * t` parties with `t`
corruptions (`1 ≤ t`, [Cleve1986], Section 3.2, Theorem, p. 368): no uniform strict PPT
`ε`-consistent (`ε > 0`) `(2 * t)`-party bit-selection scheme is `t`-coalition-secure. -/
theorem cleve_multiparty_two_t_impossibility {t : ℕ} (ht : 1 ≤ t)
    (M : MultiBitSelectionScheme (2 * t)) (hPPT : M.IsPPT) {ε : ℝ}
    (hε : 0 < ε) (hcons : M.IsEpsConsistent ε) :
    ¬ M.IsCoalitionSecure t := by
  have h := cleve_multiparty_half_impossibility (m := 2 * t) (by omega) M hPPT hε hcons
  rwa [show (2 * t + 1) / 2 = t by omega] at h

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
