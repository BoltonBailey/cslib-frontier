/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-query left-or-right CPA security from single-challenge semantic security

In [BonehShoup2023], Section 11.3.2, Theorem 11.1 (printed pp. 439–440), any `Q`-query
left-or-right CPA adversary `A` against a public-key encryption scheme yields a single-challenge
semantic-security adversary `B` such that `CPAadv[A, E] = Q · SSadv[B, E]`.

A machine that flips a bounded number of fair coins outputs each value with a dyadic probability,
so the certified adversary `lorToSingle` draws its cut index from `Fin (dyadicSize (Q n))` with
`ProbComp.sampleDyadicIndex (Q n)` and outputs `false` on indices `≥ Q n`. Here
`Q n < dyadicSize (Q n) ≤ 2 * (Q n + 1)` (`lt_dyadicSize`, `dyadicSize_le`). The identity stays
exact with the factor `dyadicSize (Q n)` (`advantage_lorGameOn_eq`), which gives `LoRINDCPAOn` for
polynomial `Q`. `advantage_lorGameOn_eq_uniform` is the printed equality with the factor `Q n`,
for `0 < Q n`: its right side is the uniform mixture over `Fin (Q n)` of the games of
`lorToSingleAt`, not the game of one `AdversaryOf`, and it carries no PPT certificate.

## Main definitions

* `Cslib.Crypto.Encryption.lorToSingleAt`: single-challenge adversary fixing the embedded query
  index.
* `Cslib.Crypto.Encryption.lorToSingle`: strict-PPT reduction sampling the index via
  `ProbComp.sampleDyadicIndex (Q n)`.
* `Cslib.Crypto.Encryption.lorHybridDistinguisherOn`, `Cslib.Crypto.Encryption.lorHybridGameOn`:
  hybrid experiment encrypting the first `split` queries under `bit = true` and the remaining
  queries under `bit = false`.

## Main results

* `Cslib.Crypto.Encryption.isPPT_lorToSingleAt`, `Cslib.Crypto.Encryption.isPPT_lorToSingle`:
  uniform strict-PPT certificates for `lorToSingleAt` and `lorToSingle`.
* `Cslib.Crypto.Encryption.lorHybridGameOn_step_gap`: single-step hybrid gap identity.
* `Cslib.Crypto.Encryption.eval_gameOn_lorToSingle`: mixture decomposition of `lorToSingle`.
* `Cslib.Crypto.Encryption.advantage_lorGameOn_eq`: exact strict-PPT identity
  `CPAadv[A, E] = dyadicSize (Q n) · SSadv[lorToSingle, E]`.
* `Cslib.Crypto.Encryption.advantage_lorGameOn_eq_uniform`: literal `Q n` book equality when
  `0 < Q n` and the index is sampled uniformly over `Fin (Q n)`.
* `Cslib.Crypto.Encryption.INDCPAOn.lorINDCPAOn`,
  `Cslib.Crypto.Encryption.INDCPAOf.lorINDCPAOf`, `Cslib.Crypto.Encryption.INDCPA.lorINDCPA`,
  `Cslib.Crypto.Encryption.WordINDCPA.wordLoRINDCPA`: asymptotic Theorem 11.1.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.3.2, Theorem 11.1 (pp. 439–440).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Saved state and hybrid reduction -/

/-- Saved state passed from `choose` to `guess` in `lorToSingleAt` and `lorToSingle`. -/
private structure LoRToSingleState where
  /-- Whether the sampled cut index `split` was strictly less than `Q n`. -/
  active : Bool
  /-- Public key forwarded to the suffix simulation. -/
  pk : List Bool
  /-- Embedded challenge query index (`0`-based). -/
  split : ℕ
  /-- Saved adversary state after query `split`. -/
  stateA : List Bool
  /-- Prefix ciphertext transcript returned to the adversary up to query `split`. -/
  transcript : List (List Bool)

/-- Framing encoding of `LoRToSingleState`. -/
private dec_structure encLoRToSingleState lorToSingleStateDecoder : LoRToSingleState where
  active : Decoder.bool, pk : Decoder.bits, split : Decoder.unary, stateA : Decoder.bits,
  transcript : (Decoder.list Decoder.bits)

/-- Encoded inactive state returned when `split ≥ Q n`. -/
private def rejectLoRToSingleState : List Bool :=
  encLoRToSingleState ⟨false, [], 0, [], []⟩

@[simp] private theorem decode_rejectLoRToSingleState :
    lorToSingleStateDecoder.decode rejectLoRToSingleState = ⟨false, [], 0, [], []⟩ :=
  lorToSingleStateDecoder.decode_enc ⟨false, [], 0, [], []⟩

private noncomputable def dummyMsg {Msg : Type} (adversary : LoRAdversaryOf Msg) : Msg :=
  (PMF.support_nonempty (ProbComp.eval (adversary.query 0 [] []))).some.msg₀

/-- Single-challenge semantic-security adversary wrapping `adversary : LoRAdversaryOf Msg` at a
fixed hybrid index `split : ℕ` (0-based; corresponds to `ω = split + 1` in [BonehShoup2023],
Theorem 11.1, p. 440). -/
noncomputable def lorToSingleAt {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (split : ℕ) : AdversaryOf Msg where
  choose n pk :=
    if decide (split < Q n) then do
      let st₀ ← adversary.start n pk
      let mid ← lorRunOn valid encrypt adversary n pk true split (st₀, [])
      let choice ← adversary.query n mid.1 mid.2
      return ⟨choice.toMessagePair,
        encLoRToSingleState ⟨true, pk, split, choice.state, mid.2⟩⟩
    else
      let m := dummyMsg adversary
      return { msg₀ := m, msg₁ := m, state := rejectLoRToSingleState }
  guess n state ct :=
    let decoded := lorToSingleStateDecoder.decode state
    if decoded.active then do
      let final ← lorRunOn valid encrypt adversary n decoded.pk false
        (Q n - decoded.split - 1) (decoded.stateA, ct :: decoded.transcript)
      adversary.guess n final.1 final.2
    else
      pure false

/-- Strict-PPT single-challenge semantic-security adversary wrapping `adversary : LoRAdversaryOf`,
sampling the embedded query index via `ProbComp.sampleDyadicIndex (Q n)` so the sampler runs in
strict fair-coin polynomial time with zero approximation error. -/
noncomputable def lorToSingle {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) : AdversaryOf Msg where
  choose n pk := do
    let split ← ProbComp.sampleDyadicIndex (Q n)
    (lorToSingleAt valid encrypt Q adversary split).choose n pk
  guess n state ct :=
    (lorToSingleAt valid encrypt Q adversary 0).guess n state ct

/-! ### Uniform strict PPT certificates -/

private theorem isPPTOn_lorToSingleAt_choose {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg) :
    IsPPTOn (encProd (encProd encUnary encBits) encUnary) (encChoiceOut encMsg)
      (fun p => (lorToSingleAt valid encrypt Q adversary p.2).choose p.1.1 p.1.2) := by
  have hrun := isPPTOn_lorRunOn hvalid hencrypt hadversary
    (input := encProd (encProd (encProd encUnary encBits) encUnary) encBits)
    (security := fun q => q.1.1.1) (pk := fun q => q.1.1.2) (bit := fun _ => true)
    (count := fun q => q.1.2) (initial := fun q => (q.2, []))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt [encLoRLoopState])
  realize_ppt [lorToSingleAt]

/-- `lorToSingleAt` is uniformly strict PPT in `AdversaryOf.IsPPT encMsg`: `hvalid`, `hencrypt`,
and `hQ` certify the prefix/suffix simulation (`valid`, `encrypt`, and the iteration count
`Q n`). -/
theorem isPPT_lorToSingleAt {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg) (split : ℕ) :
    (lorToSingleAt valid encrypt Q adversary split).IsPPT encMsg where
  choose := by
    have _ := isPPTOn_lorToSingleAt_choose hvalid hencrypt hQ hadversary
    realize_ppt
  guess := by
    have hrun := isPPTOn_lorRunOn hvalid hencrypt hadversary (input := encGuessInput)
      (security := fun p => p.1)
      (pk := fun p => (lorToSingleStateDecoder.decode p.2.1).pk)
      (bit := fun _ => false)
      (count := fun p => Q p.1 - (lorToSingleStateDecoder.decode p.2.1).split - 1)
      (initial := fun p =>
        ((lorToSingleStateDecoder.decode p.2.1).stateA,
          p.2.2 :: (lorToSingleStateDecoder.decode p.2.1).transcript))
      (by realize_ppt [encGuessInput]) (by realize_ppt [encGuessInput]) (by realize_ppt)
      (by realize_ppt [encGuessInput]) (by realize_ppt [encGuessInput, encLoRLoopState])
    realize_ppt [lorToSingleAt, encGuessInput]

/-- `lorToSingle` is uniformly strict PPT in `AdversaryOf.IsPPT encMsg`: `hvalid`, `hencrypt`,
and `hQ` certify the dyadic sampler and simulated prefix/suffix queries. -/
theorem isPPT_lorToSingle {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {Q : ℕ → ℕ} {adversary : LoRAdversaryOf Msg}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT encMsg) :
    (lorToSingle valid encrypt Q adversary).IsPPT encMsg where
  choose := by
    have _ := isPPTOn_lorToSingleAt_choose hvalid hencrypt hQ hadversary
    realize_ppt [lorToSingle]
  guess := (isPPT_lorToSingleAt hvalid hencrypt hQ hadversary 0).guess

/-! ### Hybrid games and exact advantage identity -/

/-- Hybrid `split`-step distinguisher for `Q`-query left-or-right security: encrypt the first
`min split (Q n)` queries under `bit = true` and the remaining `Q n - split` queries under
`bit = false`. -/
noncomputable def lorHybridDistinguisherOn {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (split : ℕ) : Distinguisher :=
  fun n pk => do
    let st₀ ← adversary.start n pk
    let mid ← lorRunOn valid encrypt adversary n pk true (min split (Q n)) (st₀, [])
    let final ← lorRunOn valid encrypt adversary n pk false (Q n - split) mid
    adversary.guess n final.1 final.2

/-- Hybrid `Q`-query left-or-right chosen-plaintext experiment at index `split : ℕ`. -/
noncomputable def lorHybridGameOn {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (split n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  lorHybridDistinguisherOn valid encrypt Q adversary split n keys.1

@[simp] theorem eval_lorHybridGameOn_zero {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (n : ℕ) :
    ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adversary 0 n) =
      ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n) := by
  simp only [lorHybridGameOn, lorHybridDistinguisherOn, lorGameOn, lorDistinguisherOn,
    Nat.zero_min, Nat.sub_zero, lorRunOn, OracleComp.iterate_zero, pure_bind]

@[simp] theorem eval_lorHybridGameOn_of_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) {split n : ℕ} (hle : Q n ≤ split) :
    ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adversary split n) =
      ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n) := by
  simp only [lorHybridGameOn, lorHybridDistinguisherOn, lorGameOn, lorDistinguisherOn,
    Nat.min_eq_right hle, Nat.sub_eq_zero_of_le hle, lorRunOn, OracleComp.iterate_zero, pure_bind]

/-- **Single-step hybrid identity for adaptive left-or-right CPA**
([BonehShoup2023], Section 11.3.2, Theorem 11.1, printed p. 440): for every `split : ℕ`, the
signed gap between `lorHybridGameOn ... split n` and `lorHybridGameOn ... (split + 1) n` equals
the signed single-challenge gap of `lorToSingleAt ... split`. -/
theorem lorHybridGameOn_step_gap {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (split n : ℕ) :
    (Game.succProbability
        (ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adversary split n)) : ℝ) -
      Game.succProbability
        (ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adversary (split + 1) n)) =
      (Game.succProbability
        (ProbComp.eval
          (gameOn valid keyGen encrypt
            (lorToSingleAt valid encrypt Q adversary split) false n)) : ℝ) -
      Game.succProbability
        (ProbComp.eval
          (gameOn valid keyGen encrypt
            (lorToSingleAt valid encrypt Q adversary split) true n)) := by
  by_cases hlt : split < Q n
  · have hrem0 : Q n - split = (Q n - split - 1) + 1 := by omega
    have lhs_eq (bit : Bool) :
        ProbComp.eval
          (lorHybridGameOn valid keyGen encrypt Q adversary (Bool.rec split (split + 1) bit) n) =
          (do
            let keys ← ProbComp.eval (keyGen n)
            let st₀ ← ProbComp.eval (adversary.start n keys.1)
            let mid ← ProbComp.eval (lorRunOn valid encrypt adversary n keys.1 true split (st₀, []))
            let choice ← ProbComp.eval (adversary.query n mid.1 mid.2)
            let c ← ProbComp.eval
              (if valid n keys.1 choice.msg₀ choice.msg₁ then
                encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
              else pure [])
            let final ← ProbComp.eval
              (lorRunOn valid encrypt adversary n keys.1 false (Q n - split - 1)
                (choice.state, c :: mid.2))
            ProbComp.eval (adversary.guess n final.1 final.2)) := by
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, lorHybridGameOn, lorHybridDistinguisherOn,
          Nat.min_eq_left hlt.le]
        have htail (pk : List Bool) (mid : List Bool × List (List Bool)) :
            lorRunOn valid encrypt adversary n pk false (Q n - split) mid =
              lorStepOn valid encrypt adversary n pk false mid >>=
                lorRunOn valid encrypt adversary n pk false (Q n - split - 1) := by
          unfold lorRunOn; conv_lhs => rw [hrem0, OracleComp.iterate_succ_bind]
        simp_rw [htail]
        simp only [lorStepOn, pmf_norm, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, lorHybridGameOn, lorHybridDistinguisherOn, Nat.min_eq_left hlt,
          Nat.sub_add_eq (Q n) split 1]
        have hfront (pk st₀) : lorRunOn valid encrypt adversary n pk true (split + 1) (st₀, []) =
            lorRunOn valid encrypt adversary n pk true split (st₀, []) >>=
              lorStepOn valid encrypt adversary n pk true := OracleComp.iterate_succ _ _ _
        simp_rw [hfront]
        simp only [lorStepOn, pmf_norm, ↓reduceIte]
    have rhs_eq (bit : Bool) :
        ProbComp.eval
          (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary split) bit n) =
          (do
            let keys ← ProbComp.eval (keyGen n)
            let st₀ ← ProbComp.eval (adversary.start n keys.1)
            let mid ← ProbComp.eval (lorRunOn valid encrypt adversary n keys.1 true split (st₀, []))
            let choice ← ProbComp.eval (adversary.query n mid.1 mid.2)
            if valid n keys.1 choice.msg₀ choice.msg₁ then
              let c ← ProbComp.eval
                (encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀))
              let final ← ProbComp.eval
                (lorRunOn valid encrypt adversary n keys.1 false (Q n - split - 1)
                  (choice.state, c :: mid.2))
              ProbComp.eval (adversary.guess n final.1 final.2)
            else PMF.pure false) := by
      simp only [gameOn, lorToSingleAt, decide_eq_true hlt, ↓reduceIte, pmf_norm,
        apply_ite ProbComp.eval, lorToSingleStateDecoder.decode_enc]
    rw [lhs_eq false, lhs_eq true, rhs_eq false, rhs_eq true]
    simp only [PMF.monad_bind_eq_bind]
    refine Game.succProbability_sub_eq_of_add_eq ?_
    refine PMF.bind_apply_add_eq_on_support fun keys _ =>
      PMF.bind_apply_add_eq_on_support fun st₀ _ =>
      PMF.bind_apply_add_eq_on_support fun mid _ =>
      PMF.bind_apply_add_eq_on_support fun choice _ => ?_
    cases valid n keys.1 choice.msg₀ choice.msg₁
    · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]
    · exact add_comm _ _
  · have hle := Nat.le_of_not_lt hlt
    have heqR (bit : Bool) : ProbComp.eval
        (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary split) bit n) =
        PMF.pure false := by
      simp only [gameOn, lorToSingleAt, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
        pmf_norm, apply_ite ProbComp.eval, decode_rejectLoRToSingleState, PMF.bind_const, ite_self]
    rw [eval_lorHybridGameOn_of_le valid keyGen encrypt Q adversary hle,
      eval_lorHybridGameOn_of_le valid keyGen encrypt Q adversary (Nat.le_succ_of_le hle),
      sub_self, heqR false, heqR true, sub_self]

/-- Running `lorToSingle` in `gameOn` averages `lorToSingleAt` uniformly over
`Fin (dyadicSize (Q n))`, padding indices `i.val ≥ Q n` with `PMF.pure false`. -/
theorem eval_gameOn_lorToSingle {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid keyGen encrypt (lorToSingle valid encrypt Q adversary) bit n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind fun i =>
        if i.val < Q n then
          ProbComp.eval
            (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary i.val) bit n)
        else PMF.pure false := by
  simp only [gameOn, lorToSingle, ProbComp.eval_sampleDyadicIndex, pmf_norm]
  pmf_swap with i
  by_cases hi : i.val < Q n
  · simp only [hi, ↓reduceIte]; rfl
  · rw [ite_eq_right_of_eq_false (c := i.val < Q n) (h := eq_false hi)]
    simp only [lorToSingleAt, decide_eq_false hi, Bool.false_eq_true, ↓reduceIte,
      apply_ite ProbComp.eval, decode_rejectLoRToSingleState, pmf_norm, PMF.bind_const, ite_self]

/-- Both exact identities at once: the cut index is uniform on `Fin capacity` with
`Q n ≤ capacity`, and indices `≥ Q n` output `false`. -/
private theorem advantage_lorGameOn_eq_mixture {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (n capacity : ℕ) [NeZero capacity] (hle : Q n ≤ capacity) :
    Game.advantage
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n)) =
      capacity *
        Game.advantage
          ((PMF.uniformOfFintype (Fin capacity)).bind fun i =>
            if i.val < Q n then
              ProbComp.eval
                (gameOn valid keyGen encrypt
                  (lorToSingleAt valid encrypt Q adversary i.val) false n)
            else PMF.pure false)
          ((PMF.uniformOfFintype (Fin capacity)).bind fun i =>
            if i.val < Q n then
              ProbComp.eval
                (gameOn valid keyGen encrypt
                  (lorToSingleAt valid encrypt Q adversary i.val) true n)
            else PMF.pure false) := by
  have hred := Game.succProbability_hybrid_reduction _ _ _ (Q n) capacity hle 1 fun split _ => by
    simpa only [one_mul] using lorHybridGameOn_step_gap valid keyGen encrypt Q adversary split n
  rw [eval_lorHybridGameOn_zero, eval_lorHybridGameOn_of_le valid keyGen encrypt Q adversary le_rfl,
    mul_one] at hred
  exact Game.advantage_eq_mul_of_sub_eq (by simpa only [NNReal.coe_natCast] using hred)

/-- **Quantitative Theorem 11.1 (exact strict-PPT reduction equality):** for every `n`, the
`Q`-query left-or-right CPA advantage of `adversary` equals `dyadicSize (Q n)` times the
single-challenge semantic-security advantage of the certified adversary `lorToSingle valid encrypt
Q adversary`. The factor is `dyadicSize (Q n) ≤ 2 * (Q n + 1)` (`dyadicSize_le`) instead of the
printed `Q n`, so that sampling the embedded query index runs in strict fair-coin polynomial time
([BonehShoup2023], Section 11.3.2, Theorem 11.1, printed pp. 439–440). -/
theorem advantage_lorGameOn_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n)) =
      dyadicSize (Q n) *
        Game.advantage
          (ProbComp.eval
            (gameOn valid keyGen encrypt (lorToSingle valid encrypt Q adversary) false n))
          (ProbComp.eval
            (gameOn valid keyGen encrypt (lorToSingle valid encrypt Q adversary) true n)) := by
  rw [eval_gameOn_lorToSingle, eval_gameOn_lorToSingle]
  exact advantage_lorGameOn_eq_mixture valid keyGen encrypt Q adversary n _
    (lt_dyadicSize (Q n)).le

/-- **Quantitative Theorem 11.1 (exact printed equality `CPAadv[A, E] = Q · SSadv[B, E]`):**
when `0 < Q n` (`[NeZero (Q n)]`), the `Q`-query left-or-right CPA advantage of `adversary` equals
`Q n` times the advantage between the two uniform mixtures over `i : Fin (Q n)` of the
single-challenge games of `lorToSingleAt valid encrypt Q adversary i`. The mixture is the book's
`B`; it is not the game of one `AdversaryOf` and has no PPT certificate here
([BonehShoup2023], Section 11.3.2, Theorem 11.1, printed pp. 439–440). -/
theorem advantage_lorGameOn_eq_uniform {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (Q : ℕ → ℕ)
    (adversary : LoRAdversaryOf Msg) (n : ℕ) [NeZero (Q n)] :
    Game.advantage
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n)) =
      Q n *
        Game.advantage
          ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
            ProbComp.eval
              (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary i.val) false n))
          ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
            ProbComp.eval
              (gameOn valid keyGen encrypt
                (lorToSingleAt valid encrypt Q adversary i.val) true n)) := by
  simpa only [Fin.is_lt, ↓reduceIte] using
    advantage_lorGameOn_eq_mixture valid keyGen encrypt Q adversary n (Q n) le_rfl

/-! ### Asymptotic Theorem 11.1 -/

/-- **Theorem 11.1 ([BonehShoup2023], §11.3.2, printed p. 439):** single-challenge semantic
security under admissibility predicate `valid` implies `Q`-query left-or-right CPA security.
- `hvalid`: `valid` must be computable in polynomial time because `lorToSingle` evaluates it to
  filter simulated prefix and suffix queries.
- `hencrypt`: `encrypt` must be uniformly strict PPT because `lorToSingle` directly encrypts
  simulated prefix and suffix queries under `pk` (and `hencrypt.length_le` together with the
  adversary's bounded-prefix `state_growth` and `msg_length_le` bounds keeps the transcript
  polynomially bounded across all `Q n` adaptive rounds without any external ciphertext-length
  cap).
- `hQ`: `Q` must be computable in unary polynomial time so `lorToSingle` can sample the hybrid cut,
  iterate `Q n` steps in strict PPT, and bound `dyadicSize (Q n)` polynomially. -/
theorem INDCPAOn.lorINDCPAOn {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {Q : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (h : INDCPAOn valid encMsg keyGen encrypt) :
    LoRINDCPAOn valid encMsg keyGen encrypt Q := by
  intro adversary hadversary
  have hsingleNeg := h (lorToSingle valid encrypt Q adversary)
    (isPPT_lorToSingle hvalid hencrypt hQ hadversary)
  negligible using fun n => (advantage_lorGameOn_eq valid keyGen encrypt Q adversary n).le

/-- **Theorem 11.1 (unrestricted messages):** unrestricted `INDCPAOf` implies `LoRINDCPAOf`.
- `hencrypt`: `encrypt` must be uniformly strict PPT so `lorToSingle` can simulate prefix/suffix
  queries.
- `hQ`: `Q` must be computable in unary polynomial time to execute and certify the reduction. -/
theorem INDCPAOf.lorINDCPAOf {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {Q : ℕ → ℕ}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (h : INDCPAOf encMsg keyGen encrypt) :
    LoRINDCPAOf encMsg keyGen encrypt Q :=
  h.lorINDCPAOn (ComputableInPolyTime.const true) hencrypt hQ

/-- **Theorem 11.1 (single-bit messages):** `INDCPA` implies `LoRINDCPA`.
- `hencrypt`: `encrypt` must be uniformly strict PPT so `lorToSingle` can simulate prefix/suffix
  queries.
- `hQ`: `Q` must be computable in unary polynomial time to execute and certify the reduction. -/
theorem INDCPA.lorINDCPA
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)} {Q : ℕ → ℕ}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (h : INDCPA keyGen encrypt) :
    LoRINDCPA keyGen encrypt Q :=
  h.lorINDCPAOn (ComputableInPolyTime.const true) hencrypt hQ

/-- **Theorem 11.1 (bit-word messages, equal-length rule):** `WordINDCPA` implies `WordLoRINDCPA`.
- `hencrypt`: `encrypt` must be uniformly strict PPT so `lorToSingle` can simulate prefix/suffix
  queries.
- `hQ`: `Q` must be computable in unary polynomial time to execute and certify the reduction. -/
theorem WordINDCPA.wordLoRINDCPA
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)} {Q : ℕ → ℕ}
    (hencrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, k, msg⟩ => encrypt n k msg))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (h : WordINDCPA keyGen encrypt) :
    WordLoRINDCPA keyGen encrypt Q :=
  h.lorINDCPAOn ((by polytime)) hencrypt hQ

end Cslib.Crypto.Encryption

end
