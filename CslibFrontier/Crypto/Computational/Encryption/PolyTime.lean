/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Encoding
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.EncLen

/-!
# Native runtime of the chosen-message experiment

The actual experiment composes key generation, message selection, encryption and guessing.
Native certificates charge the complete sampled public key, saved adversary state and challenge
ciphertext; no independent bound on those intermediate values is assumed.

## Main results

* `Cslib.Crypto.Encryption.isPPTOn_gameOn`, `Cslib.Crypto.Encryption.isPPTOn_game`: the
  experiments are uniform strict PPT when their inputs are efficiently computed, the admissibility
  predicate is computable in polynomial time, and the honest algorithms and adversary have native
  certificates.
* `Cslib.Crypto.Encryption.AdversaryOf.IsPPT.restrict`: restricting a uniform strict PPT adversary
  by a polynomial-time admissibility predicate keeps it uniform strict PPT.
* `Cslib.Crypto.Encryption.INDCPAOf.indcpaOn`, `Cslib.Crypto.Encryption.INDCPAOf.wordINDCPA`:
  unrestricted IND-CPA implies IND-CPA under every polynomial-time admissibility predicate, in
  particular `WordINDCPA` for bit-word encryption.
* `Cslib.Crypto.Encryption.INDCPAOf.preprocess_msg`: precomposing encryption with a uniform
  polynomial-time message map preserves unrestricted `INDCPAOf`.
* `Cslib.Crypto.Encryption.exists_keyLength_bound`: key generation supplies an executable unary
  polynomial bounding all supported public and secret keys.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.2, Attack Game 11.1, p. 436.
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- The chosen-message experiment `gameOn valid` has a strict clock in the full encoded caller input
when `valid` is computable in polynomial time. -/
@[fun_prop]
theorem isPPTOn_gameOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, msg⟩ => encrypt n pk msg))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => gameOn valid keyGen encrypt adversary (bit a) (n a)) := by
  realize_ppt [gameOn]

/-- The unrestricted chosen-message experiment has a strict clock in the full encoded caller
input. -/
@[fun_prop]
theorem isPPTOn_game {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, msg⟩ => encrypt n pk msg))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => game keyGen encrypt adversary (bit a) (n a)) :=
  isPPTOn_gameOn (ComputableInPolyTime.const true) hkeyGen hencrypt
    hadversary hn hbit

/-- Restricting a uniform strict PPT adversary by a polynomial-time admissibility predicate keeps
it uniform strict PPT: `choose` additionally evaluates `valid` and prepends one bit to the saved
state, and `guess` branches on that bit. -/
theorem AdversaryOf.IsPPT.restrict {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary) :
    AdversaryOf.IsPPT encMsg (adversary.restrict valid) where
  choose := by realize_ppt [AdversaryOf.restrict]
  guess := by realize_ppt [AdversaryOf.restrict]

/-- Unrestricted IND-CPA implies IND-CPA under every polynomial-time admissibility predicate. -/
theorem INDCPAOf.indcpaOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : INDCPAOf encMsg keyGen encrypt)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool) :
    INDCPAOn valid encMsg keyGen encrypt := by
  intro adversary hadversary
  simpa only [eval_game_restrict] using
    h (adversary.restrict valid) (hadversary.restrict hvalid)

/-- Unrestricted bit-word IND-CPA implies `WordINDCPA`. -/
theorem INDCPAOf.wordINDCPA
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (h : INDCPAOf encBits keyGen encrypt) :
    WordINDCPA keyGen encrypt :=
  h.indcpaOn (by realize_ppt)

/-- Precomposing encryption with a uniform polynomial-time message transformation preserves
unrestricted `INDCPAOf` across arbitrary message encodings. -/
theorem INDCPAOf.preprocess_msg {Msg₁ Msg₂ : Type}
    {encMsg₁ : Msg₁ ↪ List Bool} {encMsg₂ : Msg₂ ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg₁ → ProbComp (List Bool)}
    (h : INDCPAOf encMsg₁ keyGen encrypt)
    (pre : ℕ → Msg₂ → Msg₁)
    (hpre : ComputableInPolyTime (fun p : ℕ × Msg₂ => pre p.1 p.2)
      (encProd encUnary encMsg₂) encMsg₁) :
    INDCPAOf encMsg₂ keyGen (fun κ pk m => encrypt κ pk (pre κ m)) := by
  intro adv hadv
  let adv' : AdversaryOf Msg₁ :=
    { choose := fun κ pk => do
        let c ← adv.choose κ pk
        return ⟨⟨pre κ c.msg₀, pre κ c.msg₁⟩, c.state⟩
      guess := adv.guess }
  have hadv' : adv'.IsPPT encMsg₁ := by
    refine ⟨?_, hadv.guess⟩
    have hf : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ChoiceOut Msg₂ =>
          ChoiceOut.mk ⟨pre p.1.1 p.2.msg₀, pre p.1.1 p.2.msg₁⟩ p.2.state)
        (encProd (encProd encUnary encBits) (encChoiceOut encMsg₂)) (encChoiceOut encMsg₁) := by
      have hdecC : ComputableInPolyTime
          (fun c : ChoiceOut Msg₂ => (c.toMessagePair, c.state))
          (encChoiceOut encMsg₂) (encProd (encMessagePair encMsg₂) encBits) :=
        .of_eq fun _ => rfl
      have htoM : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ChoiceOut Msg₂ => p.2.toMessagePair)
          (encProd (encProd encUnary encBits) (encChoiceOut encMsg₂))
          (encMessagePair encMsg₂) :=
        (ComputableInPolyTime.fst' hdecC).comp (ComputableInPolyTime.snd' .id')
      have hst : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ChoiceOut Msg₂ => p.2.state)
          (encProd (encProd encUnary encBits) (encChoiceOut encMsg₂)) encBits :=
        (ComputableInPolyTime.snd' hdecC).comp (ComputableInPolyTime.snd' .id')
      have hm0 := encMessagePair_msg₀_polyTime htoM
      have hm1 := encMessagePair_msg₁_polyTime htoM
      exact encChoiceOut_mk_polyTime encMsg₁ (by realize_ppt) hst
    exact (hadv.choose.on.map_with
      (f := fun p (c : ChoiceOut Msg₂) =>
        ChoiceOut.mk ⟨pre p.1 c.msg₀, pre p.1 c.msg₁⟩ c.state) hf).congr fun _ => by
      simp only [adv', bind_pure_comp]
  have heq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (game keyGen (fun κ pk m => encrypt κ pk (pre κ m)) adv bit κ) =
        ProbComp.eval (game keyGen encrypt adv' bit κ) := by
    cases bit <;> simp [game, gameOn, adv', pmf_norm]
  simpa only [heq] using h adv' hadv'

/-- Strict PPT key generation supplies an executable unary polynomial bounding the total public
and secret key material on every supported execution. No width function is assumed computable. -/
theorem exists_keyLength_bound {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen) :
    ∃ c d : ℕ,
      ComputableInPolyTime (fun n => c * (n + 1) ^ d) encUnary encUnary ∧
      ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
        keys.1.length + keys.2.length ≤ c * (n + 1) ^ d := by
  obtain ⟨c, d, hlength⟩ := hkeyGen.length_le
  refine ⟨c, d, by fun_prop, fun n keys hkeys => ?_⟩
  have hbound := hlength n keys hkeys
  enc_len at hbound

end Cslib.Crypto.Encryption
