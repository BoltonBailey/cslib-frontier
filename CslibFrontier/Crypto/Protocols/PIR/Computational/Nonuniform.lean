/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.Nonuniform
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Family

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Families
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Nonuniform Privacy for Growing Families of Single-Server cPIR Protocols

Query privacy for `SingleServerCPIRFamily` against adversaries with polynomial advice, tracked
under #13761. `SingleServerCPIRFamily.IsCompPrivate` quantifies over index sequences computable in
polynomial time from `1ⁿ`, because a uniform distinguisher cannot hard-wire an arbitrary index pair
at every parameter. `IsNonuniformPrivate` drops that restriction: along every pair of partial index
sequences whose encodings have polynomially bounded length, the server-query ensembles are
`NonuniformlyIndistinguishable`. The index sequences need not be computable; they reach the
reduction as advice.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsNonuniformPrivate`:
  nonuniform indistinguishability of server queries along arbitrary polynomially bounded index
  sequences.

## Main results

* `SingleServerCPIRFamily.IsNonuniformPrivate.isCompPrivate`: nonuniform privacy implies the
  uniform `IsCompPrivate`.
* `SingleServerCPIRFamily.nonuniformINDCPAOn_isNonuniformPrivate`,
  `SingleServerCPIRFamily.nonuniformWordINDCPA_isNonuniformPrivate`:
  `Encryption.NonuniformINDCPAOn` (and `Encryption.NonuniformWordINDCPA`) imply nonuniform privacy
  for every family whose server query matches `pkCiphertextQuery` on plaintexts of polynomially
  bounded length.

## Scope and modeling boundaries

* **Advice model**: as for `NonuniformlyIndistinguishable`, a distinguisher is one uniform strict
  PPT program reading a polynomially bounded advice word, clocked on its whole input.
* **Empty-fiber safety**: as for `IsCompPrivate`, index sequences are partial (`Option (ι n)`), and
  both ensembles are `PMF.pure []` wherever either sequence abstains, so an empty fiber `ι n₀` never
  collapses privacy across inhabited fibers.
* **Bounded index encodings**: reductions pass the encoded indices or derived plaintexts as
  advice, so the definition asks the index encodings `encIdx n i` to have polynomially bounded
  length.

## References

This module is an **original** nonuniform counterpart of
`CslibFrontier.Crypto.Protocols.PIR.Computational.Family`, motivated by the privacy notion of
[KushilevitzOstrovsky1997] (no internal theorem numbers are claimed).

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped Encryption

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

/-- Nonuniform asymptotic query privacy over growing database shapes, novel to this library: along
every pair of partial index sequences `i₀, i₁ : ∀ n, Option (ι n)` whose optional `encIdx n`
encodings (under `encSilentOption encBits`) have polynomially bounded length, the server-query
ensembles at security parameters where both sequences are `some` (and `PMF.pure []` otherwise) are
`NonuniformlyIndistinguishable`. Compared with `IsCompPrivate`, the index sequences need not be
computable, matching the nonuniform adversaries of standard single-server cPIR privacy (motivated by
[KushilevitzOstrovsky1997]). Plausible: unconditionally satisfied by query-independent families,
implies `IsCompPrivate` (`IsNonuniformPrivate.isCompPrivate`), implied by
`Encryption.NonuniformWordINDCPA` via `nonuniformWordINDCPA_isNonuniformPrivate`, and falsified by
index-leaking families. -/
@[expose] def IsNonuniformPrivate (P : SingleServerCPIRFamily ι β)
    (encIdx : ∀ n, ι n ↪ List Bool) : Prop :=
  ∀ i₀ i₁ : ∀ n, Option (ι n),
    PolynomiallyBounded (fun n => (encSilentOption encBits ((i₀ n).map (encIdx n))).length) →
    PolynomiallyBounded (fun n => (encSilentOption encBits ((i₁ n).map (encIdx n))).length) →
    NonuniformlyIndistinguishable
      (fun n => match i₀ n, i₁ n with
        | some a₀, some _ => ProbComp.eval (P.serverQuery n a₀)
        | _, _ => PMF.pure [])
      (fun n => match i₀ n, i₁ n with
        | some _, some a₁ => ProbComp.eval (P.serverQuery n a₁)
        | _, _ => PMF.pure [])

/-- Nonuniform privacy implies uniform privacy along polynomial-time index sequences: such
sequences have polynomially bounded encodings, and a uniform distinguisher ignores empty advice. -/
theorem IsNonuniformPrivate.isCompPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} (h : P.IsNonuniformPrivate encIdx) :
    P.IsCompPrivate encIdx := fun i₀ i₁ h₀ h₁ =>
  (h i₀ i₁ h₀.polynomiallyBounded_length_unary
    h₁.polynomiallyBounded_length_unary).computationallyIndistinguishable

/-! ### Nonuniform IND-CPA implies nonuniform privacy -/

/-- The reduction's advice at `n`: the plaintext pair `(encodeIdx n a₀, encodeIdx n a₁)` (when
both sequences are `some`) and the distinguisher's own advice word. -/
private def privacyAdvice (encodeIdx : ∀ n, ι n → List Bool) (i₀ i₁ : ∀ n, Option (ι n))
    (advice : ℕ → List Bool) (n : ℕ) : List Bool :=
  encProd encBits encBits
    (encSilentOption (encProd encBits encBits)
      (match i₀ n, i₁ n with
        | some a₀, some a₁ => some (encodeIdx n a₀, encodeIdx n a₁)
        | _, _ => none),
      advice n)

private theorem polynomiallyBounded_privacyAdvice {encodeIdx : ∀ n, ι n → List Bool}
    {i₀ i₁ : ∀ n, Option (ι n)} {advice : ℕ → List Bool}
    (h₀ : PolynomiallyBounded
      (fun n => (encSilentOption encBits ((i₀ n).map (encodeIdx n))).length))
    (h₁ : PolynomiallyBounded
      (fun n => (encSilentOption encBits ((i₁ n).map (encodeIdx n))).length))
    (hadvice : PolynomiallyBounded (fun n => (advice n).length)) :
    PolynomiallyBounded (fun n => (privacyAdvice encodeIdx i₀ i₁ advice n).length) := by
  refine ((((PolynomiallyBounded.const 4).mul (h₀.add h₁)).add (.const 4)).add
    hadvice).mono_of_le fun n => ?_
  simp only [privacyAdvice, length_encProd, encBits_apply]
  cases i₀ n <;> cases i₁ n <;> simp [encSilentOption]
  omega

/-- The advised word adversary that reads the plaintext pair from its advice, challenges with it,
and runs `test` on the public key and challenge ciphertext. -/
private def queryTestToAdvisedWordAdversary
    (test : (ℕ × List Bool) × List Bool → ProbComp Bool) :
    Encryption.AdvisedAdversaryOf (List Bool) where
  choose := fun ⟨⟨_, advice⟩, pk⟩ =>
    let pair := undelimit advice
    pure ({
      msg₀ := undelimit pair.tail, msg₁ := dropDelimited pair.tail,
      state := pair.headD false :: encProd encBits encBits (pk, dropDelimited advice) })
  guess n st ct :=
    if st.headD false then
      test ((n, dropDelimited st.tail), encProd encBits encBits (undelimit st.tail, ct))
    else
      pure false

private theorem isPPT_queryTestToAdvisedWordAdversary
    {test : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (htest : IsPPTOn encAdvisedInput encBool test) :
    (queryTestToAdvisedWordAdversary test).IsPPT encBits := by
  unfold encAdvisedInput encAdvisedInputWith at htest
  refine ⟨?_, ?_⟩
  · unfold encAdvisedInput encAdvisedInputWith
    realize_ppt [queryTestToAdvisedWordAdversary]
  · unfold Encryption.encGuessInput
    realize_ppt [queryTestToAdvisedWordAdversary]

/-- One reduction for a fixed distinguisher advice family: IND-CPA with the advice
`privacyAdvice encodeIdx i₀ i₁ advice` makes the server-query ensembles along `i₀, i₁`
indistinguishable with the advice `advice`. -/
private theorem indistinguishableWithAdvice_of_indcpaOnWithAdvice
    {P : SingleServerCPIRFamily ι β} {encodeIdx : ∀ n, ι n → List Bool}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hvalid : ∀ n, ∀ pk ∈ ((ProbComp.eval (keyGen n)).map Prod.fst).support, ∀ i₀ i₁ : ι n,
      valid n pk (encodeIdx n i₀) (encodeIdx n i₁) = true)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeIdx n i)))
    {i₀ i₁ : ∀ n, Option (ι n)} {advice : ℕ → List Bool}
    (hIND : Encryption.INDCPAOnWithAdvice valid encBits (privacyAdvice encodeIdx i₀ i₁ advice)
      keyGen encryptWord) :
    IndistinguishableWithAdvice advice
      (fun n => match i₀ n, i₁ n with
        | some a₀, some _ => ProbComp.eval (P.serverQuery n a₀)
        | _, _ => PMF.pure [])
      (fun n => match i₀ n, i₁ n with
        | some _, some a₁ => ProbComp.eval (P.serverQuery n a₁)
        | _, _ => PMF.pure []) := by
  intro test htest
  refine (hIND _ (isPPT_queryTestToAdvisedWordAdversary htest)).congr fun n => ?_
  cases h₀ : i₀ n <;> cases h₁ : i₁ n
  · simp [Encryption.eval_gameOn, Encryption.AdvisedAdversaryOf.withAdvice,
      queryTestToAdvisedWordAdversary, privacyAdvice, h₀, h₁, encSilentOption, pmf_norm]
  · simp [Encryption.eval_gameOn, Encryption.AdvisedAdversaryOf.withAdvice,
      queryTestToAdvisedWordAdversary, privacyAdvice, h₀, h₁, encSilentOption, pmf_norm]
  · simp [Encryption.eval_gameOn, Encryption.AdvisedAdversaryOf.withAdvice,
      queryTestToAdvisedWordAdversary, privacyAdvice, h₀, h₁, encSilentOption, pmf_norm]
  · rename_i a₀ a₁
    have hgame (bit : Bool) : ProbComp.eval (Encryption.gameOn valid keyGen encryptWord
        ((queryTestToAdvisedWordAdversary test).withAdvice (privacyAdvice encodeIdx i₀ i₁ advice))
        bit n) = distinguishingGame (ProbComp.eval (P.serverQuery n (if bit then a₁ else a₀)))
          (fun word => test ((n, advice n), word)) := by
      rw [Encryption.eval_gameOn, hquery, pkCiphertextQuery_eq]
      refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun pk =>
        (ProbComp.eval (encryptWord n pk (encodeIdx n (if bit then a₁ else a₀)))).bind fun ct =>
          ProbComp.eval (test ((n, advice n), encProd encBits encBits (pk, ct))))
        fun pk hpk => ?_).trans ?_
      · have hv := hvalid n pk hpk a₀ a₁
        cases bit <;> simp [Encryption.AdvisedAdversaryOf.withAdvice,
          queryTestToAdvisedWordAdversary, privacyAdvice, h₀, h₁, encSilentOption, hv, pmf_norm]
      · simp [distinguishingGame_eq_bind, pmf_norm]
    simp only [hgame, h₀, h₁, Bool.false_eq_true, ↓reduceIte]

/-- `Encryption.NonuniformINDCPAOn` implies nonuniform family privacy: if `(keyGen, encryptWord)`
is nonuniformly `INDCPAOn valid`-secure, the family's server query at `i : ι n` is the public-key
ciphertext query on a plaintext `encodeIdx n i`, the plaintexts satisfy `valid` under every
supported public key, and they have polynomially bounded length along index sequences with
polynomially bounded encodings, then the family is nonuniformly private. The plaintext encoder
need not be computable: the reduction reads the plaintext pair from its advice. -/
theorem nonuniformINDCPAOn_isNonuniformPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} {encodeIdx : ∀ n, ι n → List Bool}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hIND : Encryption.NonuniformINDCPAOn valid encBits keyGen encryptWord)
    (hbound : ∀ i : ∀ n, Option (ι n),
      PolynomiallyBounded (fun n => (encSilentOption encBits ((i n).map (encIdx n))).length) →
      PolynomiallyBounded (fun n => (encSilentOption encBits ((i n).map (encodeIdx n))).length))
    (hvalid : ∀ n, ∀ pk ∈ ((ProbComp.eval (keyGen n)).map Prod.fst).support, ∀ i₀ i₁ : ι n,
      valid n pk (encodeIdx n i₀) (encodeIdx n i₁) = true)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeIdx n i))) :
    P.IsNonuniformPrivate encIdx := fun i₀ i₁ h₀ h₁ _ hadvice =>
  indistinguishableWithAdvice_of_indcpaOnWithAdvice hvalid hquery
    (hIND _ (polynomiallyBounded_privacyAdvice (hbound i₀ h₀) (hbound i₁ h₁) hadvice))

/-- `Encryption.NonuniformWordINDCPA` implies nonuniform family privacy: if `(keyGen, encryptWord)`
is nonuniformly `WordINDCPA`-secure, the family's server query at `i : ι n` is the public-key
ciphertext query on a plaintext `encodeIdx n i`, all plaintexts at one parameter have the same
length, and they have polynomially bounded length along index sequences with polynomially bounded
encodings, then the family is nonuniformly private. -/
theorem nonuniformWordINDCPA_isNonuniformPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} {encodeIdx : ∀ n, ι n → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hIND : Encryption.NonuniformWordINDCPA keyGen encryptWord)
    (hbound : ∀ i : ∀ n, Option (ι n),
      PolynomiallyBounded (fun n => (encSilentOption encBits ((i n).map (encIdx n))).length) →
      PolynomiallyBounded (fun n => (encSilentOption encBits ((i n).map (encodeIdx n))).length))
    (hlen : ∀ n (i₀ i₁ : ι n), (encodeIdx n i₀).length = (encodeIdx n i₁).length)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord n (encodeIdx n i))) :
    P.IsNonuniformPrivate encIdx :=
  nonuniformINDCPAOn_isNonuniformPrivate hIND hbound
    (fun n _ _ i₀ i₁ => by simp [hlen n i₀ i₁]) hquery

/- A family whose server query is a constant-ciphertext public-key query meets every hypothesis
of `nonuniformWordINDCPA_isNonuniformPrivate`, so it is nonuniformly private. -/
private example (encIdx : ∀ n, Fin (n + 1) ↪ List Bool) :
    (⟨fun n _ => (fun q => ([], q)) <$>
        pkCiphertextQuery (fun _ => pure ([], [])) (fun _ _ _ => pure []) n [],
      fun _ _ _ => [], fun _ _ _ _ => false⟩ :
      SingleServerCPIRFamily (fun n => Fin (n + 1))).IsNonuniformPrivate encIdx :=
  nonuniformWordINDCPA_isNonuniformPrivate (keyGen := fun _ => pure ([], []))
    (encryptWord := fun _ _ _ => pure []) (encodeIdx := fun _ _ => [])
    (fun _ _ _ _ => negligible_zero.congr fun n => by
      simp [Encryption.gameOn, Game.advantage])
    (fun i _ => (PolynomiallyBounded.const 1).mono_of_le fun n => by
      cases i n <;> simp [encSilentOption])
    (fun _ _ _ => rfl)
    (fun n i => by simp [serverQuery_eq, pkCiphertextQuery_eq, pmf_norm])

end SingleServerCPIRFamily

end Cslib.Crypto.Protocols.PIR.Computational
