/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.ConstForgeExtension
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Crypto.Computational.FlipHeadBit
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.HashFamily.UniformOffset
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Authenticated Encryption Bounds and Linear Dependence on Decryption Queries

Provides query-bounded (`AEWithinQueries` and `Game.WithinQueries`) transfers, a one-time
AE example showing linear dependence on decryption queries, and concrete malleability and
missing-integrity separations complementing
`CslibFrontier/Crypto/Computational/Encryption/Authenticated/`:

* **Query-bounded concrete transfers (`AEWithinQueries` / `Game.WithinQueries`):** reuses
  `Cslib.Crypto.AEWithinQueries` (`Authenticated.Reductions`) and
  `SymmetricCipher.advantage_ccaGame_le_sum` / `SymmetricCipher.advantage_ccaOneTimeGame_le_sum`
  (`Authenticated.AEImpliesCCA`) to derive the upper bound `εCPA n r.1 + 2 * r.2 * εCI n r.1`
  (`cca_indistinguishableWithin_queries_of_ae`, `cca_withinQueries_of_ae`,
  `ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE`, avoiding `dyadicSize` overhead).
  Because `AEWithinQueries` and `Game.WithinQueries` charge `0` for private samples and impose
  no runtime or description-size bounds, `cca_indistinguishableWithin_queries_of_ae` is expected
  to be non-vacuous only below a key-length barrier `r.1 < K n + 2` (for `n ≥ 1` and
  `r.1 ≥ K n + 2`, exhaustive key search over keys of length at most `K n` from `keyGen_ppt`
  would break `εCPA` without runtime bounds; not formalized here); uniform strict-PPT
  computational `AE ⇒ INDCCA` and `1AE ⇒ 1CCA` live in `Authenticated.AEImpliesCCA`.
* **Non-vacuous `1AE ⇒ 1CCA` witness and `Qd`-scaling sharpness (`otpLinearHashCipher`):**
  one-time pad encryption authenticated with a strongly universal linear-hash affine tag
  (`A * c ⊕ B`) has **exact `0`** one-time CPA advantage (`otpLinearHashCipher_oneTimeCPA_zero`)
  and `≤ 2 ^ (-tagLen n)` one-time ciphertext integrity (`otpLinearHashCipher_oneTimeCI_le`)
  against unbounded adversaries. The resulting `1CCA` bound is below one whenever
  `2 * qd < 2 ^ tagLen n`. If `2 ^ (-tagLen n)` is negligible, the cipher satisfies asymptotic
  `OneTimeAuthenticatedEncryption` and hence `OneTimeINDCCA`. Multi-query `INDCPA` fails for every
  tag length. An original/folklore `(1, qd)`-query attack (`tagGuessCCAAdv`, query-bounded only
  with no `IsOraclePPT` certificate since `BitString.enumList (tagLen n)` builds all
  `2 ^ tagLen n` tags) achieves exact advantage `qd / 2 ^ tagLen n` for `1 ≤ n` and
  `qd ≤ 2 ^ tagLen n`. This matches the upper bound up to a factor of two.
* **Malleability and missing-integrity separations:** `AEWithinQueries n (1, 1)` certification for
  `maulCCAAdversary`, exact `= 1` CCA refutations via `Game.IndistinguishableWithin.not_of_lt`,
  `OneTimeINDCPA ∧ ¬ OneTimeINDCCA` on the zero-tag case `otpLinearHashCipher (fun _ => 0) _`,
  and conditional `AEWithinQueries`-preserving concrete `constForgeExtension` CCA lifts plus an
  unconditional `< 1` `1CCA` vs `0`-query `1CI` separation (`INDCCA ⇏ 1CI` only up to the
  `constForgeExtension` premise and `0`-query `1CI` refutation).

## Main definitions

* `Cslib.Crypto.otpLinearHashCipher`: one-time pad with affine linear-hash MAC (`1AE ⇒ 1CCA`
  non-vacuity and linear-`Qd` sharpness witness, and zero-tag `1CPA ∧ ¬ 1CCA` witness).
* `Cslib.Crypto.tagGuessCCAAdv`: original/folklore `(1, qd)`-query decryption-tag guessing
  distinguisher against `otpLinearHashCipher` (query-bounded only, no `IsOraclePPT` certificate).

## Main results

* `Cslib.Crypto.cca_indistinguishableWithin_queries_of_ae`,
  `Cslib.Crypto.cca_withinQueries_of_ae`,
  `Cslib.Crypto.ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE`: concrete upper bounds
  `εCPA n r.1 + 2 * r.2 * εCI n r.1` for separate query budgets, also specialized to a total budget.
* `Cslib.Crypto.otpLinearHashCipher_oneTimeCPA_zero`,
  `Cslib.Crypto.otpLinearHashCipher_oneTimeINDCPA`,
  `Cslib.Crypto.otpLinearHashCipher_oneTimeCI_le`,
  `Cslib.Crypto.otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries`,
  `Cslib.Crypto.oneTimeAuthenticatedEncryption_otpLinearHashCipher`,
  `Cslib.Crypto.not_indcpa_otpLinearHashCipher`,
  `Cslib.Crypto.aeWithinQueries_tagGuessCCAAdv`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_otpLinearHashCipher_tagGuess`: non-vacuous `1AE` witness
  and linear-`Qd` sharpness lower bound.
* `Cslib.Crypto.aeWithinQueries_maulCCAAdversary`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_maulCCAAdversary_eq_one`,
  `Cslib.Crypto.not_ccaOneTime_indistinguishableWithin_of_maul`,
  `Cslib.Crypto.otpLinearHashCipher_zero_bitFlip_maul`,
  `Cslib.Crypto.not_oneTimeINDCCA_otpLinearHashCipher_zero`,
  `Cslib.Crypto.aeWithinQueries_simConstForgeCCA`,
  `Cslib.Crypto.constForgeExtension_cca_indistinguishableWithin_queries`,
  `Cslib.Crypto.constForgeExtension_ccaOneTime_indistinguishableWithin_queries`,
  `Cslib.Crypto.not_ciOneTime_succWithin_constForgeExtension`: malleability and missing-integrity
  concrete separations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapter 9, Sections 9.1 and 9.2.1–9.2.3 (Theorem 9.1, pp. 357–365).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Query-Bounded Concrete Transfers (`AEWithinQueries`, `WithinQueries`) -/

section ConcreteQueryTransfers

private theorem ccaWithinQueries_of_sum_le (E : SymmetricCipher)
    {cpa : OracleDistinguisher → Bool → ℕ → ProbComp Bool}
    {ci : CIAdversary → ℕ → ProbComp Bool} {cca : CCAAdversary → Bool → ℕ → ProbComp Bool}
    (hsum : ∀ (ctBound Qd : ℕ → ℕ) (adv : CCAAdversary) (n : ℕ),
      SymmetricCipher.IsDecryptionQueryBounded (adv n []) (Qd n) →
      E.CiphertextLengthLE n (ctBound n) →
      (Game.advantage (ProbComp.eval (cca adv false n))
          (ProbComp.eval (cca adv true n)) : ℝ) ≤
        (∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
          (ci (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j false adv) n)) : ℝ)) +
        (Game.advantage
          (ProbComp.eval (cpa (SymmetricCipher.ccaToCPAAdversary ctBound adv) false n))
          (ProbComp.eval (cpa (SymmetricCipher.ccaToCPAAdversary ctBound adv) true n)) : ℝ) +
        ∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
          (ci (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true adv) n)) : ℝ))
    {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cpa adv false n))
      (fun adv n => ProbComp.eval (cpa adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin (fun adv n => ProbComp.eval (ci adv n)) Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca adv false n))
      (fun adv n => ProbComp.eval (cca adv true n))
      AEWithinQueries (fun n r => εCPA n r.1 + 2 * (r.2 : ℝ≥0) * εCI n r.1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n r adv hadv
  have hcpa := NNReal.coe_le_coe.mpr (hCPA n r.1 _
    (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded
      ctBound adv n [] hadv.1))
  have hci (bit : Bool) : ∑ j ∈ Finset.range r.2,
      (Game.succProbability (ProbComp.eval
        (ci (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j bit adv) n)) : ℝ) ≤
      (r.2 : ℝ) * (εCI n r.1 : ℝ) := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range r.2) fun j _ => NNReal.coe_le_coe.mpr (hCI n r.1 _
        (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded
          ctBound j bit adv n [] hadv.1))
  refine NNReal.coe_le_coe.mp ((hsum ctBound (fun _ => r.2) adv n hadv.2 (hctBound n)).trans ?_)
  dsimp only
  exact (add_le_add (add_le_add (hci false) hcpa) (hci true)).trans_eq (by
    push_cast
    ring)

section AEQueries

variable (E : SymmetricCipher) {εCPA εCI : ℕ → ℕ → ℝ≥0}
  (hCPA : Game.IndistinguishableWithin
    (fun adv n => ProbComp.eval (E.cpaGame adv false n))
    (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries εCPA)
  (hCI : Game.SuccWithin
    (fun adv n => ProbComp.eval (E.ciGame adv n)) Game.WithinQueries εCI)
include hCPA hCI

/-- **Concrete `AE ⇒ IND-CCA` query-bounded transfer (`AEWithinQueries`):**
an information-theoretic `(εCPA, εCI)` cipher against `Game.WithinQueries` adversaries achieves
`AEWithinQueries` IND-CCA advantage at most `εCPA n r.1 + 2 * r.2 * εCI n r.1` (without
`dyadicSize` loss). Because `Game.WithinQueries` and `AEWithinQueries` charge `0` for private
samples and impose no runtime or description-size bounds, this bound is expected to be non-vacuous
only below a key-length barrier `r.1 < K n + 2` (for `n ≥ 1` and `r.1 ≥ K n + 2`, exhaustive key
search over keys of length at most `K n` from `keyGen_ppt` would break `hCPA` without runtime
bounds; not formalized here). -/
theorem cca_indistinguishableWithin_queries_of_ae :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n))
      AEWithinQueries (fun n r => εCPA n r.1 + 2 * (r.2 : ℝ≥0) * εCI n r.1) :=
  ccaWithinQueries_of_sum_le E E.advantage_ccaGame_le_sum hCPA hCI

/-- Specialization of `cca_indistinguishableWithin_queries_of_ae` to total query budgets
`Game.WithinQueries`. -/
theorem cca_withinQueries_of_ae :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n))
      Game.WithinQueries (fun n q => εCPA n q + 2 * (q : ℝ≥0) * εCI n q) :=
  (cca_indistinguishableWithin_queries_of_ae E hCPA hCI).of_within
    (fun _ q => (q, q)) (fun _ _ _ hq => aeWithinQueries_of_withinQueries hq)

end AEQueries

/-- **Concrete `1AE ⇒ 1CCA` query-bounded transfer (`AEWithinQueries`):** an `(ε1CPA, ε1CI)`
one-time AE cipher achieves `1CCA` advantage at most `ε1CPA n r.1 + 2 * r.2 * ε1CI n r.1`. -/
theorem ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE (E : SymmetricCipher)
    {ε1CPA ε1CI : ℕ → ℕ → ℝ≥0}
    (h1CPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε1CPA)
    (h1CI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciOneTimeGame adv n)) Game.WithinQueries ε1CI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv true n))
      AEWithinQueries (fun n r => ε1CPA n r.1 + 2 * (r.2 : ℝ≥0) * ε1CI n r.1) :=
  ccaWithinQueries_of_sum_le E E.advantage_ccaOneTimeGame_le_sum h1CPA h1CI

end ConcreteQueryTransfers

/-! ### Section 2: Non-Vacuous `1AE ⇒ 1CCA` Witness and Linear-`Qd` Sharpness -/

section OTPLinearHashWitness

private theorem otpKey_take {n : ℕ} {kEnc kA kB : List Bool} (hEnc : kEnc.length = n) :
    (kEnc ++ kA ++ kB).take n = kEnc := by
  rw [List.append_assoc, List.take_left' hEnc]

private theorem otpKey_mid {m n : ℕ} {kEnc kA kB : List Bool} (hEnc : kEnc.length = n)
    (hA : kA.length = m * n) :
    ((kEnc ++ kA ++ kB).drop n).take (m * n) = kA := by
  rw [List.append_assoc, List.drop_left' hEnc, List.take_left' hA]

private theorem otpKey_drop {m n : ℕ} {kEnc kA kB : List Bool} (hEnc : kEnc.length = n)
    (hA : kA.length = m * n) :
    (kEnc ++ kA ++ kB).drop (n + m * n) = kB :=
  List.drop_left' (by simp [hEnc, hA])

private theorem runWith_map_fst_of_const_empty {S α : Type}
    (oracle : Unit × List Bool → StateT S PMF (List Bool)) (s₀ : S)
    (hor : ∀ q, oracle q s₀ = PMF.pure ([], s₀)) (prog : FunctionOracleComp Unit α) :
    (∀ a s', (a, s') ∈ (ProbOracleComp.runWith oracle prog s₀).support → s' = s₀) ∧
      (ProbOracleComp.runWith oracle prog s₀).map Prod.fst =
        (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s)) prog ()).map Prod.fst := by
  have hstay : ∀ q s, s = s₀ → ∀ a s', (a, s') ∈ (oracle q s).support → s' = s₀ :=
    fun q _ hs _ _ hx =>
      (Prod.mk.inj (by simpa only [hs, hor q, PMF.mem_support_pure_iff] using hx)).2
  exact ⟨ProbOracleComp.runWith_invariant oracle (· = s₀) hstay prog s₀ rfl,
    ProbOracleComp.runWith_map_fst_of_invariant _ _ (fun _ => ()) (· = s₀) hstay
      (fun q _ hs => by rw [hs, hor q, PMF.pure_map]) prog s₀ rfl⟩

private theorem uniformList_map_zipWith_xor_left (w : List Bool) :
    (BitString.uniformList w.length).map (List.zipWith xor w) = BitString.uniformList w.length := by
  have hcomm : List.zipWith xor w = (fun kB => List.zipWith xor kB w) := funext fun kB =>
    List.ext_getElem (by simp [Nat.min_comm]) fun _ _ _ => by simp [Bool.xor_comm]
  rw [hcomm]
  exact BitString.uniformList_map_zipWith_xor w

private theorem uniformList_bind_zipWith_xor {β : Type} {n : ℕ} {m : List Bool}
    (hm : m.length = n) (f : List Bool → PMF β) :
    (BitString.uniformList n).bind (fun k => f (List.zipWith xor k m)) =
      (BitString.uniformList n).bind f := by
  have h := congrArg (·.bind f) (hm ▸ BitString.uniformList_map_zipWith_xor m)
  rwa [PMF.bind_map] at h

private theorem eval_cpaOneTime_xorPad_eq {α : Type} (n : ℕ)
    (auxSample : ProbComp α) (mkCt : α → List Bool → ProbComp (List Bool))
    (program : FunctionOracleComp Unit Bool) (already : Bool) :
    ((BitString.uniformList n).bind fun kEnc =>
      (ProbComp.eval auxSample).bind fun kAux =>
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) (aq : Bool) =>
            if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (undelimit req.2)))).map (·, true)
            else PMF.pure ([], aq))
          program already).map Prod.fst) =
    ((BitString.uniformList n).bind fun kEnc =>
      (ProbComp.eval auxSample).bind fun kAux =>
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) (aq : Bool) =>
            if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (dropDelimited req.2)))).map
                (·, true)
            else PMF.pure ([], aq))
          program already).map Prod.fst) := by
  induction program using ProbOracleComp.induction generalizing already with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    simp_rw [PMF.bind_comm _ (ProbComp.eval (ProbComp.unifFin m))]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun coin _ => ih coin already
  | query_bind req cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    by_cases hcond : (!already && (undelimit req.2).length == n &&
        (dropDelimited req.2).length == n) = true
    · simp only [hcond, ↓reduceIte, PMF.bind_map, Function.comp_def]
      obtain ⟨⟨rfl, hm0⟩, hm1⟩ := by
        simpa only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using hcond
      have htrue (sel : List Bool → List Bool) (kEnc : List Bool) (kAux : α) (ct : List Bool) :=
        (runWith_map_fst_of_const_empty
          (fun (q : Unit × List Bool) (aq : Bool) =>
            if !aq && (undelimit q.2).length == n && (dropDelimited q.2).length == n then
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (sel q.2)))).map (·, true)
            else PMF.pure ([], aq))
          true (fun _ => rfl) (cont ct)).2
      simp_rw [htrue]
      let body (c : List Bool) : PMF Bool :=
        (ProbComp.eval auxSample).bind fun kAux =>
          (ProbComp.eval (mkCt kAux c)).bind fun ct =>
            (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s)) (cont ct) ()).map
              Prod.fst
      exact (uniformList_bind_zipWith_xor hm0 body).trans
        (uniformList_bind_zipWith_xor hm1 body).symm
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih [] already

section OTPLinearHashAPI

variable (tagLen : ℕ → ℕ) (htag : ComputableInPolyTime tagLen encUnary encUnary)

/-- One-time pad encryption authenticated with a strongly universal binary linear-hash affine tag
`wordHash (tagLen n) kA c ⊕ kB`: exact `0` one-time CPA and `≤ 2 ^ (-tagLen n)` one-time CI. -/
noncomputable def otpLinearHashCipher : SymmetricCipher where
  keyGen n := do
    let kEnc ← BitString.sampleList n
    let kA ← BitString.sampleList (tagLen n * n)
    let kB ← BitString.sampleList (tagLen n)
    return kEnc ++ kA ++ kB
  encrypt n k msg :=
    let c := List.zipWith xor (k.take n) msg
    let tag := List.zipWith xor
      (BitString.LinearHash.wordHash (tagLen n) ((k.drop n).take (tagLen n * n)) c)
      (k.drop (n + tagLen n * n))
    pure (c ++ tag)
  decrypt n k ct :=
    if ct.length == n + tagLen n then
      let c := ct.take n
      let expected := List.zipWith xor
        (BitString.LinearHash.wordHash (tagLen n) ((k.drop n).take (tagLen n * n)) c)
        (k.drop (n + tagLen n * n))
      if ct.drop n == expected then some (List.zipWith xor (k.take n) c) else none
    else none
  ctSpace n ct := ct.length == n + tagLen n
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by fun_prop
  decrypt_encrypt := fun n k hk msg hmsg ct hct => by
    supp_cases hk [BitString.eval_sampleList] with ⟨kEnc, hkEnc, kA, hkA, kB, hkB, rfl⟩
    supp_cases hct
    have hkEncLen := BitString.length_of_mem_support_uniformList hkEnc
    have hkALen := BitString.length_of_mem_support_uniformList hkA
    have hkBLen := BitString.length_of_mem_support_uniformList hkB
    have hcLen : (List.zipWith xor kEnc msg).length = n := by simp [hkEncLen, hmsg]
    simp only [otpKey_take hkEncLen, otpKey_mid hkEncLen hkALen, otpKey_drop hkEncLen hkALen,
      List.length_append, hcLen, List.length_zipWith, BitString.LinearHash.length_wordHash, hkBLen,
      min_self, beq_self_eq_true, ↓reduceIte, List.drop_left' hcLen, List.take_left' hcLen]
    exact congrArg some (BitString.zipWith_xor_self_left kEnc msg (hkEncLen.trans hmsg.symm))
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp [h]

private theorem otpLinearHashCipher_decrypt {n : ℕ}
    {kEnc kA kB ct : List Bool} (hEnc : kEnc.length = n) (hA : kA.length = tagLen n * n) :
    (otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) ct =
      if ct.length == n + tagLen n &&
          ct.drop n ==
            List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA (ct.take n)) kB
      then some (List.zipWith xor kEnc (ct.take n))
      else none := by
  dsimp only [otpLinearHashCipher]
  simp only [otpKey_take hEnc, otpKey_mid hEnc hA, otpKey_drop hEnc hA]
  by_cases hlen : ct.length = n + tagLen n <;> simp [hlen]

private theorem otpLinearHashCipher_decrypt_append {n : ℕ}
    {kEnc kA kB c tag : List Bool} (hEnc : kEnc.length = n) (hA : kA.length = tagLen n * n)
    (hc : c.length = n) (htagLen : tag.length = tagLen n) :
    (otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) (c ++ tag) =
      if tag == List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c) kB then
        some (List.zipWith xor kEnc c)
      else none := by
  rw [otpLinearHashCipher_decrypt tagLen htag hEnc hA, List.length_append, hc, htagLen,
    beq_self_eq_true, Bool.true_and, List.drop_left' hc, List.take_left' hc]

/-- **Exact `0` one-time CPA advantage for `otpLinearHashCipher`:** holds unconditionally against
every `OracleDistinguisher`. -/
theorem otpLinearHashCipher_oneTimeCPA_zero (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary false n))
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary true n)) = 0 := by
  let aux : ProbComp (List Bool × List Bool) :=
    BitString.sampleList (tagLen n * n) >>= fun kA => (kA, ·) <$> BitString.sampleList (tagLen n)
  let mkCt (p : List Bool × List Bool) (c : List Bool) : ProbComp (List Bool) :=
    pure (c ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) p.1 c) p.2)
  have heval (bit : Bool) :
      ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary bit n) =
        ((BitString.uniformList n).bind fun kEnc =>
          (ProbComp.eval aux).bind fun kAux =>
            (ProbOracleComp.runWith
              (fun (req : Unit × List Bool) (aq : Bool) =>
                if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
                  (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc
                    (if bit then dropDelimited req.2 else undelimit req.2)))).map (·, true)
                else PMF.pure ([], aq))
              (adversary n []) false).map Prod.fst) := by
    simp only [SymmetricCipher.cpaOneTimeGame, otpLinearHashCipher,
      SymmetricCipher.oneTimeCPAEncryptionOracle, aux, BitString.eval_sampleList,
      ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kEnc hkEnc =>
      Probability.PMF.bind_congr_on_support _ _ _ fun kA hkA =>
        Probability.PMF.bind_congr_on_support _ _ _ fun kB _ => ?_
    have hEnc := BitString.length_of_mem_support_uniformList hkEnc
    have hA := BitString.length_of_mem_support_uniformList hkA
    simp only [otpKey_take hEnc, otpKey_mid hEnc hA, otpKey_drop hEnc hA, mkCt,
      apply_ite ProbComp.eval, pmf_norm]
    exact (PMF.bind_pure_comp Prod.fst _).symm
  rw [heval false, heval true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eval_cpaOneTime_xorPad_eq n aux mkCt (adversary n []) false, Game.advantage_self]

/-- Asymptotic `OneTimeINDCPA` for `otpLinearHashCipher tagLen htag`. -/
theorem otpLinearHashCipher_oneTimeINDCPA :
    (otpLinearHashCipher tagLen htag).OneTimeINDCPA := fun adv _ => by
  simp only [otpLinearHashCipher_oneTimeCPA_zero]
  negligible

private theorem otpLinearHash_postQuery_le {n : ℕ} (kEnc c0 : List Bool)
    (hkEnc : kEnc.length = n) (hc0 : c0.length = n)
    (cont : List Bool → FunctionOracleComp Unit (List Bool)) :
    ((BitString.uniformList (tagLen n * n)).bind fun kA =>
      (BitString.uniformList (tagLen n)).bind fun kB =>
        let tag0 := List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval
            ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n (kEnc ++ kA ++ kB) q s))
          (cont (c0 ++ tag0)) [c0 ++ tag0]).bind fun out =>
            PMF.pure (!out.2.contains out.1 &&
              ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) out.1).isSome))
      true ≤ (1 : ℝ≥0∞) / 2 ^ tagLen n := by
  let m := tagLen n
  let m0 : BitString n := BitString.ofList n c0
  have hc0' : c0 = List.ofFn m0 := (BitString.ofFn_ofList hc0).symm
  let respond (t : BitString m) : PMF (List Bool) :=
    (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s))
      (cont (c0 ++ List.ofFn t)) ()).map Prod.fst
  have huni := (BitString.LinearHash.isDeltaUniversalHash_wordHash n m).bind_uniform_offset_le m0
    respond (fun ct' => BitString.ofList n (ct'.take n))
    (fun ct' => BitString.ofList m (ct'.drop n))
  rw [BitString.eval_sampleList, ← one_div] at huni
  refine (Probability.PMF.bind_apply_mono_on_support _ true fun kA hkA => ?_).trans huni
  have hkALen := BitString.length_of_mem_support_uniformList hkA
  rw [BitString.uniformList, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun offset _ => ?_
  have htagOf (c : List Bool) :
      List.zipWith xor (BitString.LinearHash.wordHash m kA c) (List.ofFn offset) =
      List.ofFn (BitString.ofList m (BitString.LinearHash.wordHash m kA c) + offset) := by
    rw [BitString.ofFn_add, BitString.ofFn_ofList (BitString.LinearHash.length_wordHash m kA c)]
  let t0 := BitString.ofList m (BitString.LinearHash.wordHash m kA (List.ofFn m0)) + offset
  let ct0 := c0 ++ List.ofFn t0
  have htag0 : List.zipWith xor (BitString.LinearHash.wordHash m kA c0) (List.ofFn offset) =
      List.ofFn t0 := hc0'.symm ▸ htagOf (List.ofFn m0)
  obtain ⟨hinv, hmapFst⟩ := runWith_map_fst_of_const_empty
    (fun q s => ProbComp.eval ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n
      (kEnc ++ kA ++ List.ofFn offset) q s))
    [ct0] (fun q => by simp [SymmetricCipher.oneTimeCIEncryptionOracle]) (cont ct0)
  dsimp only [Function.comp_def]
  rw [htag0, show (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n
        (kEnc ++ kA ++ List.ofFn offset) q s)) (cont ct0) [ct0]).bind
      (fun out => PMF.pure (!out.2.contains out.1 &&
        ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ List.ofFn offset)
          out.1).isSome)) =
      (respond t0).bind fun ct' => PMF.pure (decide (ct' ≠ ct0) &&
        ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ List.ofFn offset)
          ct').isSome) from by
    dsimp only [respond]
    rw [← hmapFst, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
    rw [hinv out.1 out.2 hout]
    by_cases h : out.1 = ct0 <;> simp [h]]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ct' _ => ?_
  by_cases hwin : (decide (ct' ≠ ct0) &&
      ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ List.ofFn offset)
        ct').isSome) = true
  · rw [hwin]
    obtain ⟨hne, hdec⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hwin
    simp only [otpLinearHashCipher_decrypt tagLen htag hkEnc hkALen] at hdec
    split_ifs at hdec with hok
    · obtain ⟨hlen, htagEq⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hok
      have hc' : (ct'.take n).length = n := by simp [hlen]
      have hmsgNe : BitString.ofList n (ct'.take n) ≠ m0 := fun heq => hne <| by
        have hsame : ct'.take n = c0 := by
          simpa only [BitString.ofFn_ofList hc', ← hc0'] using congrArg List.ofFn heq
        rw [← List.take_append_drop n ct', htagEq, hsame, htag0]
      have hhashEq := (congrArg (BitString.ofList m) (htagEq.trans (htagOf _))).trans
        (BitString.ofList_ofFn _)
      simp [hmsgNe, BitString.ofFn_ofList hc', hhashEq.symm]
    · simp at hdec
  · simp only [Bool.eq_false_iff.mpr hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

private theorem otpLinearHash_ciRun_preQuery_le {n : ℕ} (kEnc : List Bool)
    (hkEnc : kEnc.length = n) (program : FunctionOracleComp Unit (List Bool)) :
    ((BitString.uniformList (tagLen n * n)).bind fun kA =>
      (BitString.uniformList (tagLen n)).bind fun kB =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval
            ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n (kEnc ++ kA ++ kB) q s))
          program []).bind fun out =>
            PMF.pure (!out.2.contains out.1 &&
              ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) out.1).isSome))
      true ≤ (1 : ℝ≥0∞) / 2 ^ tagLen n := by
  induction program using ProbOracleComp.induction with
  | pure ct' =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, List.contains_nil, Bool.not_false,
      Bool.true_and]
    refine Probability.PMF.bind_uniformList_apply_true_le_of_unique
      (BitString.uniformList (tagLen n * n)) (tagLen n) _ (fun kA => List.zipWith xor
        (BitString.LinearHash.wordHash (tagLen n) kA (ct'.take n)) (ct'.drop n))
      fun kA hkA kB hkB hkBne => ?_
    rw [otpLinearHashCipher_decrypt tagLen htag hkEnc
      (BitString.length_of_mem_support_uniformList hkA)]
    by_cases hlen : ct'.length = n + tagLen n
    · have hneTag : ct'.drop n ≠
          List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA (ct'.take n)) kB :=
        fun h => hkBne <| by
          have h' := congrArg (List.zipWith xor
            (BitString.LinearHash.wordHash (tagLen n) kA (ct'.take n))) h
          rw [BitString.zipWith_xor_self_left _ kB
            (by simp [BitString.length_of_mem_support_uniformList hkB])] at h'
          exact h'.symm
      simp [hlen, beq_false_of_ne hneTag]
    · simp [hlen]
  | sample_bind m' cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    simp_rw [PMF.bind_comm _ (ProbComp.eval (ProbComp.unifFin m'))]
    exact Probability.PMF.bind_apply_le_on_support _ fun coin _ => ih coin
  | query_bind req cont ih =>
    by_cases hreq : req.2.length = n
    · refine (le_of_eq <| congrArg (fun p : PMF Bool => p true)
        (Probability.PMF.bind_congr_on_support _ _ _ fun kA hkA =>
          Probability.PMF.bind_congr_on_support _ _ _ fun kB _ => by
            have hA := BitString.length_of_mem_support_uniformList hkA
            simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil, hreq, beq_self_eq_true,
              Bool.true_and, ↓reduceIte, otpLinearHashCipher, pmf_norm, otpKey_take hkEnc,
              otpKey_mid hkEnc hA, otpKey_drop hkEnc hA])).trans
        (otpLinearHash_postQuery_le tagLen htag kEnc (List.zipWith xor kEnc req.2) hkEnc
          (by simp [hkEnc, hreq]) cont)
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil, beq_false_of_ne hreq,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      exact ih []

/-- **Information-theoretic `1CI` bound for `otpLinearHashCipher`:** every `CIAdversary` wins
`ciOneTimeGame` with probability at most `2 ^ (-tagLen n)`. -/
theorem otpLinearHashCipher_oneTimeCI_le (adversary : CIAdversary) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((otpLinearHashCipher tagLen htag).ciOneTimeGame adversary n)) ≤
      ((2 : ℝ≥0) ^ tagLen n)⁻¹ := by
  refine Game.succProbability_le_iff_apply_true_le.mpr ?_
  rw [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat, ← one_div]
  simp only [SymmetricCipher.ciOneTimeGame, otpLinearHashCipher, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.eval_run_interpret_eq_runWith,
    PMF.bind_bind, PMF.pure_bind]
  exact Probability.PMF.bind_apply_le_on_support _ fun kEnc hkEnc =>
    otpLinearHash_ciRun_preQuery_le tagLen htag kEnc
      (BitString.length_of_mem_support_uniformList hkEnc) (adversary n [])

/-- **Non-vacuous concrete `AEWithinQueries` `1CCA` bound for `otpLinearHashCipher`:**
advantage at most `2 * qd / 2 ^ tagLen n`. -/
theorem otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame adv true n))
      AEWithinQueries (fun n r => 2 * (r.2 : ℝ≥0) * ((2 : ℝ≥0) ^ tagLen n)⁻¹) := by
  simpa only [zero_add] using
    ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE
      (otpLinearHashCipher tagLen htag) (ε1CI := fun n _ => ((2 : ℝ≥0) ^ tagLen n)⁻¹)
      (fun n _ adv _ => (otpLinearHashCipher_oneTimeCPA_zero tagLen htag adv n).le)
      (fun n _ adv _ => otpLinearHashCipher_oneTimeCI_le tagLen htag adv n)

/-- Whenever `((2 : ℝ≥0) ^ tagLen n)⁻¹` is negligible, `otpLinearHashCipher` satisfies asymptotic
`OneTimeAuthenticatedEncryption`. -/
theorem oneTimeAuthenticatedEncryption_otpLinearHashCipher
    (hneg : Negligible fun n => ((2 : ℝ≥0) ^ tagLen n)⁻¹) :
    (otpLinearHashCipher tagLen htag).OneTimeAuthenticatedEncryption :=
  ⟨otpLinearHashCipher_oneTimeINDCPA tagLen htag,
   SymmetricCipher.OneTimeCiphertextIntegrity.of_negligible fun adv _ => by
     negligible using fun n => otpLinearHashCipher_oneTimeCI_le tagLen htag adv n⟩

/-- Deterministic encryption breaks multi-query `INDCPA` for every tag length. -/
theorem not_indcpa_otpLinearHashCipher : ¬ (otpLinearHashCipher tagLen htag).INDCPA :=
  SymmetricCipher.not_indcpa_of_deterministic _ 0 fun _ _ _ _ => ⟨_, ProbComp.eval_pure _⟩

end OTPLinearHashAPI

/-- Explicit `(1, qd)`-query distinguisher proving linear-`Qd` sharpness of Theorem 9.1 against
`otpLinearHashCipher` (query-bounded only, no `IsOraclePPT` certificate). -/
def tagGuessCCAAdv (tagLen qd : ℕ → ℕ) : CCAAdversary :=
  fun n _ => do
    let ct ← ProbOracleComp.query (false, encProd encBits encBits
      (List.replicate n false, List.replicate n true))
    let c' := flipHeadBit (ct.take n)
    ((BitString.enumList (tagLen n)).take (qd n)).foldlM (fun acc tag => do
      let reply ← ProbOracleComp.query (true, c' ++ tag)
      return acc || (reply == encSilentOption encBits
        (some (flipHeadBit (List.replicate n true))))) false

/-- `tagGuessCCAAdv tagLen qd` satisfies `AEWithinQueries n (1, qd n)` for every `n`. -/
theorem aeWithinQueries_tagGuessCCAAdv (tagLen qd : ℕ → ℕ) (n : ℕ) :
    AEWithinQueries n (1, qd n) (tagGuessCCAAdv tagLen qd) := by
  unfold tagGuessCCAAdv
  have hfold (w : Bool → ℕ) (c' : List Bool) :=
    OracleComp.IsCostBounded.foldlM (k := w true) (cost := Sum.elim (fun _ => 0) fun
        req : Bool × List Bool => w req.1)
      (f := fun acc tag => do
        let reply ← (ProbOracleComp.query (true, c' ++ tag) : FunctionOracleComp Bool (List Bool))
        return acc || (reply == encSilentOption encBits
          (some (flipHeadBit (List.replicate n true)))))
      (fun _ _ => (ProbOracleComp.isCostBounded_query_bind (n := 0)
        (cost := fun req : Bool × List Bool => w req.1) fun _ => .pure _ 0).mono
        (m := w true) (by simp)) false ((BitString.enumList (tagLen n)).take (qd n))
  refine ⟨(ProbOracleComp.isCostBounded_query_bind (n := 0)
      (cost := fun req : Bool × List Bool => if req.1 then 0 else 1) fun ct => by
        simpa using hfold (fun b => if b then 0 else 1) (flipHeadBit (ct.take n))).mono
      (m := 1) (by simp),
    (ProbOracleComp.isCostBounded_query_bind
        (n := ((BitString.enumList (tagLen n)).take (qd n)).length)
        (cost := fun req : Bool × List Bool => if req.1 then 1 else 0) fun ct => by
          simpa using hfold (fun b => if b then 1 else 0) (flipHeadBit (ct.take n))).mono
        (m := qd n) (by simp [List.length_take])⟩

private theorem tagGuessLoop_runWith_eval (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ}
    (kEnc kA kB c0 c' target : List Bool) (bit : Bool) (tags : List (List Bool))
    (hEnc : kEnc.length = n) (hA : kA.length = tagLen n * n)
    (hc0 : c0.length = n) (hc' : c'.length = n) (hcne : c' ≠ c0)
    (htags : ∀ tag ∈ tags, tag.length = tagLen n) (acc : Bool) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((otpLinearHashCipher tagLen htag).oneTimeCCAOracle n
        (kEnc ++ kA ++ kB) bit q s))
      (tags.foldlM (fun acc tag => do
        let reply ← ProbOracleComp.query (true, c' ++ tag)
        return acc || (reply == encSilentOption encBits (some target))) acc)
      [c0 ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB] =
    PMF.pure (acc || (tags.contains
      (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB) &&
        (List.zipWith xor kEnc c' == target)),
      [c0 ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB]) := by
  induction tags generalizing acc with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons tag rest ih =>
    have htagLen := htags tag (by simp)
    have hneCt : c' ++ tag ≠ c0 ++
        List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB := fun h => by
      have ht := congrArg (List.take n) h
      rw [List.take_left' hc', List.take_left' hc0] at ht
      exact hcne ht
    have hcond : (encSilentOption encBits
        ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) (c' ++ tag)) ==
        encSilentOption encBits (some target)) =
        ((List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB == tag) &&
          (List.zipWith xor kEnc c' == target)) := by
      rw [otpLinearHashCipher_decrypt_append tagLen htag (kB := kB) hEnc hA hc' htagLen]
      by_cases hm : tag = List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB
      · simp [hm, encSilentOption_some]
      · simp [hm, encSilentOption, Ne.symm hm]
    rw [List.foldlM_cons]
    simp only [bind_assoc, pure_bind, runWith_norm, SymmetricCipher.oneTimeCCAOracle,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_false_of_ne hneCt,
      Bool.false_eq_true, ↓reduceIte, pmf_norm, hcond, Bool.and_or_distrib_right]
    simpa only [SymmetricCipher.oneTimeCCAOracle, Bool.or_assoc] using
      ih (fun t ht => htags t (by simp [ht]))
        (acc || (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB == tag &&
          List.zipWith xor kEnc c' == target))

private theorem zipWith_xor_flipHeadBit {n : ℕ} (hn : 1 ≤ n) (k msg : List Bool)
    (hk : k.length = n) (hmsg : msg.length = n) :
    List.zipWith xor k (flipHeadBit (List.zipWith xor k msg)) = flipHeadBit msg := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | nil => simp at hk
  | cons k0 ks =>
    cases msg with
    | nil => simp at hmsg
    | cons m0 ms =>
      rw [flipHeadBit, List.zipWith_cons_cons, List.zipWith_cons_cons, List.headD_cons,
        List.tail_cons, BitString.zipWith_xor_self_left ks ms (by simp_all)]
      cases k0 <;> cases m0 <;> rfl

private theorem eval_ccaOneTimeGame_tagGuess (tagLen qd : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (hn : 1 ≤ n) (bit : Bool) :
    ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) bit n) =
      if bit then
        (BitString.uniformList (tagLen n)).map
          ((BitString.enumList (tagLen n)).take (qd n)).contains
      else PMF.pure false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let msg : List Bool := List.replicate (m + 1) bit
  let tgt : List Bool := flipHeadBit (List.replicate (m + 1) true)
  simp only [SymmetricCipher.ccaOneTimeGame, tagGuessCCAAdv, otpLinearHashCipher,
    SymmetricCipher.oneTimeCCAOracle, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    List.isEmpty_nil, List.length_replicate, beq_self_eq_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList, runWith_norm, pmf_norm]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kEnc hkEnc =>
    (Probability.PMF.bind_congr_on_support _ _ _ fun kA hkA => ?_).trans
      (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hEnc := BitString.length_of_mem_support_uniformList hkEnc
  have hA := BitString.length_of_mem_support_uniformList hkA
  have hmsgEq : (if bit then List.replicate (m + 1) true else List.replicate (m + 1) false) =
      msg := by cases bit <;> rfl
  have hc0Len : (List.zipWith xor kEnc msg).length = m + 1 := by simp [msg, hEnc]
  have hc'Len : (flipHeadBit (List.zipWith xor kEnc msg)).length = m + 1 := by
    rw [length_flipHeadBit_of_ne_nil (List.ne_nil_of_length_pos (hc0Len.symm ▸ Nat.succ_pos m)),
      hc0Len]
  have hexp := zipWith_xor_flipHeadBit (by omega) kEnc msg hEnc (by simp [msg])
  have hcmp : (flipHeadBit msg == tgt) = bit := by
    cases bit <;> simp [msg, tgt, List.replicate_succ, flipHeadBit]
  let w := BitString.LinearHash.wordHash (tagLen (m + 1)) kA
    (flipHeadBit (List.zipWith xor kEnc msg))
  let g := ((BitString.enumList (tagLen (m + 1))).take (qd (m + 1))).contains
  refine (Probability.PMF.bind_congr_on_support _ _
      (fun kB => PMF.pure (bit && g (List.zipWith xor w kB))) fun kB _ => ?_).trans ?_
  · simp only [otpKey_take hEnc, otpKey_mid hEnc hA, otpKey_drop hEnc hA, hmsgEq,
      List.take_left' hc0Len]
    have hloop := tagGuessLoop_runWith_eval tagLen htag kEnc kA kB
      (List.zipWith xor kEnc msg) (flipHeadBit (List.zipWith xor kEnc msg)) tgt bit
      ((BitString.enumList (tagLen (m + 1))).take (qd (m + 1))) hEnc hA hc0Len hc'Len
      (flipHeadBit_ne_self _)
      (fun t ht => BitString.length_of_mem_enumList (List.mem_of_mem_take ht)) false
    simp only [otpLinearHashCipher, SymmetricCipher.oneTimeCCAOracle, otpKey_take hEnc,
      otpKey_mid hEnc hA, otpKey_drop hEnc hA, tgt] at hloop
    rw [show (fun a : Bool × List (List Bool) => PMF.pure a.1) = PMF.pure ∘ Prod.fst from rfl,
      PMF.bind_pure_comp, hloop, PMF.pure_map, hexp, hcmp]
    cases bit <;> simp [g, w]
  · cases bit
    · simp [PMF.bind_const]
    · simp only [Bool.true_and, ↓reduceIte]
      have hmapXor := congrArg (PMF.map g) (uniformList_map_zipWith_xor_left w)
      simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, w,
        BitString.LinearHash.length_wordHash] using hmapXor

/-- **Linear-`Qd` sharpness lower bound for Theorem 9.1 (`1AE ⇒ 1CCA`):**
original/folklore witness (`tagGuessCCAAdv`, query-bounded only with no `IsOraclePPT` certificate).
For `1 ≤ n` and `qd n ≤ 2 ^ tagLen n`, `tagGuessCCAAdv tagLen qd` makes `(1, qd n)` queries
(`AEWithinQueries`) against `otpLinearHashCipher tagLen htag` and achieves exact `ccaOneTimeGame`
advantage `(qd n : ℝ≥0) / (2 : ℝ≥0) ^ tagLen n` (matching the `2 * qd * 2^(-tagLen n)` upper
bound up to the constant factor `2`). -/
theorem advantage_ccaOneTimeGame_otpLinearHashCipher_tagGuess (tagLen qd : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (hn : 1 ≤ n)
    (hqd : qd n ≤ 2 ^ tagLen n) :
    Game.advantage
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) false n))
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) true n)) =
      (qd n : ℝ≥0) / (2 : ℝ≥0) ^ tagLen n := by
  let tags := (BitString.enumList (tagLen n)).take (qd n)
  rw [eval_ccaOneTimeGame_tagGuess tagLen qd htag hn false,
    eval_ccaOneTimeGame_tagGuess tagLen qd htag hn true]
  simp only [Bool.false_eq_true, ↓reduceIte, Game.advantage_pure_false_left, Game.succProbability]
  have hprob : ((BitString.uniformList (tagLen n)).map tags.contains) true =
      ((qd n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ tagLen n)⁻¹) := by
    rw [BitString.uniformList_map_apply, div_eq_mul_inv,
      ← BitString.countP_enumList (tagLen n) tags.contains,
      ← List.take_append_drop (qd n) (BitString.enumList (tagLen n)), List.countP_append]
    have hfirst : tags.countP tags.contains = qd n :=
      (List.countP_eq_length.mpr fun _ hx => List.contains_iff_mem.mpr hx).trans
        (List.length_take_of_le (by simpa [BitString.length_enumList] using hqd))
    have hsecond : ((BitString.enumList (tagLen n)).drop (qd n)).countP tags.contains = 0 :=
      List.countP_eq_zero.mpr fun _ hx hmem =>
        (List.disjoint_of_nodup_append
          (by simpa only [tags, List.take_append_drop] using BitString.nodup_enumList (tagLen n))
          ).symm hx (List.contains_iff_mem.mp hmem)
    simp [tags, hfirst, hsecond]
  rw [hprob]
  ennreal_to_nnreal
  rw [div_eq_mul_inv]

end OTPLinearHashWitness

/-! ### Section 3: Malleability and Missing-Integrity Concrete Separations -/

section ConcreteSeparations

/-- `SymmetricCipher.maulCCAAdversary` satisfies `AEWithinQueries n (1, 1)`. -/
theorem aeWithinQueries_maulCCAAdversary (maul : ℕ → List Bool → List Bool)
    (target : Bool) (ctBound : ℕ → ℕ) (n : ℕ) :
    AEWithinQueries n (1, 1) (SymmetricCipher.maulCCAAdversary maul target ctBound) := by
  have hq (w : Bool → ℕ) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => w req.1)
        (SymmetricCipher.maulCCAAdversary maul target ctBound n []) (w false + w true) :=
    (ProbOracleComp.isCostBounded_query_map_bind (n := w true)
      (cost := fun req : Bool × List Bool => w req.1) fun _ =>
      (ProbOracleComp.isCostBounded_query_map_bind (n := 0)
        (cost := fun req : Bool × List Bool => w req.1) fun _ => .pure _ 0).mono
        (m := w true) (by simp)).mono (m := w false + w true) (by simp [Nat.add_comm])
  exact ⟨by simpa using hq (fun b => if b then 0 else 1),
    by simpa using hq (fun b => if b then 1 else 0)⟩

/-- Exact `= 1` one-time CCA advantage from a `1`-query ciphertext maul at `n ≥ 1`. -/
theorem advantage_ccaOneTimeGame_maulCCAAdversary_eq_one (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} (target : Bool) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ bit, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧
          E.decrypt n k (maul n ct) = some (List.replicate n (cond target bit !bit))) :
    Game.advantage
      (ProbComp.eval (E.ccaOneTimeGame (SymmetricCipher.maulCCAAdversary maul target ctBound)
        false n))
      (ProbComp.eval (E.ccaOneTimeGame (SymmetricCipher.maulCCAAdversary maul target ctBound)
        true n)) = 1 := by
  rw [E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target false ctBound (Or.inr hn) hctBound
      (hmaul false),
    E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target true ctBound (Or.inl rfl) hctBound
      (hmaul true)]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Concrete `AEWithinQueries` `1CCA` refutation from a `1`-query ciphertext maul. -/
theorem not_ccaOneTime_indistinguishableWithin_of_maul (E : SymmetricCipher)
    {maul : List Bool → List Bool} (target : Bool) {n : ℕ} (hn : 1 ≤ n)
    (hmaul : ∀ bit, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul ct ≠ ct ∧
          E.decrypt n k (maul ct) = some (List.replicate n (cond target bit !bit)))
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hlt : ε n (1, 1) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (E.ccaOneTimeGame adv false m))
      (fun adv m => ProbComp.eval (E.ccaOneTimeGame adv true m))
      AEWithinQueries ε := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact Game.IndistinguishableWithin.not_of_lt n (1, 1)
    (SymmetricCipher.maulCCAAdversary (fun _ => maul) target ctBound)
    (aeWithinQueries_maulCCAAdversary (fun _ => maul) target ctBound n)
    (by
      rw [advantage_ccaOneTimeGame_maulCCAAdversary_eq_one E target ctBound hn (hctBound n) hmaul]
      exact hlt)

/-- Bitwise negation mauls every ciphertext of `otpLinearHashCipher (fun _ => 0) _` at `n ≥ 1`. -/
theorem otpLinearHashCipher_zero_bitFlip_maul {n : ℕ} (hn : 1 ≤ n) (bit : Bool) (k : List Bool)
    (hk : k ∈ (ProbComp.eval
      ((otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).keyGen n)).support)
    (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval
      ((otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).encrypt n k
        (List.replicate n bit))).support) :
    ct.map Bool.not ≠ ct ∧
      (otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).decrypt n k
        (ct.map Bool.not) = some (List.replicate n (!bit)) := by
  supp_cases hk [otpLinearHashCipher, BitString.eval_sampleList, zero_mul] with
    ⟨kEnc, hkEnc, kA, hkA, kB, hkB, rfl⟩
  supp_cases hct [otpLinearHashCipher, BitString.eval_sampleList, zero_mul]
  have hkEncL := BitString.length_of_mem_support_uniformList hkEnc
  have hkAL : kA = [] :=
    List.eq_nil_of_length_eq_zero (BitString.length_of_mem_support_uniformList hkA)
  have hkBL : kB = [] :=
    List.eq_nil_of_length_eq_zero (BitString.length_of_mem_support_uniformList hkB)
  subst hkAL
  subst hkBL
  simp only [List.append_nil, List.take_of_length_le hkEncL.le, List.drop_of_length_le hkEncL.le,
    BitString.LinearHash.wordHash, BitString.listRows, List.range_zero, List.map_nil,
    List.zipWith_nil_left, List.take_nil]
  have hcL : (List.zipWith xor kEnc (List.replicate n bit)).length = n := by simp [hkEncL]
  have hctL : ((List.zipWith xor kEnc (List.replicate n bit)).map Bool.not).length = n := by
    rw [List.length_map, hcL]
  refine ⟨fun hEq => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases kEnc with _ | ⟨b0, _⟩
    · simp at hkEncL
    · cases b0 <;> cases bit <;> simp [List.replicate_succ] at hEq
  · have hdec := otpLinearHashCipher_decrypt (fun _ => 0) (ComputableInPolyTime.const 0)
      (ct := (List.zipWith xor kEnc (List.replicate n bit)).map Bool.not) (kA := []) (kB := [])
      hkEncL (by simp)
    simp only [List.append_nil, add_zero, hctL, beq_self_eq_true, List.drop_of_length_le hctL.le,
      List.take_of_length_le hctL.le, List.zipWith_nil_right, Bool.and_self, ↓reduceIte] at hdec
    rw [hdec]
    refine congrArg some (List.ext_getElem (by simp [hkEncL]) fun i _ _ => ?_)
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_replicate]
    grind

/-- `otpLinearHashCipher (fun _ => 0) _` fails `OneTimeINDCCA` (witnessing `1CPA ∧ ¬ 1CCA`). -/
theorem not_oneTimeINDCCA_otpLinearHashCipher_zero :
    ¬ (otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).OneTimeINDCCA :=
  SymmetricCipher.not_oneTimeINDCCA_of_maul
    (otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0))
    (maul := fun _ ct => ct.map Bool.not) (by fun_prop) false 1
    fun _ hn bit k hk ct hct => by
      simpa [Bool.cond_false] using otpLinearHashCipher_zero_bitFlip_maul hn bit k hk ct hct

/-- `SymmetricCipher.simConstForgeCCA` preserves `AEWithinQueries`. -/
theorem aeWithinQueries_simConstForgeCCA (oneTime : Bool) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {n : ℕ} {r : ℕ × ℕ} {adversary : CCAAdversary}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r
      (SymmetricCipher.simConstForgeCCA oneTime ctBound decBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_simConstForgeCCA h.1,
   SymmetricCipher.isDecryptionQueryBounded_simConstForgeCCA h.2⟩

private theorem constForgeExtension_ccaOn_indistinguishableWithin (E : SymmetricCipher)
    (oneTime : Bool) {cca : SymmetricCipher → CCAAdversary → Bool → ℕ → ProbComp Bool}
    (heval : ∀ ctBound decBound adv bit n,
      E.CiphertextLengthLE n (ctBound n) →
      (∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ ct,
        (encOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) →
      ProbComp.eval (cca (SymmetricCipher.constForgeExtension E) adv bit n) =
        ProbComp.eval (cca E (SymmetricCipher.simConstForgeCCA oneTime ctBound decBound adv) bit n))
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca E adv false n))
      (fun adv n => ProbComp.eval (cca E adv true n)) AEWithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca (SymmetricCipher.constForgeExtension E) adv false n))
      (fun adv n => ProbComp.eval (cca (SymmetricCipher.constForgeExtension E) adv true n))
      AEWithinQueries ε := by
  obtain ⟨ctBound, _, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdec⟩ := E.exists_decryption_length_bound
  intro n r adv hadv
  dsimp only
  rw [heval ctBound decBound adv false n (hct n) (hdec n),
    heval ctBound decBound adv true n (hct n) (hdec n)]
  exact h n r _ (aeWithinQueries_simConstForgeCCA oneTime ctBound decBound hadv)

/-- Conditional `AEWithinQueries` multi-query CCA preservation for
`SymmetricCipher.constForgeExtension` (non-trivial only below the key-length barrier on `r.1`). -/
theorem constForgeExtension_cca_indistinguishableWithin_queries (E : SymmetricCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n)) AEWithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv true n))
      AEWithinQueries ε :=
  constForgeExtension_ccaOn_indistinguishableWithin E false
    (SymmetricCipher.eval_ccaGame_constForgeExtension E) h

/-- Conditional `AEWithinQueries` one-time CCA preservation for `constForgeExtension`. -/
theorem constForgeExtension_ccaOneTime_indistinguishableWithin_queries (E : SymmetricCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv true n)) AEWithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adv n =>
        ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaOneTimeGame adv false n))
      (fun adv n =>
        ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaOneTimeGame adv true n))
      AEWithinQueries ε :=
  constForgeExtension_ccaOn_indistinguishableWithin E true
    (SymmetricCipher.eval_ccaOneTimeGame_constForgeExtension E) h

/-- Any concrete `Game.WithinQueries` one-time CI bound `< 1` at `0` queries fails for
`constForgeExtension E`. -/
theorem not_ciOneTime_succWithin_constForgeExtension (E : SymmetricCipher)
    {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hlt : ε n 0 < 1) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ciOneTimeGame adv m))
      Game.WithinQueries ε := by
  refine Game.SuccWithin.not_of_lt n 0 (fun _ _ => pure [true])
    (OracleComp.IsCostBounded.pure _ 0) ?_
  rw [Game.succProbability_eq_one_iff.mpr
    (SymmetricCipher.eval_ciOneTimeGame_constForgeExtension_eq_pure_true E n)]
  exact hlt

end ConcreteSeparations

end Cslib.Crypto
