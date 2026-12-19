/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.MAC
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized MACs from nonce-based MACs

Library infrastructure (general `NonceMACScheme → MACScheme` transform; not a cited theorem): turns
any `NonceMACScheme` into a stateless randomized `MACScheme` (`randomMAC`) by sampling a fresh
uniform `M.nonceLen n`-bit nonce on each signing call and outputting
`encProd encBits encBits (nonce, tag)`. A polynomial-time `nonceLenOfKey : List Bool → ℕ` recovers
`M.nonceLen n` from supported keys so `M.keyGen` stays unchanged. Verification checks the nonce
length, canonical framing `encProd encBits encBits (nonce, tag) == fullTag`, and `M.verify`, so
non-canonical encodings cannot break SUF-CMA freshness.

The stateless reduction `randomNonceForger` depends only on `msgLen`, `nonceLen`, and a reply
truncation bound `bound` (not on `M`), so callers can compose it without referencing the scheme.
Coupling both games on a shared triple-logging run gives the tight birthday bound
`Q.choose 2 / 2 ^ M.nonceLen n` plus the nonce-based SUF-CMA success probability.

## Main definitions

* `Cslib.Crypto.NonceMACScheme.randomMAC`: stateless randomized `MACScheme` from a `NonceMACScheme`,
  preserving `M.keyGen`.
* `Cslib.Crypto.NonceMACScheme.randomNonceForger`: stateless reduction from `Forger` to
  `NonceMACForger`, parameterized by `msgLen`, `nonceLen`, and `bound`.

## Main results

* `Cslib.Crypto.NonceMACScheme.isQueryBounded_randomNonceForger`: preserves query budgets `Q`.
* `Cslib.Crypto.NonceMACScheme.isOraclePPT_randomNonceForger`: strict oracle-PPT certificate.
* `Cslib.Crypto.NonceMACScheme.succProbability_sufCmaGame_randomMAC_le`: concrete SUF-CMA bound
  with birthday loss `Q.choose 2 / 2 ^ M.nonceLen n`.
* `Cslib.Crypto.NonceMACScheme.SUFCMA.randomMAC`: nonce-based `SUFCMA` and negligible
  `n ↦ (2 ^ M.nonceLen n)⁻¹` imply `MACScheme.SUFCMA` for `randomMAC`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 7.5 (Attack Game 7.4, nonce-based MAC model).
-/

public section

namespace Cslib.Crypto.NonceMACScheme

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Turn a `NonceMACScheme` into a stateless randomized `MACScheme` preserving `M.keyGen`.
`sign` samples a uniform `nonceLenOfKey sk`-bit nonce and returns
`encProd encBits encBits (nonce, tag)`; `verify` decodes `nonce := undelimit fullTag` and
`tag := dropDelimited fullTag` and checks `nonce.length == nonceLenOfKey sk`, canonical framing
`encProd encBits encBits (nonce, tag) == fullTag`, and `M.verify sk msg nonce tag`. -/
@[expose] noncomputable def randomMAC (M : NonceMACScheme) (nonceLenOfKey : List Bool → ℕ)
    (hnonceLenPoly : ComputableInPolyTime nonceLenOfKey encBits encUnary)
    (hnonceLen : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      nonceLenOfKey sk = M.nonceLen n) : MACScheme where
  msgLen := M.msgLen
  msgLen_polyTime := M.msgLen_polyTime
  keyGen := M.keyGen
  sign sk msg := do
    let nonce ← BitString.sampleList (nonceLenOfKey sk)
    let tag ← M.sign sk msg nonce
    return encProd encBits encBits (nonce, tag)
  verify sk msg fullTag :=
    let nonce := undelimit fullTag
    let tag := dropDelimited fullTag
    (nonce.length == nonceLenOfKey sk) &&
      (encProd encBits encBits (nonce, tag) == fullTag) &&
      M.verify sk msg nonce tag
  keyGen_ppt := M.keyGen_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by
    have hframe : ComputableInPolyTime
        (fun w : List Bool => (encProd encBits encBits) (undelimit w, dropDelimited w))
        encBits encBits := ComputableInPolyTime.encoding_comp (by fun_prop)
    realize_ppt
  verify_sign n sk hsk msg hmsg fullTag hfullTag := by
    supp_cases hfullTag [BitString.eval_sampleList] with ⟨nonce, hnonce, tag, htag, rfl⟩
    have hnl := BitString.length_of_mem_support_uniformList hnonce
    have hv := M.verify_sign n sk hsk msg hmsg nonce (hnl.trans (hnonceLen n sk hsk)) tag htag
    simp [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      hnl, hv]

private noncomputable def randomNonceHandler (msgLen nonceLen : ℕ → ℕ) (bound : ℕ → ℕ → ℕ)
    (n : ℕ) (request : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  if request.2.length == msgLen n then do
    let nonce ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let tag ← List.take (bound n request.2.length) <$>
      ProbOracleComp.query ((), encProd encBits encBits (request.2, nonce))
    return encProd encBits encBits (nonce, tag)
  else
    pure []

/-- Stateless reduction turning a `MACScheme` `Forger` into a `NonceMACForger`, parameterized only
by `msgLen`, `nonceLen`, and a reply-truncation bound `bound`. Each in-domain query samples a
uniform `nonceLen n`-bit nonce, queries the nonce-based signing oracle, and truncates the reply to
`bound n msg.length` bits; the output `(msg, fullTag)` is unpacked to the `NonceTaggedMessage`
`⟨⟨msg, undelimit fullTag⟩, dropDelimited fullTag⟩`. -/
noncomputable def randomNonceForger (msgLen nonceLen : ℕ → ℕ) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : NonceMACForger := fun n aux =>
  (fun (msg, fullTag) => ⟨⟨msg, undelimit fullTag⟩, dropDelimited fullTag⟩) <$>
    ProbOracleComp.simulate (randomNonceHandler msgLen nonceLen bound n) (adversary n aux)

/-- `randomNonceForger` preserves every external query budget `Q`: each signing request samples
private coins at cost `0` and issues at most one external query. -/
theorem isQueryBounded_randomNonceForger (msgLen nonceLen : ℕ → ℕ) (bound : ℕ → ℕ → ℕ)
    {adversary : Forger} {n Q : ℕ} {aux : List Bool}
    (hq : (adversary n aux).IsQueryBounded Q) :
    (randomNonceForger msgLen nonceLen bound adversary n aux).IsQueryBounded Q := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (hq.simulate fun request => ?_)
  dsimp only [randomNonceHandler]
  split_ifs
  · simpa only [zero_add, add_zero] using
      (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0
  · exact .pure _ 1

/-- `randomNonceForger` is uniformly strict oracle PPT whenever `msgLen`, `nonceLen`, and `bound`
are plain polynomial-time in unary and `adversary` is uniformly strict oracle PPT. -/
theorem isOraclePPT_randomNonceForger {msgLen nonceLen : ℕ → ℕ} {bound : ℕ → ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encNonceTaggedMessage (randomNonceForger msgLen nonceLen bound adversary) := by
  realize_oracle_ppt [randomNonceForger, randomNonceHandler]

private def packTriple (e : NonceTaggedMessage) : List Bool × List Bool :=
  (e.msg, encProd encBits encBits (e.nonce, e.tag))

private def issuedNonces (issued : List NonceTaggedMessage) : List (List Bool) :=
  issued.map (·.nonce)

private noncomputable def randomTripleOracle (M : NonceMACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List NonceTaggedMessage) PMF (List Bool) := fun issued =>
  if request.2.length == M.msgLen n then
    (BitString.uniformList (M.nonceLen n)).bind fun nonce =>
      (ProbComp.eval (M.sign sk request.2 nonce)).bind fun tag =>
        PMF.pure (encProd encBits encBits (nonce, tag), ⟨⟨request.2, nonce⟩, tag⟩ :: issued)
  else
    PMF.pure ([], issued)

private def randomWin (M : NonceMACScheme) (n : ℕ) (sk : List Bool) :
    (List Bool × List Bool) × List NonceTaggedMessage → Bool
  | ((msg, fullTag), issued) =>
    (msg.length == M.msgLen n) && !(issued.map packTriple).contains (msg, fullTag) &&
      (((undelimit fullTag).length == M.nonceLen n) &&
        (encProd encBits encBits (undelimit fullTag, dropDelimited fullTag) == fullTag) &&
        M.verify sk msg (undelimit fullTag) (dropDelimited fullTag))

private def nonceWin (M : NonceMACScheme) (n : ℕ) (sk : List Bool) :
    (List Bool × List Bool) × List NonceTaggedMessage → Bool
  | ((msg, fullTag), issued) =>
    (msg.length == M.msgLen n) && ((undelimit fullTag).length == M.nonceLen n) &&
      decide (issuedNonces issued).Nodup &&
      !issued.contains ⟨⟨msg, undelimit fullTag⟩, dropDelimited fullTag⟩ &&
      M.verify sk msg (undelimit fullTag) (dropDelimited fullTag)

private theorem eval_sufCmaGame_randomMAC {M : NonceMACScheme} {nonceLenOfKey : List Bool → ℕ}
    (hnonceLenPoly : ComputableInPolyTime nonceLenOfKey encBits encUnary)
    (hnonceLen : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      nonceLenOfKey sk = M.nonceLen n)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((M.randomMAC nonceLenOfKey hnonceLenPoly hnonceLen).sufCmaGame adversary n) =
      (ProbComp.eval (M.keyGen n)).bind fun sk =>
        (ProbOracleComp.runWith (randomTripleOracle M n sk) (adversary n []) []).map
          (randomWin M n sk) := by
  simp only [MACScheme.sufCmaGame, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hlen := hnonceLen n sk hsk
  have hsim := ProbOracleComp.runWith_map_state (randomTripleOracle M n sk)
    (fun q s => ProbComp.eval
      ((M.randomMAC nonceLenOfKey hnonceLenPoly hnonceLen).signingPairOracle n sk q s))
    (List.map packTriple) (fun ⟨(), msg⟩ issued => by
      dsimp only [randomTripleOracle, MACScheme.signingPairOracle, MACScheme.signingPairOracleOn,
        randomMAC]
      by_cases hm : (msg.length == M.msgLen n) = true
      · simp [hm, hlen, BitString.eval_sampleList, packTriple, PMF.map, pmf_norm]
      · simp [hm, pmf_norm]) (adversary n []) []
  rw [List.map_nil] at hsim
  rw [← hsim, PMF.bind_map, PMF.map]
  congr 1 with ⟨⟨msg, fullTag⟩, issued⟩
  simp [randomMAC, randomWin, hlen]

private theorem eval_sufCmaGame_randomNonceForger {M : NonceMACScheme} {bound : ℕ → ℕ → ℕ} {n : ℕ}
    (hbound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg nonce,
      msg.length = M.msgLen n → nonce.length = M.nonceLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg nonce)).support, tag.length ≤ bound n msg.length)
    (adversary : Forger) :
    ProbComp.eval (M.sufCmaGame (randomNonceForger M.msgLen M.nonceLen bound adversary) n) =
      (ProbComp.eval (M.keyGen n)).bind fun sk =>
        (ProbOracleComp.runWith (randomTripleOracle M n sk) (adversary n []) []).map
          (nonceWin M n sk) := by
  simp only [sufCmaGame, randomNonceForger, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hstep : (fun q s => ProbOracleComp.runWith
      (fun q' s' => ProbComp.eval (M.signingPairOracle n sk q' s'))
      (randomNonceHandler M.msgLen M.nonceLen bound n q) s) = randomTripleOracle M n sk := by
    funext ⟨(), msg⟩ issued
    dsimp only [randomNonceHandler, randomTripleOracle]
    by_cases hm : (msg.length == M.msgLen n) = true
    · simp only [hm, ↓reduceIte, runWith_norm, pmf_norm, BitString.eval_sampleList]
      refine PMF.bind_congr_on_support _ _ _ fun nonce hnonce => ?_
      have hnl := BitString.length_of_mem_support_uniformList hnonce
      simp only [signingPairOracle, encProd_apply, encBits_apply, undelimit_delimit_append,
        dropDelimited_delimit_append, hm, hnl, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun tag htag => by
        rw [List.take_of_length_le (hbound sk hsk msg nonce (beq_iff_eq.mp hm) hnl tag htag)]
    · simp [hm, runWith_norm, pmf_norm]
  rw [hstep, PMF.map]
  rfl

private theorem randomTripleOracle_not_nodup_le (M : NonceMACScheme) (n : ℕ) (sk : List Bool)
    {α : Type} {prog : FunctionOracleComp Unit α} {Q : ℕ} (hq : prog.IsQueryBounded Q) :
    ((ProbOracleComp.runWith (randomTripleOracle M n sk) prog []).map
        (fun r => decide (¬ (issuedNonces r.2).Nodup))) true ≤
      (Q.choose 2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ M.nonceLen n := by
  rw [PMF.map, Function.comp_def, PMF.bind_pure_decide_apply_true,
    ProbOracleComp.runWith_eq_run_interpret]
  refine (OracleComp.toOuterMeasure_bad_choose_two_of_isCostBounded
    (bad := fun s => ¬ (issuedNonces s).Nodup)
    (Sum.elim (fun _ => 0) (fun _ => 1)) List.length ((1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ M.nonceLen n)
    ?_ ?_ hq (by simp [issuedNonces])).trans_eq (by simp [div_eq_mul_inv])
  · rintro (k | ⟨⟨⟩, msg⟩) s hs
    · rw [← PMF.bind_pure_decide_apply_true]
      simp [OracleComp.sumHandler, StateT.lift, not_not.mp hs]
    · have hs' : (issuedNonces s).Nodup := not_not.mp hs
      dsimp only [OracleComp.sumHandler, Sum.elim_inr, randomTripleOracle]
      rw [← PMF.bind_pure_decide_apply_true]
      by_cases hm : (msg.length == M.msgLen n) = true
      · have hbad (nonce tag : List Bool) :
            ¬ (issuedNonces (⟨⟨msg, nonce⟩, tag⟩ :: s)).Nodup ↔ nonce ∈ issuedNonces s := by
          change ¬ (nonce :: issuedNonces s).Nodup ↔ nonce ∈ issuedNonces s
          simp [hs']
        simp only [hm, ↓reduceIte, PMF.bind_bind, PMF.pure_bind, hbad, PMF.bind_const, one_mul,
          Nat.choose_eq_zero_of_lt Nat.one_lt_two, add_zero, PMF.bind_pure_decide_apply_true]
        rw [show {x | x ∈ issuedNonces s} = ((issuedNonces s).toFinset : Set (List Bool)) from
          Set.ext fun _ => List.mem_toFinset.symm]
        refine (BitString.toOuterMeasure_uniformList_finset_le _ _).trans ?_
        gcongr
        exact_mod_cast (List.toFinset_card_le (issuedNonces s)).trans_eq (List.length_map _)
      · simp [hm, hs']
  · rintro (k | ⟨⟨⟩, msg⟩) s _ x hmem _
    · supp_cases hmem [OracleComp.sumHandler, StateT.lift] with ⟨_, -, rfl⟩
      simp
    · dsimp only [OracleComp.sumHandler, Sum.elim_inr, randomTripleOracle] at hmem ⊢
      split_ifs at hmem <;> supp_cases hmem <;> simp

/-- **Concrete random-nonce SUF-CMA bound** (library reduction, not a cited theorem): for every
`Q`-query `Forger` and truncation bound covering honest tags on in-domain messages and nonces, the
SUF-CMA success probability against `M.randomMAC` is at most `Q.choose 2 / 2 ^ M.nonceLen n` plus
the nonce-based SUF-CMA success probability of `randomNonceForger`. -/
theorem succProbability_sufCmaGame_randomMAC_le {M : NonceMACScheme}
    {nonceLenOfKey : List Bool → ℕ}
    (hnonceLenPoly : ComputableInPolyTime nonceLenOfKey encBits encUnary)
    (hnonceLen : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      nonceLenOfKey sk = M.nonceLen n)
    {bound : ℕ → ℕ → ℕ} {n Q : ℕ}
    (hbound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg nonce,
      msg.length = M.msgLen n → nonce.length = M.nonceLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg nonce)).support, tag.length ≤ bound n msg.length)
    {adversary : Forger} (hq : (adversary n []).IsQueryBounded Q) :
    Game.succProbability (ProbComp.eval
        ((M.randomMAC nonceLenOfKey hnonceLenPoly hnonceLen).sufCmaGame adversary n)) ≤
      (Q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ M.nonceLen n +
        Game.succProbability (ProbComp.eval
          (M.sufCmaGame (randomNonceForger M.msgLen M.nonceLen bound adversary) n)) := by
  rw [add_comm]
  have henn :
      ProbComp.eval ((M.randomMAC nonceLenOfKey hnonceLenPoly hnonceLen).sufCmaGame adversary n)
        true ≤
      ProbComp.eval (M.sufCmaGame (randomNonceForger M.msgLen M.nonceLen bound adversary) n) true +
        (Q.choose 2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ M.nonceLen n := by
    rw [eval_sufCmaGame_randomMAC hnonceLenPoly hnonceLen adversary n,
      eval_sufCmaGame_randomNonceForger hbound adversary]
    refine PMF.bind_apply_le_add_const_on_support _ true fun sk _ =>
      (PMF.map_true_le_add _ (A := nonceWin M n sk)
        (B := fun r => decide (¬ (issuedNonces r.2).Nodup))
        fun ⟨⟨msg, fullTag⟩, issued⟩ _ hwin => ?_).trans
        (add_le_add le_rfl (randomTripleOracle_not_nodup_le M n sk hq))
    by_cases hnodup : (issuedNonces issued).Nodup
    · left
      simp only [randomWin, nonceWin, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq] at hwin ⊢
      rcases hwin with ⟨⟨hmsg, hfresh⟩, ⟨hnl, hcanon⟩, hver⟩
      exact ⟨⟨⟨⟨hmsg, hnl⟩, hnodup⟩, fun hmem => hfresh (by
        simpa only [packTriple, hcanon] using List.mem_map_of_mem (f := packTriple) hmem)⟩, hver⟩
    · exact Or.inr (decide_eq_true hnodup)
  ennreal_to_nnreal [Game.succProbability] using henn

/-- **Asymptotic random-nonce SUF-CMA transfer** (library infrastructure, not a cited theorem): if
`M` is a `SUFCMA`-secure `NonceMACScheme` and `n ↦ (2 ^ M.nonceLen n)⁻¹` is negligible, then
`M.randomMAC` is a `SUFCMA`-secure `MACScheme` against uniform strict oracle-PPT forgers. -/
theorem SUFCMA.randomMAC {M : NonceMACScheme} (h : M.SUFCMA)
    {nonceLenOfKey : List Bool → ℕ}
    (hnonceLenPoly : ComputableInPolyTime nonceLenOfKey encBits encUnary)
    (hnonceLen : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      nonceLenOfKey sk = M.nonceLen n)
    (hnonceNeg : Negligible (fun n => ((2 : ℝ≥0) ^ M.nonceLen n)⁻¹)) :
    (M.randomMAC nonceLenOfKey hnonceLenPoly hnonceLen).SUFCMA := by
  obtain ⟨bound, hboundPoly, hbound⟩ := M.exists_sign_length_bound
  refine MACScheme.SUFCMA.of_negligible fun adversary hadversary => ?_
  obtain ⟨c, d, hqbound⟩ := hadversary.query_bounds
  have hred := h.negligible _
    (isOraclePPT_randomNonceForger M.msgLen_polyTime M.nonceLen_polyTime hboundPoly hadversary)
  negligible using fun n =>
    succProbability_sufCmaGame_randomMAC_le hnonceLenPoly hnonceLen
      (fun sk hsk msg nonce _ hnl => hbound n sk hsk msg nonce hnl)
      (Q := c * (n + 2) ^ d) (by simpa using (hqbound n []).1)

end Cslib.Crypto.NonceMACScheme
