/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Forgery.VerificationQueries
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level signature security with verification queries (`SUFCMA`, `SUFCMAVq`)

This module formalizes strong unforgeability without verification queries
(`WordSignatureScheme.SUFCMA`, [BonehShoup2023], Attack Game 13.2 and Definition 13.3, p. 530) and
an unrestricted-message signature analogue with verification queries
(`WordSignatureScheme.SUFCMAVq`) against uniform strict `IsOraclePPT` adversaries.

In [BonehShoup2023] Version 0.6, Section 6.2 (pp. 220-223; Attack Game 6.2 and Theorem 6.1 on
pp. 221-223) is stated for secret-key MACs (registered for `MACScheme` in
`MAC.VerificationQueries`). For
public-key signatures, verification `S.verify pk` is already public and polynomial-time, so a
local-verification reduction is tight (`1×` loss, no `Q_v` factor or dyadic bias). Here
`WordSignatureScheme.SUFCMAVq` instead exercises the shared secret-key planted-query reduction
`wordVqToForger` (bridged to `Cslib.Crypto.vqToForger`) to obtain a `Q_v`-factor bound and
asymptotic equivalence `S.SUFCMAVq ↔ S.SUFCMA`:
* `SUFCMAVq.sufCma` embeds a `Forger` into `VqForger` via `sufToVqForgerOn sigBound`, where
  `sigBound n L` is a polynomial-time signature-length bound from
  `SignatureScheme.exists_sign_length_bound`;
* `SUFCMA.sufCmaVq` instantiates `wordVqToForger (fun _ _ => true) sigBound width Qv true adversary`
  (passing `pk` as auxiliary input), bridged to `Cslib.Crypto.vqToForger`.

## Main definitions

* `Cslib.Crypto.WordSignatureScheme.signingPairOracle`,
  `Cslib.Crypto.WordSignatureScheme.sufCmaGame`,
  `Cslib.Crypto.WordSignatureScheme.SUFCMA`: `(msg, sig)` pair-logging strong unforgeability
  without verification queries.
* `Cslib.Crypto.WordSignatureScheme.sufCmaVqOracle`,
  `Cslib.Crypto.WordSignatureScheme.sufCmaVqGame`,
  `Cslib.Crypto.WordSignatureScheme.SUFCMAVq`: Attack Game 6.2 with verification queries.

## Main results

* `Cslib.Crypto.WordSignatureScheme.SUFCMA.eufCma`: strong unforgeability implies `EUFCMA`.
* `Cslib.Crypto.WordSignatureScheme.sufCmaGame_eq_forgeExperiment`,
  `Cslib.Crypto.WordSignatureScheme.sufCmaVqGame_eq_vqForgeExperiment`: `sufCmaGame` and
  `sufCmaVqGame` have the exact Boolean laws of `forgeExperiment` and `vqForgeExperiment` under
  `Signer.ofSign S.sign`.
* `Cslib.Crypto.WordSignatureScheme.SUFCMAVq.sufCma`: Attack Game 6.2 security implies `SUFCMA`.
* `Cslib.Crypto.WordSignatureScheme.eval_sufCmaGame_wordVqToForger_eq_forgeExperiment`,
  `Cslib.Crypto.WordSignatureScheme.succProbability_sufCmaVqGame_le_mul_add`,
  `Cslib.Crypto.WordSignatureScheme.succProbability_sufCmaVqGame_le_mul`,
  `Cslib.Crypto.WordSignatureScheme.SUFCMA.sufCmaVq`,
  `Cslib.Crypto.WordSignatureScheme.sufCmaVq_iff_sufCma`: signature analogue of [BonehShoup2023]
  Theorem 6.1 bridging `wordVqToForger` to `vqToForger` and establishing `S.SUFCMAVq ↔ S.SUFCMA`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.2 (pp. 220-223; Attack Game 6.2 and Theorem 6.1 on pp. 221-223) and Section 13.1
  (pp. 528-532; Section 13.1.1 Attack Games 13.1-13.2, Definitions 13.2-13.3, and
  verification-queries discussion on pp. 529-530).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace WordSignatureScheme

/-! ### Pair-logging `SUFCMA` on `WordSignatureScheme` (`sufCmaGame`, `SUFCMA`) -/

/-- Pair-logging signing oracle for `WordSignatureScheme`: signs every word `request.2` under
`sk` and prepends `(request.2, sig)` to its transcript `pairs`. -/
@[expose] def signingPairOracle (S : WordSignatureScheme) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun pairs => do
    let sig ← S.sign sk request.2
    return (sig, (request.2, sig) :: pairs)

/-- Strong unforgeability experiment (`SUFCMA`, Attack Game 13.2) on `WordSignatureScheme`: sample
`(pk, sk) ← S.keyGen n`, run `adversary n pk` with oracle access to `S.signingPairOracle sk`, and
accept iff the output `(msg, sig)` verifies under `pk` and `(msg, sig)` was never returned by the
signing oracle. -/
@[expose] def sufCmaGame (S : WordSignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let (pk, sk) ← S.keyGen n
  let ((msg, sig), pairs) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (S.signingPairOracle sk))
    (adversary n pk)).run []
  return S.verify pk msg sig && !pairs.contains (msg, sig)

/-- Running an oracle-PPT `Forger` against `signingPairOracle` is uniformly strict PPT in
`(n, (pk, sk))`. -/
@[program_certificate]
theorem isPPTOn_run_signingPairOracle (S : WordSignatureScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary (encProd encBits encBits))
      (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
      (fun caller : ℕ × (List Bool × List Bool) =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (S.signingPairOracle caller.2.2))
          (adversary caller.1 caller.2.1)).run []) := by
  obtain ⟨c, d, hlen⟩ := S.sign_ppt.length_le
  have _ := S.sign_ppt
  apply hadversary.run_interpret_preprocess
    (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × (List Bool × List Bool) => (caller.1, caller.2.1))
    (initial := fun _ => ([] : List (List Bool × List Bool)))
    (resources := fun caller query =>
      4 * (c * (2 * caller.2.2.length + query.length + 2) ^ d) + 8 * query.length + 12)
    (by fun_prop)
    (by
      simp only [signingPairOracle]
      realize_ppt)
    (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by fun_prop)
  intro caller request pairs _ result hresult
  dsimp only [signingPairOracle] at hresult
  supp_cases hresult with ⟨sig, hsig, rfl⟩
  have hsigLen := hlen (caller.2.2, request.2) sig hsig
  simp only [encBits_apply, length_encProd] at hsigLen
  have hsig_le : sig.length ≤ c * (2 * caller.2.2.length + request.2.length + 2) ^ d :=
    hsigLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  refine ⟨trivial, by dsimp only; omega, ?_⟩
  enc_len

/-- Run the complete `WordSignatureScheme` `sufCmaGame` experiment on its unary security parameter
for any oracle-PPT `Forger`. -/
@[program_certificate]
theorem isPPTOn_sufCmaGame (S : WordSignatureScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (S.sufCmaGame adversary) := by
  have _ := S.verify_polyTime
  have _ := S.keyGen_ppt
  have _ := S.isPPTOn_run_signingPairOracle hadversary
  unfold sufCmaGame
  simp only [List.contains_eq_mem]
  realize_ppt

/-- The `WordSignatureScheme` `sufCmaGame` experiment is uniformly strict PPT, independently of
unused auxiliary input. -/
@[program_certificate]
theorem isPPT_sufCmaGame (S : WordSignatureScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => S.sufCmaGame adversary n) :=
  ((S.isPPTOn_sufCmaGame hadversary).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- Strong unforgeability under adaptive chosen-message attack (`SUFCMA`, [BonehShoup2023],
Attack Game 13.2 and Definition 13.3, p. 530) for a `WordSignatureScheme` against uniform strict
oracle-PPT adversaries. -/
def SUFCMA (S : WordSignatureScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (S.sufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- `SUFCMA` security gives negligible `sufCmaGame` winning probability for every oracle-PPT
`Forger`. -/
theorem SUFCMA.negligible {S : WordSignatureScheme} (h : S.SUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (S.sufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish `SUFCMA` security by bounding every oracle-PPT `Forger`'s winning probability. -/
theorem SUFCMA.of_negligible {S : WordSignatureScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (S.sufCmaGame adversary n)))) :
    S.SUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- Any `eufCmaGame` forgery also wins `sufCmaGame`, because an unqueried message cannot appear as
the first coordinate of a logged `(msg, sig)` pair. -/
theorem eval_eufCmaGame_true_le_sufCmaGame (S : WordSignatureScheme)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame adversary n) true ≤
      ProbComp.eval (S.sufCmaGame adversary n) true := by
  simp only [eufCmaGame, sufCmaGame, ProbComp.eval_bind]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨pk, sk⟩ => ?_
  gcongr
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q pairs => ProbComp.eval (S.signingPairOracle sk q pairs))
    (oracle' := fun q msgs => ProbComp.eval (S.signingOracle sk q msgs))
    (represent := fun pairs : List (List Bool × List Bool) => pairs.map Prod.fst)
    (step := fun ⟨⟨⟩, msg⟩ pairs => by
      simp [signingPairOracle, signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, PMF.map_comp, Function.comp_def])
    (adversary n pk) []
  rw [show ([] : List (List Bool)) = List.map Prod.fst [] from rfl, ← hsim, PMF.bind_map,
    PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨msg, sig⟩, pairs⟩ => ?_
  gcongr
  simp only [ProbComp.eval_pure, PMF.pure_apply, List.contains_eq_mem]
  by_cases hmsg : msg ∈ pairs.map Prod.fst
  · simp [hmsg]
  · have hnot : (msg, sig) ∉ pairs := fun hmem => hmsg (List.mem_map.mpr ⟨(msg, sig), hmem, rfl⟩)
    cases hver : S.verify pk msg sig <;> simp [hmsg, hnot, hver]

/-- Strong unforgeability (`SUFCMA`) implies existential unforgeability (`EUFCMA`). -/
theorem SUFCMA.eufCma {S : WordSignatureScheme} (h : S.SUFCMA) : S.EUFCMA := by
  refine EUFCMA.of_negligible fun adversary hadversary => ?_
  have hforger := h.negligible adversary hadversary
  have hbound (n : ℕ) :
      Game.succProbability (ProbComp.eval (S.eufCmaGame adversary n)) ≤
        Game.succProbability (ProbComp.eval (S.sufCmaGame adversary n)) :=
    ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) (S.eval_eufCmaGame_true_le_sufCmaGame adversary n)
  negligible using hbound

/-! ### Attack Game 6.2 on `WordSignatureScheme` (`sufCmaVqGame`, `SUFCMAVq`) -/

/-- Stateful Attack Game 6.2 challenger oracle for `WordSignatureScheme` under `(pk, sk)`
([BonehShoup2023], Section 6.2, p. 221):
* `(false, msg)`: signs `msg` under `sk`, prepends `(msg, sig)` to `st.log`, and returns `sig`.
* `(true, raw)`: decodes `(msg, sig) := (undelimit raw, dropDelimited raw)`, checks
  `ok := S.verify pk msg sig`, latches `st.won` when `ok && !st.log.contains (msg, sig)` holds, and
  replies `[ok]`. -/
@[expose] def sufCmaVqOracle (S : WordSignatureScheme) (pk sk : List Bool)
    (request : Bool × List Bool) :
    StateT (VqOracleState (List Bool) (List Bool)) ProbComp (List Bool) :=
  fun st =>
    if request.1 then
      let msg := undelimit request.2
      let sig := dropDelimited request.2
      let ok := S.verify pk msg sig
      let fresh := !st.log.contains (msg, sig)
      pure ([ok], ⟨st.log, st.won || (ok && fresh)⟩)
    else do
      let sig ← S.sign sk request.2
      return (sig, ⟨(request.2, sig) :: st.log, st.won⟩)

/-- Strong unforgeability with verification queries ([BonehShoup2023], Section 6.2, Attack Game
6.2, p. 221) for `WordSignatureScheme`: draw `(pk, sk) ← S.keyGen n`, run `adversary n pk` against
`S.sufCmaVqOracle pk sk` from `⟨[], false⟩`, and accept iff `won` latched `true` on some fresh
valid verification query. -/
@[expose] def sufCmaVqGame (S : WordSignatureScheme) (adversary : VqForger) (n : ℕ) :
    ProbComp Bool := do
  let (pk, sk) ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (S.sufCmaVqOracle pk sk))
    (adversary n pk)).run ⟨[], false⟩
  return out.2.won

/-- Running an oracle-PPT `VqForger` against `sufCmaVqOracle` is uniformly strict PPT in
`(n, (pk, sk))`. -/
@[program_certificate]
theorem isPPTOn_run_sufCmaVqOracle (S : WordSignatureScheme) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsPPTOn (encProd encUnary (encProd encBits encBits))
      (encProd (encFinEnum Unit) encVqState)
      (fun caller : ℕ × (List Bool × List Bool) =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (S.sufCmaVqOracle caller.2.1 caller.2.2))
          (adversary caller.1 caller.2.1)).run ⟨[], false⟩) := by
  obtain ⟨c, d, hlen⟩ := S.sign_ppt.length_le
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  refine isPPTOn_run_vqOracle
    (prepare := fun caller : ℕ × (List Bool × List Bool) => (caller.1, caller.2.1)) (by fun_prop)
    (keyFn := fun caller : ℕ × (List Bool × List Bool) => caller.2.2) (by fun_prop)
    (by
      simp only [sufCmaVqOracle, List.contains_eq_mem]
      realize_ppt)
    c d ?_ hadversary
  intro caller request st result hresult
  dsimp only [sufCmaVqOracle] at hresult
  split_ifs at hresult
  · obtain rfl : result = _ := by simpa using hresult
    exact ⟨by simp, Or.inl rfl⟩
  · exact vqOracle_sign_step_bound hlen hresult

/-- Run the complete `WordSignatureScheme` Attack Game 6.2 experiment on its unary security
parameter for any oracle-PPT `VqForger`. -/
@[program_certificate]
theorem isPPTOn_sufCmaVqGame (S : WordSignatureScheme) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsPPTOn encUnary encBool (S.sufCmaVqGame adversary) := by
  have _ := S.keyGen_ppt
  have _ := S.isPPTOn_run_sufCmaVqOracle hadversary
  realize_ppt [sufCmaVqGame]

/-- The `WordSignatureScheme` Attack Game 6.2 experiment is uniformly strict PPT, independently of
unused auxiliary input. -/
@[program_certificate]
theorem isPPT_sufCmaVqGame (S : WordSignatureScheme) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsPPT encBool (fun n _ => S.sufCmaVqGame adversary n) :=
  ((S.isPPTOn_sufCmaVqGame hadversary).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- Strong unforgeability under adaptive chosen-message and verification-query attack (`SUFCMAVq`)
against uniform strict oracle-PPT adversaries ([BonehShoup2023], Section 6.2, Attack Game 6.2,
p. 221) on `WordSignatureScheme`. -/
def SUFCMAVq (S : WordSignatureScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (S.sufCmaVqGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encFinEnum Unit))

/-- `SUFCMAVq` security gives negligible `sufCmaVqGame` winning probability for every oracle-PPT
`VqForger`. -/
theorem SUFCMAVq.negligible {S : WordSignatureScheme} (h : S.SUFCMAVq)
    (adversary : VqForger) (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (S.sufCmaVqGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish `SUFCMAVq` security by bounding every oracle-PPT `VqForger`'s winning
probability. -/
theorem SUFCMAVq.of_negligible {S : WordSignatureScheme}
    (h : ∀ adversary, IsOraclePPT (encFinEnum Unit) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (S.sufCmaVqGame adversary n)))) :
    S.SUFCMAVq :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- At each security parameter `n`, `S.sufCmaVqGame adversary n` has the exact Boolean law of
`vqForgeExperiment (S.keyGen n) (Signer.ofSign S.sign) (fun pk _ msg sig => S.verify pk msg sig)
(fun pk => adversary.toTyped n pk)`. -/
theorem sufCmaVqGame_eq_vqForgeExperiment (S : WordSignatureScheme)
    (adversary : VqForger) (n : ℕ) :
    ProbComp.eval (S.sufCmaVqGame adversary n) =
      ProbComp.eval
        (vqForgeExperiment (S.keyGen n) (Signer.ofSign S.sign)
          (fun pk _ msg sig => S.verify pk msg sig)
          (fun pk => adversary.toTyped n pk)) := by
  simp only [sufCmaVqGame, vqForgeExperimentWithFreshness, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_runState]
  dsimp only [VqForger.toTyped]
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  let represent : VqOracleState (List Bool) (List Bool) → VqOracleState (List Bool) (List Bool) :=
    fun st => ⟨st.log.reverse, st.won⟩
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun req state =>
      ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          (vqOracle (Signer.ofSign S.sign) (fun pk _ msg sig => S.verify pk msg sig) pk sk q st))
        (if req.1 then
          (fun ok : Bool => [ok]) <$>
            ProbOracleComp.query (spec := forgeVqSpec (List Bool) (List Bool))
              (Sum.inr (undelimit req.2, dropDelimited req.2))
        else
          ProbOracleComp.query (spec := forgeVqSpec (List Bool) (List Bool)) (Sum.inl req.2))
        state)
    (oracle' := fun q st => ProbComp.eval (S.sufCmaVqOracle pk sk q st))
    (represent := represent)
    (step := fun ⟨b, raw⟩ st => by
      cases b <;>
        simp [represent, vqOracle, vqOracleWithFreshness, Signer.ofSign,
          sufCmaVqOracle, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbComp.eval_pure, ProbComp.eval_map, PMF.map_comp,
          Prod.map, Function.comp_def, freshPair, List.contains_eq_mem, List.mem_reverse,
          decide_not])
    (adversary n pk) ⟨[], false⟩
  rw [show (⟨[], false⟩ : VqOracleState (List Bool) (List Bool)) = represent ⟨[], false⟩ from rfl,
    ← hsim, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟩, st⟩ _ => ?_
  simp [represent]

private noncomputable def restrictVqToKeySupport (S : WordSignatureScheme) (n : ℕ)
    (adversary : VqForger) :
    List Bool → ProbOracleComp (forgeVqSpec (List Bool) (List Bool)) Unit :=
  open Classical in
  fun pk => if ∃ sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support then
    adversary.toTyped n pk else pure ()

private theorem isVerificationQueryBounded_restrictVqToKeySupport (S : WordSignatureScheme)
    (n Q : ℕ) (adversary : VqForger)
    (hQv : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      IsWordVerificationQueryBounded (adversary n pk) Q) :
    ∀ pk, IsVerificationQueryBounded (restrictVqToKeySupport S n adversary pk) Q := by
  classical
  intro pk
  unfold restrictVqToKeySupport
  split_ifs with hpk
  · obtain ⟨sk, hsk⟩ := hpk
    exact adversary.isVerificationQueryBounded_toTyped (hQv pk sk hsk)
  · exact OracleComp.IsCostBounded.pure () Q

private theorem eval_sufCmaVqGame_eq_restrict (S : WordSignatureScheme)
    (n : ℕ) (adversary : VqForger) :
    ProbComp.eval (S.sufCmaVqGame adversary n) =
      ProbComp.eval (vqForgeExperiment (S.keyGen n) (Signer.ofSign S.sign)
        (fun pk _ msg sig => S.verify pk msg sig) (restrictVqToKeySupport S n adversary)) := by
  classical
  rw [S.sufCmaVqGame_eq_vqForgeExperiment]
  simp only [vqForgeExperimentWithFreshness, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  have hpk : ∃ sk', (pk, sk') ∈ (ProbComp.eval (S.keyGen n)).support := ⟨sk, hkeys⟩
  simp only [restrictVqToKeySupport, hpk, ↓reduceIte]

/-- An adversary that issues zero verification queries has Attack Game 6.2 winning probability
`0`. -/
theorem succProbability_sufCmaVqGame_zero (S : WordSignatureScheme)
    {adversary : VqForger} {n : ℕ}
    (hQv : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      IsWordVerificationQueryBounded (adversary n pk) 0) :
    Game.succProbability (ProbComp.eval (S.sufCmaVqGame adversary n)) = 0 := by
  have hzero := succProbability_vqForgeExperiment_zero (S.keyGen n) (Signer.ofSign S.sign)
    (fun pk _ msg sig => S.verify pk msg sig)
    (isVerificationQueryBounded_restrictVqToKeySupport S n 0 adversary hQv)
  simpa [Game.succProbability, eval_sufCmaVqGame_eq_restrict, Experiment.succProbability]
    using hzero

/-! ### Direction 1: `SUFCMAVq` implies `SUFCMA` (`sufToVqForgerOn`) -/

/-- At each security parameter `n`, `S.sufCmaGame adversary n` has the exact Boolean law of
`forgeExperiment (S.keyGen n) (Signer.ofSign S.sign) (fun pk _ msg sig => S.verify pk msg sig)
freshPair (adversary.toTyped n)`. -/
theorem sufCmaGame_eq_forgeExperiment (S : WordSignatureScheme)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.sufCmaGame adversary n) =
      ProbComp.eval
        (forgeExperiment (S.keyGen n) (Signer.ofSign S.sign)
          (fun pk _ msg sig => S.verify pk msg sig) freshPair
          (adversary.toTyped n)) := by
  simp only [sufCmaGame, forgeExperiment, Forger.toTyped, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have hrun := Forger.eval_runLogWith_rename_state (adversary n pk) (fun w => w)
    (Signer.ofSign S.sign sk) (S.signingPairOracle sk) List.reverse fun request log => by
      simp [ProbOracleComp.logOracle, signingPairOracle, Signer.ofSign_apply,
        ProbComp.eval_map, PMF.map_comp, Function.comp_def, List.reverse_append]
  dsimp only [List.reverse_nil] at hrun ⊢
  rw [← hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨msg, sig⟩, log⟩ _ => ?_
  simp [Function.comp_apply, freshPair, List.contains_eq_mem]

/-- When `sigBound n L` bounds honest signature lengths on `L`-bit messages under keys from
`S.keyGen n`, running `sufToVqForgerOn sigBound adversary` in `S.sufCmaVqGame` has the exact
Boolean law of `S.sufCmaGame adversary n`. -/
theorem eval_sufCmaVqGame_sufToVqForgerOn (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ}
    (hsigBound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (adversary : Forger) :
    ProbComp.eval (S.sufCmaVqGame (sufToVqForgerOn sigBound adversary) n) =
      ProbComp.eval (S.sufCmaGame adversary n) := by
  rw [S.sufCmaVqGame_eq_vqForgeExperiment, S.sufCmaGame_eq_forgeExperiment]
  exact eval_vqForgeExperimentWithFreshness_sufToVqForgerOn _ (Signer.ofSign S.sign) _ _ id
    (fun pk sk hkeys _ msg prog hprog sig hsig =>
      hsigBound pk sk hkeys msg sig (Option.some.inj hprog ▸ hsig))
    adversary

/-- Attack Game 6.2 security (`SUFCMAVq`) implies strong unforgeability (`SUFCMA`). -/
theorem SUFCMAVq.sufCma {S : WordSignatureScheme} (h : S.SUFCMAVq) : S.SUFCMA := by
  obtain ⟨sigBound, hsigPoly, hsigValid⟩ := S.toSignatureScheme.exists_sign_length_bound
  refine SUFCMA.of_negligible fun adversary hadversary =>
    (h.negligible (sufToVqForgerOn sigBound adversary)
      (isOraclePPT_sufToVqForgerOn hsigPoly hadversary)).congr fun n =>
        congrArg Game.succProbability
          (S.eval_sufCmaVqGame_sufToVqForgerOn
            (fun pk sk hkeys msg sig hsig => hsigValid n (pk, sk) hkeys msg sig hsig)
            adversary)

/-! ### Direction 2: Signature analogue of Theorem 6.1 (`SUFCMA` implies `SUFCMAVq`) -/

/-- Equality witness linking the uniform strict oracle-PPT reduction
`wordVqToForger (fun _ _ => true) sigBound width Qv true adversary` in `S.sufCmaGame` directly to
the unrestricted finite planted-query reduction `Cslib.Crypto.vqToForger` in `forgeExperiment`. -/
theorem eval_sufCmaGame_wordVqToForger_eq_forgeExperiment (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} (width Qv : ℕ → ℕ) {n : ℕ}
    (hsigBound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (adversary : VqForger) :
    ProbComp.eval
        (S.sufCmaGame (wordVqToForger (fun _ _ => true) sigBound width Qv true adversary) n) =
      ProbComp.eval
        (forgeExperiment (S.keyGen n) (Signer.ofSign S.sign)
          (fun pk _ msg sig => S.verify pk msg sig) freshPair
          (vqToForger (ProbComp.sampleModIndex (width n) (Qv n))
            (fun pk => adversary.toTyped n pk))) := by
  simp only [sufCmaGame, forgeExperiment, vqToForger, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  have hrun := eval_wordVqToForger_run_eq (fun _ _ => true) sigBound width Qv true adversary n pk
    (Signer.ofSign S.sign sk) (S.signingPairOracle sk)
    (fun ⟨⟨⟩, msg⟩ extLog => by
      simp [signingPairOracle, ProbOracleComp.logOracle, Signer.ofSign_apply,
        PMF.map_comp, Function.comp_def, List.reverse_append])
    (fun _ m prog hprog sig hsig => by
      simp only [Signer.ofSign_apply, Option.some.injEq] at hprog
      exact hsigBound pk sk hkeys m sig (hprog.symm ▸ hsig))
  rw [hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨cand, extLog⟩ _ => ?_
  simp only [Function.comp_def, freshPair, List.contains_eq_mem, List.mem_reverse, decide_not]

private theorem eval_sufCmaGame_wordVqToForger_eq_restrict (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} (width Qv : ℕ → ℕ) {n : ℕ}
    (hsigBound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (adversary : VqForger) :
    ProbComp.eval
        (S.sufCmaGame (wordVqToForger (fun _ _ => true) sigBound width Qv true adversary) n) =
      ProbComp.eval
        (forgeExperiment (S.keyGen n) (Signer.ofSign S.sign)
          (fun pk _ msg sig => S.verify pk msg sig) freshPair
          (vqToForger (ProbComp.sampleModIndex (width n) (Qv n))
            (restrictVqToKeySupport S n adversary))) := by
  classical
  rw [S.eval_sufCmaGame_wordVqToForger_eq_forgeExperiment width Qv hsigBound]
  dsimp only [forgeExperiment, vqToForger, vqToForgerOn]
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  have hpk : ∃ sk', (pk, sk') ∈ (ProbComp.eval (S.keyGen n)).support := ⟨sk, hkeys⟩
  simp only [restrictVqToKeySupport, hpk, ↓reduceIte]

/-- Quantitative fair-coin loss bound for the unrestricted-message `WordSignatureScheme` analogue
of [BonehShoup2023] Section 6.2, Theorem 6.1 (stated there for MACs, pp. 221–223): when
`sigBound n L` bounds honest signature lengths and `adversary n pk` makes at most `Qv n`
verification queries on every supported key pair `(pk, sk) ∈ (S.keyGen n).support`,
`S.sufCmaVqGame adversary n` succeeds with probability at most `Qv n` times the `sufCmaGame`
success probability of `wordVqToForger (fun _ _ => true) sigBound width Qv true adversary`, plus the
fair-coin residue bias `Qv n / 2 ^ width n`. (For public-key signatures, `S.verify pk` is public,
so simulating verification locally avoids the `Q_v` factor; this bound exercises the generic
planted-query reduction `vqToForger`.) -/
theorem succProbability_sufCmaVqGame_le_mul_add (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} (width Qv : ℕ → ℕ) {adversary : VqForger} {n : ℕ}
    (hsigBound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (hQv : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      IsWordVerificationQueryBounded (adversary n pk) (Qv n)) :
    Game.succProbability (ProbComp.eval (S.sufCmaVqGame adversary n)) ≤
      Qv n * Game.succProbability
          (ProbComp.eval
            (S.sufCmaGame
              (wordVqToForger (fun _ _ => true) sigBound width Qv true adversary) n)) +
        Qv n / 2 ^ width n := by
  simp only [Game.succProbability, ← ENNReal.coe_le_coe]
  push_cast [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  rw [eval_sufCmaVqGame_eq_restrict,
    eval_sufCmaGame_wordVqToForger_eq_restrict S width Qv hsigBound]
  exact eval_vqForgeExperiment_le_mul_sampleModIndex_add (S.keyGen n) (Signer.ofSign S.sign)
    (fun pk _ msg sig => S.verify pk msg sig) (fun _ _ => true) (fun _ _ _ _ => rfl)
    (fun keys hkeys _ m _ hprog sig hsig => by
      obtain ⟨rfl⟩ := hprog
      exact S.verify_sign n keys.1 keys.2 hkeys m sig hsig)
    (width n) (Qv n)
    (isVerificationQueryBounded_restrictVqToKeySupport S n (Qv n) adversary hQv)

/-- Exact dyadic loss bound for the unrestricted-message `WordSignatureScheme` analogue of
[BonehShoup2023] Section 6.2, Theorem 6.1 (stated there for MACs, pp. 221–223): proves
`≤ Qv n * succProbability (S.sufCmaGame ...)` with no additive error term when `Qv n = 0` or
`Qv n ∣ 2 ^ width n`, exercising the generic planted-query reduction `vqToForger`. -/
theorem succProbability_sufCmaVqGame_le_mul (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} (width Qv : ℕ → ℕ) {adversary : VqForger} {n : ℕ}
    (hsigBound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (hdvd : Qv n = 0 ∨ Qv n ∣ 2 ^ width n)
    (hQv : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      IsWordVerificationQueryBounded (adversary n pk) (Qv n)) :
    Game.succProbability (ProbComp.eval (S.sufCmaVqGame adversary n)) ≤
      Qv n * Game.succProbability
        (ProbComp.eval
          (S.sufCmaGame
            (wordVqToForger (fun _ _ => true) sigBound width Qv true adversary) n)) := by
  have hle := eval_vqForgeExperiment_le_mul_sampleModIndex_of_dvd
    (S.keyGen n) (Signer.ofSign S.sign)
    (fun pk _ msg sig => S.verify pk msg sig) (fun _ _ => true) (fun _ _ _ _ => rfl)
    (fun keys hkeys _ m _ hprog sig hsig => by
      obtain ⟨rfl⟩ := hprog
      exact S.verify_sign n keys.1 keys.2 hkeys m sig hsig)
    (width n) (Qv n) hdvd
    (isVerificationQueryBounded_restrictVqToKeySupport S n (Qv n) adversary hQv)
  rw [← eval_sufCmaVqGame_eq_restrict,
    ← eval_sufCmaGame_wordVqToForger_eq_restrict S width Qv hsigBound] at hle
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Every `SUFCMA`-secure `WordSignatureScheme` is `SUFCMAVq`-secure: the unrestricted-message
signature analogue of [BonehShoup2023] Section 6.2, Theorem 6.1 (stated there for MACs,
pp. 221–223), proved here via the generic planted-query reduction `wordVqToForger` / `vqToForger`
(public-key signatures also admit a tight `1×` local-verification reduction). -/
theorem SUFCMA.sufCmaVq {S : WordSignatureScheme} (h : S.SUFCMA) : S.SUFCMAVq := by
  obtain ⟨sigBound, hsigPoly, hsigValid⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨ck, dk, hkeyLen⟩ := S.keyGen_ppt.length_le
  apply SUFCMAVq.of_negligible
  intro adversary hadversary
  obtain ⟨cq, dq, hqbounds⟩ := hadversary.query_bounds
  let Qv : ℕ → ℕ := fun n => cq * (n + ck * (n + 1) ^ dk + 2) ^ dq
  have hforger := h.negligible
    (wordVqToForger (fun _ _ => true) sigBound (fun n => n) Qv true adversary)
    (isOraclePPT_wordVqToForger (ComputableInPolyTime.const true) hsigPoly .id' (by fun_prop)
      true hadversary)
  have hbound (n : ℕ) := S.succProbability_sufCmaVqGame_le_mul_add (fun m => m) Qv
    (fun pk sk hkeys msg sig hsig => hsigValid n (pk, sk) hkeys msg sig hsig)
    (fun pk sk hkeys => by
      have hk := hkeyLen n (pk, sk) hkeys
      simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hk
      exact (IsWordVerificationQueryBounded.of_isQueryBounded (hqbounds n pk).1).mono
        (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)))
  dsimp only [Qv] at hforger hbound
  negligible using hbound

/-- For every `WordSignatureScheme`, strong unforgeability with verification queries (`SUFCMAVq`)
is equivalent to strong unforgeability without verification queries (`SUFCMA`, [BonehShoup2023],
Attack Game 13.2 / Definition 13.3, p. 530); signature analogue of the MAC equivalence in
Section 6.2, Theorem 6.1 (pp. 221–223), proved here via `wordVqToForger` / `vqToForger`. -/
theorem sufCmaVq_iff_sufCma (S : WordSignatureScheme) : S.SUFCMAVq ↔ S.SUFCMA :=
  ⟨SUFCMAVq.sufCma, SUFCMA.sufCmaVq⟩

end WordSignatureScheme

end Cslib.Crypto
