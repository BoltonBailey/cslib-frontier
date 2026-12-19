/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Verifier.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Honest-prover completeness, query budgets, and transcript bounds for word GKR verifiers

Proves honest-prover completeness (`acceptProb_verifierWithLineCheck_of_honestProver_withCheck`),
query-count/message-length budgets (`queryBounds_verifierWithLineCheck`), and history-function
prover transcript bounds (`support_runWith_verifierWithLineCheck_historyReply`).
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec Cslib.Interactive.GKR.Verifier
open Sumcheck (WordState)
open Polynomial (evalCoeffListMod)
open scoped Cslib.Interactive.GKR.Verifier

/-! ### Honest-prover completeness -/

/-- Honest replies in the reduction from layer `i + 1` at point `z` to layer `i`. The state
`st rem pt ch wait` records the remaining layers, current point and challenges received so far.
The prover waits for a scalar challenge precisely when `wait` is true. -/
structure HonestLayerResponses {I : Type} (circuit : I → LayeredCircuit) (inst : Instance I)
    [Fact inst.modulus.Prime] (prover : Complexity.Prover Unit)
    (st : ℕ → List ℕ → List ℕ → Bool → prover.State) (i : ℕ) (z : List ℕ) : Prop where
  /-- Before all `2 * width i` challenges arrive, a request returns the round polynomial. -/
  sumcheckRequest : ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
    ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < inst.modulus) ∧
      Polynomial.ofNatCoeffList inst.modulus cs =
        Sumcheck.roundPoly
          ((circuit inst.index).summand i
            ((circuit inst.index).value
              (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)
            (vecOfList inst.modulus ((circuit inst.index).width (i + 1)) z))
          (vecOfList inst.modulus ch.length ch) ∧
      prover.respond ((), []) (st (i + 1) z ch false) =
        PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true)
  /-- A scalar challenge extends the sumcheck prefix and enables the next request. -/
  sumcheckChallenge : ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
    ∀ r, r < inst.modulus →
    ∃ w, prover.respond ((), encNat r) (st (i + 1) z ch true) =
      PMF.pure (w, st (i + 1) z (ch ++ [r]) false)
  /-- After both points have been sampled, return the restriction to their line. -/
  lineRequest : ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
    ∃ cs : List ℕ, cs.length ≤ (circuit inst.index).width i + 1 ∧
      (∀ c ∈ cs, c < inst.modulus) ∧
      Polynomial.ofNatCoeffList inst.modulus cs =
        restrictLine
          (vecOfList inst.modulus ((circuit inst.index).width i)
            (ch.take ((circuit inst.index).width i)))
          (vecOfList inst.modulus ((circuit inst.index).width i)
            ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)))
          ((circuit inst.index).value
            (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i) ∧
      prover.respond ((), []) (st (i + 1) z ch false) =
        PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true)
  /-- Move to the next layer at the challenged point on the line, with a fresh prefix. -/
  lineChallenge : ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
    ∀ t, t < inst.modulus →
    ∃ w, prover.respond ((), encNat t) (st (i + 1) z ch true) =
      PMF.pure (w, st i (lineMod inst.modulus ((circuit inst.index).width i)
        (ch.take ((circuit inst.index).width i))
        ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)) t)
        [] false)

private theorem runWith_take_query_bind_of_pure {α State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool)) (q : Unit × List Bool)
    (lim : ℕ) (s s' : State) (w : List Bool) (h : respond q s = PMF.pure (w, s'))
    (k : List Bool → FunctionOracleComp Unit α) :
    ProbOracleComp.runWith respond (List.take lim <$> ProbOracleComp.query q >>= k) s =
      ProbOracleComp.runWith respond (k (w.take lim)) s' := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    h, PMF.pure_map, Prod.map, id_eq, PMF.pure_bind]

private theorem support_runWith_roundStep_honest {α State : Type} {p cw lim : ℕ} [Fact p.Prime]
    (respond : Unit × List Bool → StateT State PMF (List Bool))
    {s₀ s₁ : State} {s₂ : ℕ → State} {w₀ : List Bool}
    (hreq : respond ((), []) s₀ = PMF.pure (w₀, s₁))
    (hchal : ∀ r < p, ∃ w, respond ((), encNat r) s₁ = PMF.pure (w, s₂ r))
    {cont : List Bool → ℕ → FunctionOracleComp Unit α} {out : α × State}
    (hout : out ∈ (ProbOracleComp.runWith respond (do
      let raw ← List.take lim <$> ProbOracleComp.query ((), [])
      let r ← ProbOracleComp.sample (sampleModNat cw p)
      let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat r)
      cont raw r) s₀).support) :
    ∃ r < p, out ∈ (ProbOracleComp.runWith respond (cont (w₀.take lim) r) (s₂ r)).support := by
  rw [runWith_take_query_bind_of_pure _ _ _ _ _ _ hreq, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, PMF.bind_map] at hout
  supp_cases hout with ⟨r, hr, hout⟩
  have hrLt := lt_of_mem_support_sampleModNat (Nat.Prime.pos Fact.out) hr
  obtain ⟨w, hw⟩ := hchal r hrLt
  rw [Function.comp_apply, runWith_take_query_bind_of_pure _ _ _ _ _ _ hw] at hout
  exact ⟨r, hrLt, hout⟩

private theorem evalCoeffListMod_decode_eq {p d : ℕ} [Fact p.Prime] {cs : List ℕ}
    {q : Polynomial (ZMod p)} (hlen : cs.length ≤ d + 1) (hlt : ∀ c ∈ cs, c < p)
    (hpoly : Polynomial.ofNatCoeffList p cs = q) (x : ℕ) :
    ((evalCoeffListMod p x
      (decodeResidues p d ((encodeResidues p cs).take (polyLimit p d))) : ℕ) : ZMod p) =
      q.eval (x : ZMod p) := by
  rw [Polynomial.natCast_evalCoeffListMod]
  change (Polynomial.ofNatCoeffList p _).eval (x : ZMod p) = _
  rw [(ofNatCoeffList_decodeResidues_take_encodeResidues (Nat.Prime.pos Fact.out) d hlt
    hlen).trans hpoly]

private def HonestLayerInv {I : Type} (circuit : I → LayeredCircuit) (inst : Instance I)
    [Fact inst.modulus.Prime] (k : ℕ) (st : LayerState) : Prop :=
  let C := circuit inst.index
  let p := inst.modulus
  st.remaining = k ∧ st.ok = true ∧ st.point.length = C.width k ∧
    eval (vecOfList p (C.width k) st.point)
      (multilinearExtension (C.value (tableFn p (C.width 0) inst.input) k)) = (st.value : ZMod p)

private theorem support_runWith_sumcheck_iterate_honest {p cw n : ℕ} [Fact p.Prime]
    (Ppoly : MvPolynomial (Fin n) (ZMod p)) (prover : Complexity.Prover Unit)
    (st : List ℕ → Bool → prover.State) (sc₀ : WordState) (hok₀ : sc₀.ok = true)
    (hch₀ : sc₀.challenges = [])
    (hclaim₀ : Sumcheck.partialSum Ppoly (vecOfList p 0 sc₀.challenges) = (sc₀.claim : ZMod p))
    (hreq : ∀ ch : List ℕ, ch.length < n → ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < p) ∧
      Polynomial.ofNatCoeffList p cs = Sumcheck.roundPoly Ppoly (vecOfList p ch.length ch) ∧
      prover.respond ((), []) (st ch false) = PMF.pure (encodeResidues p cs, st ch true))
    (hchal : ∀ ch : List ℕ, ch.length < n → ∀ r, r < p →
      ∃ w, prover.respond ((), encNat r) (st ch true) = PMF.pure (w, st (ch ++ [r]) false)) :
    ∀ k, k ≤ n → ∀ out ∈ (ProbOracleComp.runWith prover.respond
        (OracleComp.iterate k (sumcheckStep p cw) sc₀) (st [] false)).support,
      out.1.ok = true ∧ out.1.challenges.length = k ∧
      Sumcheck.partialSum Ppoly (vecOfList p k out.1.challenges) = (out.1.claim : ZMod p) ∧
      out.2 = st out.1.challenges false
  | 0, _, out, hout => by
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hout
    exact hout ▸ ⟨hok₀, by simp [hch₀], hclaim₀, by simp [hch₀]⟩
  | k + 1, hk, out, hout => by
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at hout
    supp_cases hout with ⟨mid, hmid, hout⟩
    obtain ⟨hok, hlen, hclaim, hmst⟩ :=
      support_runWith_sumcheck_iterate_honest Ppoly prover st sc₀ hok₀ hch₀ hclaim₀ hreq hchal k
        (by omega) mid hmid
    obtain ⟨cs, hcs_len, hcs_lt, hcs_poly, hresp⟩ := hreq mid.1.challenges (by omega)
    rw [hlen] at hcs_poly
    rw [hmst, sumcheckStep] at hout
    obtain ⟨r, _, hout⟩ :=
      support_runWith_roundStep_honest prover.respond hresp (hchal mid.1.challenges (by omega)) hout
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    set rs := decodeResidues p 2 ((encodeResidues p cs).take (polyLimit p 2))
    have hEv := evalCoeffListMod_decode_eq (d := 2) hcs_len hcs_lt hcs_poly
    have hchk : (evalCoeffListMod p 0 rs + evalCoeffListMod p 1 rs) % p = mid.1.claim % p :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp <| by
        rw [Nat.cast_add, hEv 0, hEv 1, Nat.cast_zero, Nat.cast_one,
          Sumcheck.roundPoly_eval_zero_add_one Ppoly (by omega), hclaim]
    refine ⟨by simp [WordState.advance, hok, hchk], by simp [WordState.advance, hlen], ?_, rfl⟩
    simpa [WordState.advance] using
      (by rw [hEv r, Sumcheck.eval_roundPoly_eq, vecOfList_append_singleton hlen r] :
        Sumcheck.partialSum Ppoly (vecOfList p (k + 1) (mid.1.challenges ++ [r])) =
          ((evalCoeffListMod p r rs : ℕ) : ZMod p))

section LayerDescent

variable {I : Type} (circuit : I → LayeredCircuit)
  (check : LineEquation I → FunctionOracleComp Unit Bool)
  (inst : Instance I) [Fact inst.modulus.Prime] (cw : ℕ)
  (prover : Complexity.Prover Unit)
  (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.modulus = inst.modulus →
    q.Correct circuit →
    ∀ s : prover.State, ProbOracleComp.runWith prover.respond (check q) s = PMF.pure (true, s))
  (st : ℕ → List ℕ → List ℕ → Bool → prover.State)

include hcheck

private theorem support_runWith_layerExecWith_honest {i : ℕ} (hi : i < (circuit inst.index).depth)
    (stL : LayerState) (hinv : HonestLayerInv circuit inst (i + 1) stL)
    (honest : HonestLayerResponses circuit inst prover st i stL.point) :
    ∀ out ∈ (ProbOracleComp.runWith prover.respond (layerExecWith circuit check inst cw stL)
        (st (i + 1) stL.point [] false)).support,
      HonestLayerInv circuit inst i out.1 ∧ out.2 = st i out.1.point [] false := by
  obtain ⟨hrem, hok, _, hval⟩ := hinv
  set C := circuit inst.index
  set p := inst.modulus
  set kIn := C.width i
  set W := C.value (tableFn p (C.width 0) inst.input) i
  set z := vecOfList p (C.width (i + 1)) stL.point
  intro out hout
  simp only [layerExecWith, hrem, Nat.add_sub_cancel, ProbOracleComp.runWith_bind] at hout
  supp_cases hout with ⟨mid, hsc, hout⟩
  have h2k : 2 * kIn = kIn + kIn := Nat.two_mul kIn
  obtain ⟨hsc_ok, hsc_len, hsc_claim, hst⟩ := support_runWith_sumcheck_iterate_honest
    (C.summand i W z) prover (st (i + 1) stL.point) ⟨[], stL.value, stL.ok⟩ hok rfl (by
      rw [Subsingleton.elim (vecOfList p 0 []) Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
        C.sum_eval_summand]
      exact hval)
    (fun ch hch => honest.sumcheckRequest ch (by simpa only [Nat.two_mul] using hch))
    (fun ch hch => honest.sumcheckChallenge ch (by simpa only [Nat.two_mul] using hch))
    (2 * kIn) h2k.le mid hsc
  rw [h2k] at hsc_claim
  obtain ⟨cs, hcs_len, hcs_lt, hcs_poly, hresp⟩ := honest.lineRequest mid.1.challenges hsc_len
  rw [hst, lineStepExecWith, hrem, Nat.add_sub_cancel] at hout
  obtain ⟨t, _, hout⟩ := support_runWith_roundStep_honest prover.respond hresp
    (honest.lineChallenge mid.1.challenges hsc_len) hout
  rw [ProbOracleComp.runWith_map] at hout
  set y := mid.1.challenges.take kIn
  set w' := (mid.1.challenges.drop kIn).take kIn
  set rs := decodeResidues p kIn ((encodeResidues p cs).take (polyLimit p kIn))
  have hEval (a : ℕ) : ((evalCoeffListMod p a rs : ℕ) : ZMod p) =
      eval (line (vecOfList p kIn y) (vecOfList p kIn w') (a : ZMod p))
        (multilinearExtension W) := by
    rw [evalCoeffListMod_decode_eq hcs_len hcs_lt hcs_poly, eval_restrictLine]
  have hEnd : eval (Fin.append (vecOfList p kIn y) (vecOfList p kIn w')) (C.summand i W z) =
      (mid.1.claim : ZMod p) := by
    have hvec : vecOfList p (kIn + kIn) mid.1.challenges =
        Fin.append (vecOfList p kIn y) (vecOfList p kIn w') := funext <| Fin.addCases
      (fun a => (Fin.append_left _ _ a).symm ▸ (congrFun (vecOfList_take_castAdd _) a).symm)
      (fun a => (Fin.append_right _ _ a).symm ▸ (congrFun (vecOfList_drop_natAdd _) a).symm)
    rw [← hvec, ← Sumcheck.partialSum_self]
    exact hsc_claim
  have hlineCorr : (⟨inst.index, i, p, stL.point, y, w', mid.1.claim,
      evalCoeffListMod p 0 rs, evalCoeffListMod p 1 rs⟩ : LineEquation I).Correct circuit := by
    refine ⟨hi, Nat.Prime.pos Fact.out, ?_⟩
    rw [← hEnd, C.eval_summand, LayeredCircuit.combine]
    simp only [hEval 0, hEval 1, Nat.cast_zero, Nat.cast_one, line_zero, line_one]
    rfl
  rw [hcheck _ rfl rfl hlineCorr, PMF.pure_map, PMF.mem_support_pure_iff] at hout
  subst hout
  dsimp only [Prod.map, id_eq]
  refine ⟨⟨rfl, by simp [hsc_ok], length_lineMod p kIn y w' t, ?_⟩, rfl⟩
  rw [vecOfList_lineMod]
  exact (hEval t).symm

private theorem support_runWith_layerExecWith_iterate_honest
    (honest : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      HonestLayerResponses circuit inst prover st i z) :
    ∀ k, k ≤ (circuit inst.index).depth → ∀ stL₀ : LayerState,
      HonestLayerInv circuit inst (circuit inst.index).depth stL₀ →
      ∀ out ∈ (ProbOracleComp.runWith prover.respond
          (OracleComp.iterate k (layerExecWith circuit check inst cw) stL₀)
          (st (circuit inst.index).depth stL₀.point [] false)).support,
        HonestLayerInv circuit inst ((circuit inst.index).depth - k) out.1 ∧
          out.2 = st ((circuit inst.index).depth - k) out.1.point [] false
  | 0, _, stL₀, hinv, out, hout => by
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hout
    exact hout ▸ ⟨by simpa only [Nat.sub_zero] using hinv, by simp⟩
  | k + 1, hk, stL₀, hinv, out, hout => by
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at hout
    supp_cases hout with ⟨mid, hmid, hout⟩
    obtain ⟨hminv, hmst⟩ := support_runWith_layerExecWith_iterate_honest honest k (by omega)
      stL₀ hinv mid hmid
    have hsub : (circuit inst.index).depth - k = ((circuit inst.index).depth - (k + 1)) + 1 := by
      omega
    rw [hmst, hsub] at hout
    rw [hsub] at hminv
    exact support_runWith_layerExecWith_honest circuit check inst cw prover hcheck st (by omega)
      mid.1 hminv (honest _ (by omega) _ hminv.2.2.1) out hout

end LayerDescent

/-- For a correct claimed output and a prime modulus meeting `minModulus`,
`verifierWithLineCheck` accepts with probability `1` when the prover responds honestly to the
output challenge, degree-`≤ 2` sumcheck rounds and degree-`≤ width i` line restrictions.
The delegated checker must accept every correct same-index, same-modulus line equation with
certainty and preserve the outer prover state. -/
theorem acceptProb_verifierWithLineCheck_of_honestProver_withCheck {I : Type}
    (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) [Fact inst.modulus.Prime]
    (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor circuit)
    (prover : Complexity.Prover Unit)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.modulus = inst.modulus →
      q.Correct circuit →
      ∀ s : prover.State, ProbOracleComp.runWith prover.respond (check q) s = PMF.pure (true, s))
    (st : ℕ → List ℕ → List ℕ → Bool → prover.State)
    (hOut : ∀ r : List ℕ, r.length = (circuit inst.index).width (circuit inst.index).depth →
      (∀ v ∈ r, v < inst.modulus) →
      ∃ w, prover.respond ((), encNatList r) prover.init =
        PMF.pure (w, st (circuit inst.index).depth r [] false))
    (honest : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      HonestLayerResponses circuit inst prover st i z) :
    acceptProb (verifierWithLineCheck circuit check inst) prover = 1 := by
  set C := circuit inst.index
  set p := inst.modulus
  have hFalse : ((prover.run (verifierWithLineCheck circuit check inst)
      prover.init).map Prod.fst) false = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨⟨b, s⟩, hmem, hb⟩
    dsimp only at hb
    subst hb
    rw [Complexity.Prover.run_eq_runWith,
      verifierWithLineCheck_of_le_minModulus circuit check hmin,
      outputPrefix, bind_assoc, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map] at hmem
    supp_cases hmem with ⟨r, hr, hmem⟩
    obtain ⟨hr_len, hr_mem⟩ := (mem_support_replicate_iff _ _ _).mp hr
    have hr_lt := fun v hv => lt_of_mem_support_sampleModNat (Nat.Prime.pos Fact.out) (hr_mem v hv)
    obtain ⟨w, hw⟩ := hOut r hr_len hr_lt
    rw [Function.comp_apply, bind_assoc, runWith_take_query_bind_of_pure _ _ _ _ _ _ hw,
      pure_bind, ProbOracleComp.runWith_map] at hmem
    supp_cases hmem with ⟨final, hstep, hres⟩
    obtain ⟨⟨_, hfok, _, hfval⟩, _⟩ :=
      support_runWith_layerExecWith_iterate_honest circuit check inst
        (coinBits p (challengeCount C)) prover hcheck st honest C.depth le_rfl
        ⟨C.depth, r, evalTableMLEMod p (C.width C.depth) inst.claimedOutput r, true⟩
        ⟨rfl, rfl, hr_len, by
          rw [natCast_evalTableMLEMod]
          exact congrArg (fun f => eval (vecOfList p (C.width C.depth) r) (multilinearExtension f))
            hcorr.symm⟩ final hstep
    rw [Nat.sub_self] at hfval
    have hres1 : (final.1.ok &&
        decide (evalTableMLEMod p (C.width 0) inst.input final.1.point = final.1.value % p)) =
        false := (Prod.mk.inj hres).1
    simp [hfok, (evalTableMLEMod_eq_mod_iff p (C.width 0) inst.input _ _).mpr hfval] at hres1
  have hSum := ((prover.run (verifierWithLineCheck circuit check inst)
    prover.init).map Prod.fst).tsum_coe
  rwa [tsum_bool, hFalse, zero_add] at hSum

/-! ### Query-count and message-length budgets -/

private theorem one_le_layerCost (C : LayeredCircuit) : 1 ≤ layerCost C := by
  unfold layerCost
  omega

local grind_pattern one_le_layerCost => layerCost C

private theorem evalCoeffListMod_lt_of_pos {p : ℕ} (hp : 0 < p) (x : ℕ) (cs : List ℕ) :
    evalCoeffListMod p x cs < p := by
  simpa only [max_eq_left (Nat.succ_le_of_lt hp)] using Polynomial.evalCoeffListMod_lt p x cs

local grind_pattern evalCoeffListMod_lt_of_pos => evalCoeffListMod p x cs

private theorem mem_support_sampleModNat_lt {p cw r : ℕ} (hp : 0 < p)
    (hr : r ∈ OracleComp.support (ProbOracleComp.sample (sampleModNat cw p) :
      FunctionOracleComp Unit ℕ)) : r < p :=
  lt_of_mem_support_sampleModNat hp (by rwa [ProbOracleComp.support_sample] at hr)

private theorem mem_support_replicate_sampleModNat {p cw k : ℕ} (hp : 0 < p) {r : List ℕ}
    (hr : r ∈ OracleComp.support
      (ProbOracleComp.sample (OracleComp.replicate k (sampleModNat cw p)) :
        FunctionOracleComp Unit (List ℕ))) :
    r.length = k ∧ ∀ v ∈ r, v < p := by
  rw [ProbOracleComp.support_sample, mem_support_replicate_iff] at hr
  exact ⟨hr.1, fun v hv => lt_of_mem_support_sampleModNat hp (hr.2 v hv)⟩

section QueryBudgets

variable {I : Type} (circuit : I → LayeredCircuit)
  (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)

private def LineCheckBudgets (qCap mCap : ℕ) : Prop :=
  ∀ q : LineEquation I,
    q.index = inst.index → q.layer < (circuit inst.index).depth → q.modulus = inst.modulus →
    q.point.length = (circuit inst.index).width (q.layer + 1) →
    q.left.length ≤ (circuit inst.index).width q.layer →
    q.right.length ≤ (circuit inst.index).width q.layer →
    (∀ v ∈ q.point, v < inst.modulus) → (∀ v ∈ q.left, v < inst.modulus) →
    (∀ v ∈ q.right, v < inst.modulus) →
    q.claim < inst.modulus → q.atZero < inst.modulus → q.atOne < inst.modulus →
    (check q).IsQueryBounded qCap ∧ (check q).QueriesSatisfy fun req => req.2.length ≤ mCap

private def ValidLayerState (rem : ℕ) (st : LayerState) : Prop :=
  st.remaining = rem ∧ st.point.length = (circuit inst.index).width st.remaining ∧
    (∀ v ∈ st.point, v < inst.modulus) ∧ st.value < inst.modulus

private theorem roundStep_queryBounds {p cw lim n cap : ℕ} {α : Type}
    (hp : 0 < p) (hm : (encNat p).length ≤ cap)
    {cont : List Bool → ℕ → FunctionOracleComp Unit α}
    (hcnt : ∀ raw r, (cont raw r).IsQueryBounded n)
    (hmsg : ∀ raw, ∀ r < p,
      (cont raw r).QueriesSatisfy fun req : Unit × List Bool => req.2.length ≤ cap) :
    let step : FunctionOracleComp Unit α := do
      let raw ← List.take lim <$> ProbOracleComp.query ((), [])
      let r ← ProbOracleComp.sample (sampleModNat cw p)
      let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat r)
      cont raw r
    step.IsQueryBounded (2 + n) ∧
      step.QueriesSatisfy fun req : Unit × List Bool => req.2.length ≤ cap := by
  refine ⟨by
      rw [show 2 + n = n + 1 + 1 by omega]
      exact ProbOracleComp.isCostBounded_query_map_bind (n := n + 1) fun raw =>
        ProbOracleComp.isCostBounded_sample_bind fun r =>
          ProbOracleComp.isCostBounded_query_map_bind (n := n) fun _ => hcnt raw r,
    OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query (by simp)))
      fun raw => OracleComp.IsCostBounded.bind_on_support (m := 0)
        (ProbOracleComp.QueriesSatisfy.sample _) fun r hr =>
        OracleComp.QueriesSatisfy.bind ((OracleComp.queriesSatisfy_map_iff _ _).mpr
          (ProbOracleComp.QueriesSatisfy.query
            ((length_encNat_mono (mem_support_sampleModNat_lt hp hr).le).trans hm)))
          fun _ => hmsg raw r (mem_support_sampleModNat_lt hp hr)⟩

private theorem layerExecWith_step_support_and_queryBounds
    (hp : 0 < inst.modulus) (cw qCap mCap : ℕ)
    (hc : LineCheckBudgets circuit check inst qCap mCap) {st : LayerState}
    (hlt : st.remaining - 1 < (circuit inst.index).depth)
    (hpt : st.point.length = (circuit inst.index).width (st.remaining - 1 + 1))
    (hv : ∀ v ∈ st.point, v < inst.modulus) (hval : st.value < inst.modulus) :
    (layerExecWith circuit check inst cw st).IsQueryBounded
        (4 * (circuit inst.index).width (st.remaining - 1) + 2 + qCap) ∧
      ((layerExecWith circuit check inst cw st).QueriesSatisfy fun req =>
        req.2.length ≤ max mCap (encNat inst.modulus).length) ∧
      ∀ res ∈ OracleComp.support (layerExecWith circuit check inst cw st),
        ValidLayerState circuit inst (st.remaining - 1) res := by
  dsimp only [layerExecWith]
  set kIn := (circuit inst.index).width (st.remaining - 1)
  have hscStep (sc : WordState) : (sumcheckStep inst.modulus cw sc).IsQueryBounded 2 ∧
      (sumcheckStep inst.modulus cw sc).QueriesSatisfy fun req =>
        req.2.length ≤ (encNat inst.modulus).length :=
    roundStep_queryBounds hp le_rfl (fun _ _ => .pure _ 0) fun _ _ _ => .pure _
  have hsc_sup : ∀ sc ∈ OracleComp.support (OracleComp.iterate (2 * kIn)
      (sumcheckStep inst.modulus cw) ⟨[], st.value, st.ok⟩),
      (∀ v ∈ sc.challenges, v < inst.modulus) ∧ sc.claim < inst.modulus :=
    OracleComp.iterate_invariant (fun _ (x : WordState) =>
        (∀ v ∈ x.challenges, v < inst.modulus) ∧ x.claim < inst.modulus) ⟨by simp, hval⟩
      fun _ s _ hs next hnext => by
        simp only [sumcheckStep, WordState.advance] at hnext
        supp_cases hnext with ⟨raw, -, r, hr, _, -, rfl⟩
        exact ⟨fun v hv' => (List.mem_append.mp hv').elim (hs.1 v) fun h =>
          List.mem_singleton.mp h ▸ mem_support_sampleModNat_lt hp hr, by grind⟩
  have hln (sc : WordState) (hsc : sc ∈ OracleComp.support (OracleComp.iterate (2 * kIn)
      (sumcheckStep inst.modulus cw) ⟨[], st.value, st.ok⟩)) :
      (lineStepExecWith circuit check inst cw st sc).IsQueryBounded (2 + qCap) ∧
        (lineStepExecWith circuit check inst cw st sc).QueriesSatisfy fun req =>
          req.2.length ≤ max mCap (encNat inst.modulus).length := by
    have hq_b (raw : List Bool) := hc
      ⟨inst.index, st.remaining - 1, inst.modulus, st.point,
        sc.challenges.take kIn, (sc.challenges.drop kIn).take kIn, sc.claim,
        evalCoeffListMod inst.modulus 0 (decodeResidues inst.modulus kIn raw),
        evalCoeffListMod inst.modulus 1 (decodeResidues inst.modulus kIn raw)⟩
      rfl hlt rfl hpt (List.length_take_le _ _) (List.length_take_le _ _) hv
      (fun v hv' => (hsc_sup sc hsc).1 v (List.mem_of_mem_take hv'))
      (fun v hv' => (hsc_sup sc hsc).1 v (List.mem_of_mem_drop (List.mem_of_mem_take hv')))
      (hsc_sup sc hsc).2 (by grind) (by grind)
    exact roundStep_queryBounds hp (le_max_right _ _)
      (fun raw _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hq_b raw).1)
      fun raw _ _ => (OracleComp.queriesSatisfy_map_iff _ _).mpr
        ((hq_b raw).2.mono fun _ h => h.trans (le_max_left _ _))
  refine ⟨(OracleComp.IsCostBounded.bind_on_support
      ((OracleComp.IsCostBounded.iterate (fun s => (hscStep s).1) (2 * kIn)
        ⟨[], st.value, st.ok⟩).mono (show 2 * kIn * 2 ≤ 4 * kIn by omega))
      fun sc hsc => (hln sc hsc).1).mono (by omega),
    OracleComp.IsCostBounded.bind_on_support (m := 0)
      (ProbOracleComp.QueriesSatisfy.mono
        ((OracleComp.IsCostBounded.iterate (fun s => (hscStep s).2) (2 * kIn)
          ⟨[], st.value, st.ok⟩).mono (by simp)) fun _ h => h.trans (le_max_right _ _))
      fun sc hsc => (hln sc hsc).2,
    fun res hres => ?_⟩
  obtain ⟨hrem, hlen, _, _⟩ := layerExecWith_support_bounds circuit check inst cw st res hres
  dsimp only [lineStepExecWith] at hres
  supp_cases hres with ⟨sc, -, raw, -, t, -, _, -, _, -, rfl⟩
  exact ⟨hrem, hlen, fun v hv' => mem_lineMod_lt hp _ _ _ v hv', by grind⟩

private theorem iterate_layerExecWith_queryBounds
    (hp : 0 < inst.modulus) (cw qCap mCap : ℕ)
    (hc : LineCheckBudgets circuit check inst qCap mCap) :
    ∀ k, k ≤ (circuit inst.index).depth → ∀ st,
      ValidLayerState circuit inst (circuit inst.index).depth st →
      ProbOracleComp.IsQueryBounded
          (OracleComp.iterate k (layerExecWith circuit check inst cw) st)
          (∑ i ∈ Finset.Ico ((circuit inst.index).depth - k) (circuit inst.index).depth,
            (4 * (circuit inst.index).width i + 2 + qCap)) ∧
        ProbOracleComp.QueriesSatisfy
          (fun req => req.2.length ≤ max mCap (encNat inst.modulus).length)
          (OracleComp.iterate k (layerExecWith circuit check inst cw) st) ∧
        ∀ res ∈ OracleComp.support (OracleComp.iterate k (layerExecWith circuit check inst cw) st),
          ValidLayerState circuit inst ((circuit inst.index).depth - k) res
  | 0, _, st, hst => by
    refine ⟨by simp [OracleComp.IsCostBounded.pure], OracleComp.QueriesSatisfy.pure _,
      fun res hres => ?_⟩
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    simpa only [Nat.sub_zero] using hst
  | k + 1, hk, st, hst => by
    obtain ⟨ih_cnt, ih_msg, ih_sup⟩ :=
      iterate_layerExecWith_queryBounds hp cw qCap mCap hc k (by omega) st hst
    have hstep (mid : LayerState) (hmid : mid ∈ OracleComp.support
        (OracleComp.iterate k (layerExecWith circuit check inst cw) st)) := by
      obtain ⟨hmrem, hmpt, hmv, hmval⟩ := ih_sup mid hmid
      have hsub := layerExecWith_step_support_and_queryBounds circuit check inst hp cw qCap mCap hc
        (by omega) (by
          rw [show mid.remaining - 1 + 1 = mid.remaining by omega]
          exact hmpt) hmv hmval
      rwa [show mid.remaining - 1 = (circuit inst.index).depth - (k + 1) by omega] at hsub
    have hsum : ∑ j ∈ Finset.Ico ((circuit inst.index).depth - (k + 1))
          (circuit inst.index).depth, (4 * (circuit inst.index).width j + 2 + qCap) =
        ∑ j ∈ Finset.Ico ((circuit inst.index).depth - k) (circuit inst.index).depth,
          (4 * (circuit inst.index).width j + 2 + qCap) +
          (4 * (circuit inst.index).width ((circuit inst.index).depth - (k + 1)) + 2 + qCap) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega),
        show (circuit inst.index).depth - (k + 1) + 1 = (circuit inst.index).depth - k by omega,
        Nat.add_comm]
    refine ⟨?_, ?_, fun res hres => ?_⟩
    · rw [OracleComp.iterate_succ, hsum]
      exact OracleComp.IsCostBounded.bind_on_support ih_cnt fun m hm => (hstep m hm).1
    · rw [OracleComp.iterate_succ]
      exact OracleComp.IsCostBounded.bind_on_support (m := 0) ih_msg fun m hm => (hstep m hm).2.1
    · rw [OracleComp.iterate_succ] at hres
      supp_cases hres with ⟨mid, hmid, hres⟩
      exact (hstep mid hmid).2.2 res hres

private theorem outputPrefix_valid_and_queryBounds (hp : 0 < inst.modulus) (cw mCap : ℕ) :
    let B := max mCap (max 1 ((circuit inst.index).width (circuit inst.index).depth) *
      (2 * (encNat inst.modulus).length + 1))
    let op := outputPrefix (circuit inst.index) inst.modulus cw inst.claimedOutput
    op.IsQueryBounded 1 ∧
      (op.QueriesSatisfy fun req => req.2.length ≤ B) ∧
      ∀ init ∈ OracleComp.support op,
        ValidLayerState circuit inst (circuit inst.index).depth init := by
  refine ⟨ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ _,
    OracleComp.IsCostBounded.bind_on_support (m := 0)
      (ProbOracleComp.QueriesSatisfy.sample _) fun r hr => ?_,
    fun init hi => ?_⟩
  · obtain ⟨hr_len, hr_lt⟩ := mem_support_replicate_sampleModNat hp hr
    exact OracleComp.QueriesSatisfy.bind ((OracleComp.queriesSatisfy_map_iff _ _).mpr
      (ProbOracleComp.QueriesSatisfy.query
        (((length_encList_le_mul encNat hr_len.le fun v hv =>
          length_encNat_mono (hr_lt v hv).le).trans
            (Nat.mul_le_mul_right _ (le_max_right _ _))).trans (le_max_right _ _))))
      fun _ => OracleComp.QueriesSatisfy.pure _
  · dsimp only [outputPrefix] at hi
    supp_cases hi with ⟨r, hr, _, -, rfl⟩
    obtain ⟨hr_len, hr_lt⟩ := mem_support_replicate_sampleModNat hp hr
    exact ⟨rfl, hr_len, hr_lt, evalTableMLEMod_lt hp _ _ _⟩

end QueryBudgets

/-- Query-count and query-message-length budgets for `verifierWithLineCheck` against arbitrary
stateful provers, parameterized by budgets `(qCap, mCap)` on valid `LineEquation` queries sent
to `check`. -/
theorem queryBounds_verifierWithLineCheck {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (qCap mCap : ℕ)
    (hc : ∀ q : LineEquation I,
      q.index = inst.index → q.layer < (circuit inst.index).depth → q.modulus = inst.modulus →
      q.point.length = (circuit inst.index).width (q.layer + 1) →
      q.left.length ≤ (circuit inst.index).width q.layer →
      q.right.length ≤ (circuit inst.index).width q.layer →
      (∀ v ∈ q.point, v < inst.modulus) → (∀ v ∈ q.left, v < inst.modulus) →
      (∀ v ∈ q.right, v < inst.modulus) →
      q.claim < inst.modulus → q.atZero < inst.modulus → q.atOne < inst.modulus →
      (check q).IsQueryBounded qCap ∧ (check q).QueriesSatisfy fun req => req.2.length ≤ mCap) :
    (verifierWithLineCheck circuit check inst).IsQueryBounded
        (1 + ∑ i ∈ Finset.range (circuit inst.index).depth,
          (4 * (circuit inst.index).width i + 2 + qCap)) ∧
      (verifierWithLineCheck circuit check inst).QueriesSatisfy fun req =>
        req.2.length ≤ max mCap (max 1 ((circuit inst.index).width (circuit inst.index).depth) *
          (2 * (encNat inst.modulus).length + 1)) := by
  by_cases hmin : minModulus (circuit inst.index) ≤ inst.modulus
  · have hp : 0 < inst.modulus := by grind
    set cw := coinBits inst.modulus (challengeCount (circuit inst.index))
    obtain ⟨hq₁_cnt, hq₁_msg, hvalid⟩ := outputPrefix_valid_and_queryBounds circuit inst hp cw mCap
    have hit (init : LayerState) (hi : init ∈ OracleComp.support
        (outputPrefix (circuit inst.index) inst.modulus cw inst.claimedOutput)) :=
      iterate_layerExecWith_queryBounds circuit check inst hp cw qCap mCap hc
        (circuit inst.index).depth le_rfl init (hvalid init hi)
    rw [verifierWithLineCheck_of_le_minModulus circuit check hmin]
    refine ⟨OracleComp.IsCostBounded.bind_on_support hq₁_cnt fun init hi =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr <| by
          simpa only [Nat.sub_self, Nat.Ico_zero_eq_range] using (hit init hi).1,
      OracleComp.IsCostBounded.bind_on_support (m := 0) hq₁_msg fun init hi =>
        (OracleComp.queriesSatisfy_map_iff _ _).mpr ((hit init hi).2.1.mono fun _ h =>
          h.trans (max_le_max_left mCap (by
            have := le_max_left 1 ((circuit inst.index).width (circuit inst.index).depth)
            nlinarith)))⟩
  · rw [verifierWithLineCheck_of_lt_minModulus circuit check (not_le.mp hmin)]
    exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.QueriesSatisfy.pure _⟩

/-! ### History-function prover transcript bounds -/

private noncomputable def historyHandler
    (reply : List (List Bool × List Bool) → List Bool → List Bool)
    (q : Unit × List Bool) (hist : List (List Bool × List Bool)) :
    PMF (List Bool × List (List Bool × List Bool)) :=
  PMF.pure (reply hist q.2, hist ++ [(q.2, reply hist q.2)])

private theorem support_runWith_historyReply_append {α : Type}
    (reply : List (List Bool × List Bool) → List Bool → List Bool)
    (comp : FunctionOracleComp Unit α) (h : List (List Bool × List Bool)) :
    ∀ out ∈ (ProbOracleComp.runWith (historyHandler reply) comp h).support,
      h <+: out.2 ∧
      ∀ k (hk : k < out.2.length), h.length ≤ k →
        (out.2[k]).2 = reply (out.2.take k) (out.2[k]).1 := by
  induction comp generalizing h with
  | pure a =>
    intro out hout
    simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
      PMF.mem_support_pure_iff] at hout
    subst hout
    exact ⟨List.prefix_rfl, fun k hk hge => absurd hk (Nat.not_lt_of_ge hge)⟩
  | liftBind q next ih =>
    rcases q with n | ⟨⟨⟩, m⟩
    · intro out hout
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, PMF.bind_map, Function.comp_def] at hout
      supp_cases hout with ⟨x, -, hout⟩
      exact ih x h out hout
    · intro out hout
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, historyHandler, PMF.pure_bind] at hout
      obtain ⟨hpre, hrep⟩ := ih (reply h m) (h ++ [(m, reply h m)]) out hout
      refine ⟨(List.prefix_append h _).trans hpre, fun k hk hge => ?_⟩
      by_cases hlt : h.length < k
      · exact hrep k hk (by simp [Nat.succ_le_of_lt hlt])
      · obtain rfl : k = h.length := by omega
        obtain ⟨suf, hsuf⟩ := hpre
        simp [← hsuf]

private theorem historyReply_measure_le {α : Type}
    {cost : ℕ ⊕ (Unit × List Bool) → ℕ} {bound : ℕ}
    {comp : FunctionOracleComp Unit α}
    (hcb : comp.IsCostBounded cost bound)
    (reply : List (List Bool × List Bool) → List Bool → List Bool)
    (measure : List (List Bool × List Bool) → ℕ) (h0 : measure [] = 0)
    (hstep : ∀ (q : Unit × List Bool) (s : List (List Bool × List Bool)),
      measure (s ++ [(q.2, reply s q.2)]) ≤ measure s + cost (Sum.inr q))
    {out : α × List (List Bool × List Bool)}
    (hout : out ∈ (ProbOracleComp.runWith (historyHandler reply) comp []).support) :
    measure out.2 ≤ bound := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hout
  simpa only [h0, Nat.zero_add] using hcb.measure_le _ measure (fun q s res s' hmem => by
    cases q with
    | inl n =>
      simp only [OracleComp.sumHandler, StateT.lift, bind_pure_comp, PMF.monad_map_eq_map,
        PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, _, _, rfl⟩ := hmem
      exact Nat.le_add_right _ _
    | inr q =>
      simp only [OracleComp.sumHandler, historyHandler, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hstep q s) hout

/-- Every execution of `verifierWithLineCheck` (with a deterministic line checker) against a
history-function prover produces a transcript of length at most
`1 + ∑ i ∈ Finset.range C.depth, (4 * C.width i + 2)` whose verifier messages have length at most
`max 1 (C.width C.depth) * (2 * (encNat p).length + 1)` and whose replies match `reply` on every
prefix. -/
theorem support_runWith_verifierWithLineCheck_historyReply {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → Bool)
    (inst : Instance I) (reply : List (List Bool × List Bool) → List Bool → List Bool)
    {out : Bool × List (List Bool × List Bool)}
    (hout : out ∈ (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) (hist : List (List Bool × List Bool)) =>
          PMF.pure (reply hist q.2, hist ++ [(q.2, reply hist q.2)]))
        (verifierWithLineCheck circuit (fun q => pure (check q)) inst) []).support) :
    out.2.length ≤ 1 + ∑ i ∈ Finset.range (circuit inst.index).depth,
      (4 * (circuit inst.index).width i + 2) ∧
    (∀ e ∈ out.2,
      e.1.length ≤ max 1 ((circuit inst.index).width (circuit inst.index).depth) *
        (2 * (encNat inst.modulus).length + 1)) ∧
    (∀ k (hk : k < out.2.length), (out.2[k]).2 = reply (out.2.take k) (out.2[k]).1) := by
  have hqb := queryBounds_verifierWithLineCheck circuit (fun q => pure (check q)) inst 0 0
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨.pure _ 0, OracleComp.QueriesSatisfy.pure _⟩
  simp only [Nat.add_zero, Nat.zero_le, sup_of_le_right] at hqb
  refine ⟨historyReply_measure_le hqb.1 reply List.length rfl (fun _ _ => by simp) hout,
    fun e he => ?_,
    fun k hk => (support_runWith_historyReply_append reply _ [] out hout).2 k hk (Nat.zero_le _)⟩
  set B := max 1 ((circuit inst.index).width (circuit inst.index).depth) *
    (2 * (encNat inst.modulus).length + 1)
  let badCount (s : List (List Bool × List Bool)) : ℕ := s.countP fun x => decide (B < x.1.length)
  have hzero : badCount out.2 ≤ 0 := historyReply_measure_le hqb.2 reply badCount rfl
    (fun q s => by
      dsimp only [badCount]
      rw [List.countP_append, List.countP_cons, List.countP_nil, Sum.elim_inr]
      by_cases hlen : q.2.length ≤ B
      · simp [hlen, Nat.not_lt.mpr hlen]
      · simp [hlen, Nat.lt_of_not_le hlen]) hout
  by_contra hbad
  exact absurd (List.countP_pos_iff.mpr ⟨e, he, decide_eq_true (Nat.lt_of_not_le hbad)⟩)
    (Nat.not_lt.mpr hzero)

end Cslib.Interactive.GKR
