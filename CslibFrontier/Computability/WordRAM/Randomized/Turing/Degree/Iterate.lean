/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree.FiniteCfg
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Clocked `iterateWhile` loop realization of `runRandSim`

Builds the clocked `MultiTapePTM.iterateWhile` loop that realizes `runRandSim` from plain
`ComputableInDegree` certificates for the step bit-length and one-step loop-word transition,
normalizing them privately via `Combinators.TidyNormalForm` and composing with
`Turing.MultiTapePTM.tidySampleList`.

## Main definitions

* `Cslib.WordRAM.nextLoopWord`: deterministic one-step encoded loop-state transition, returning
  the empty word when `remaining = 0` to signal loop termination.

## Main results

* `Cslib.WordRAM.runRandSim_loop_computesInTimeOn`: uniformly clocked fair-coin
  `ComputesInTimeOn` realization of `runRandSim` from step bit-length and one-step transition
  degree certificates.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Turing.MultiTapePTM Cslib.GenericRAM Cslib.Probability

variable {B : Basis} {r : ℕ}

/-- Encoded next loop state after consuming sampled coin bits `q.2`, or `[]` when `remaining = 0`
to terminate `iterateWhile`. -/
@[expose] noncomputable def nextLoopWord (p : Program B r) (q : LoopState B r × List Bool) :
    List Bool :=
  if decide (q.1.remaining = 0) then []
  else loopStateEnc B r ⟨q.1.remaining - 1, q.1.width, q.1.prec,
    stepNextCfg q.1.width p q.1.cfg q.2⟩

private noncomputable def wordStep (p : Program B r) (word : List Bool) :
    ProbOracleComp (fun _ : Empty × List Bool => List Bool) (List Bool) :=
  letI := Classical.propDecidable
  if h : ∃ s : LoopState B r, word = loopStateEnc B r s then
    let s := Classical.choose h
    if s.remaining = 0 then pure []
    else ProbOracleComp.sample
      ((fun bits => loopStateEnc B r
        ⟨s.remaining - 1, s.width, s.prec, stepNextCfg s.width p s.cfg bits⟩) <$>
        BitString.sampleList (stepBitLen s.width s.prec p s.cfg))
  else pure []

private theorem wordStep_of_enc (p : Program B r) (s : LoopState B r) :
    wordStep p (loopStateEnc B r s) =
      if s.remaining = 0 then pure []
      else ProbOracleComp.sample
        ((fun bits => loopStateEnc B r
          ⟨s.remaining - 1, s.width, s.prec, stepNextCfg s.width p s.cfg bits⟩) <$>
          BitString.sampleList (stepBitLen s.width s.prec p s.cfg)) := by
  have hex : ∃ s' : LoopState B r, loopStateEnc B r s = loopStateEnc B r s' := ⟨s, rfl⟩
  have heq : Classical.choose hex = s :=
    (loopStateEnc B r).injective (Classical.choose_spec hex).symm
  simp only [wordStep, hex, dite_true, heq]

private theorem stepBitLen_le (w prec : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) :
    stepBitLen w prec p cfg ≤ w + prec := by
  cases cfg with
  | faulted | halted _ _ => simp [stepBitLen]
  | running fs =>
    rw [stepBitLen, randDispatchAt_zero_eq]
    rcases randAt p fs.pc with _ | ⟨_, src⟩
    · simp
    · by_cases hfit : Fits w (fs.regs src)
      · have := Nat.size_le.mpr (fits_iff.mp hfit)
        simp only [hfit, ↓reduceIte]
        omega
      · simp [hfit]

private theorem loopStepBitLen_le {w prec : ℕ} (p : Program B r) (s : LoopState B r)
    (hsWP : s.width = w ∧ s.prec = prec) :
    (if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg) ≤ w + prec := by
  by_cases hc : s.remaining = 0
  · simp [hc]
  · simpa [hc, hsWP.1, hsWP.2] using stepBitLen_le w prec p s.cfg

private def loopInvariant (w prec T L E : ℕ) (n : ℕ) (word : List Bool) : Prop :=
  ∃ cfg : FiniteRandCfg B r,
    word = loopStateEnc B r ⟨T - n, w, prec, cfg⟩ ∧ cfg.BoundedIn w L (E + n)

private theorem loopStep_sample_hmSample {kLen : ℕ} {SLen : Type}
    {tmLen : Turing.MultiTapeTM kLen Bool SLen} {cLen D : ℕ} (hD : 3 ≤ D)
    {w prec L b : ℕ} (hbLe : b ≤ w + prec)
    {s : LoopState B r} (hlLen : (loopStateEnc B r s).length ≤ L)
    (hLen : tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s) (encUnary b)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)) :
    (tidySampleList.tidyComp (ofDeterministic tmLen) true).ComputesTidily
      (loopStateEnc B r s) ((5 * cLen + 21) * (L + w + prec + 1) ^ D)
      (pure (encUnary b) >>= fun _ => ProbOracleComp.sample (BitString.sampleList b)) := by
  let X := L + w + prec + 1
  have hXpos : 1 ≤ X := by omega
  have hXp2 : (L + 1) ^ 2 ≤ X ^ D :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hXpos (by omega))
  have hmLen : (ofDeterministic tmLen).ComputesTidily (loopStateEnc B r s)
      (cLen * X ^ D) (pure (encUnary b)) :=
    (ComputesTidily.of_deterministic (Operation := Empty) hLen).mono
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) 2).trans hXp2))
  refine (hmLen.comp true (t₂ := 2 * (w + prec) + 12) (fun _ _ _ _ _ hw => by
    supp_cases hw [ProbOracleComp.runWith_pure]
    simpa only [encUnary_apply, List.length_replicate] using
      (tidySampleList_computesTidily (List.replicate b true)).mono (by
        simp only [List.length_replicate]
        omega))).mono ?_
  have hxd : X ≤ X ^ D := Nat.le_self_pow (by omega) X
  dsimp only [X] at hxd ⊢
  nlinarith

private theorem loopStep_sample_phase {kF kLen : ℕ} {SF SLen : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {cF cLen D : ℕ} (hD : 3 ≤ D) {p : Program B r}
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg))
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2))
    {w prec L : ℕ} (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L)
    (hsWP : s.width = w ∧ s.prec = prec) :
    let b := if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg
    (appendPTM (ofDeterministic tmF)
      (tidySampleList.tidyComp (ofDeterministic tmLen) true)).ComputesTidily
      (loopStateEnc B r s) ((cF + 5 * cLen + 21) * (L + w + prec + 1) ^ D)
      (ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b)) := by
  intro b
  let X := L + w + prec + 1
  have hXp1 : L + 1 ≤ X ^ D := (Nat.le_self_pow (by omega : D ≠ 0) X).trans' (by omega)
  have hmF : (ofDeterministic tmF).ComputesTidily (loopStateEnc B r s) (cF * X ^ D)
      (pure (delimit (loopStateEnc B r s))) :=
    (ComputesTidily.of_deterministic (Operation := Empty) (hF (loopStateEnc B r s))).mono
      (Nat.mul_le_mul_left _ (hXp1.trans' (by omega)))
  have hmSample := loopStep_sample_hmSample hD (loopStepBitLen_le p s hsWP) hsL (hLen s)
  have hmApp := hmF.append
    (prog₂ := fun _ => pure (encUnary b) >>= fun _ =>
      ProbOracleComp.sample (BitString.sampleList b))
    (fun _ _ _ _ _ hw => by
      supp_cases hw [ProbOracleComp.runWith_pure]
      exact hmSample)
  have hprog : (pure (delimit (loopStateEnc B r s)) >>= fun w₁ =>
      (fun w₂ => w₁ ++ w₂) <$> (pure (encUnary b) >>= fun _ =>
        ProbOracleComp.sample (BitString.sampleList b))) =
      (ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b) :
          ProbOracleComp (fun _ : Empty × List Bool => List Bool) (List Bool)) := by
    simp [ProbOracleComp.sample_map]
  rw [hprog] at hmApp
  refine hmApp.mono ?_
  change cF * X ^ D + (5 * cLen + 21) * X ^ D ≤ (cF + 5 * cLen + 21) * X ^ D
  exact (add_mul cF (5 * cLen + 21) (X ^ D)).ge

private theorem loopStep_round_mem_le {w prec L b : ℕ} (s : LoopState B r)
    (hsL : (loopStateEnc B r s).length ≤ L) (hbLe : b ≤ w + prec)
    {OracleState : Type} {st st' : OracleState} {word : List Bool}
    {oracle : Empty × List Bool → StateT OracleState PMF (List Bool)}
    (ha : (word, st') ∈ ((ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits)
      <$> BitString.sampleList b)).runWith oracle st).support) :
    (encBits word).length ≤ 2 * L + w + prec + 1 := by
  supp_cases ha [ProbOracleComp.runWith_sample] with ⟨_, ⟨bits, hbits, rfl⟩, rfl, _⟩
  rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hbits
  enc_len

private theorem loopStep_round_next_tidy {kNext : ℕ} {SNext : Type}
    {tmNext : Turing.MultiTapeTM kNext Bool SNext} {cNext D w prec L b : ℕ} {p : Program B r}
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord p q)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L) (hbLe : b ≤ w + prec)
    {OracleState : Type} {st st' : OracleState} {word : List Bool}
    {oracle : Empty × List Bool → StateT OracleState PMF (List Bool)}
    (ha : (word, st') ∈ ((ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits)
      <$> BitString.sampleList b)).runWith oracle st).support) :
    (ofDeterministic (Oracle := Empty) tmNext).ComputesTidily (encBits word)
      (cNext * 2 ^ D * (L + w + prec + 1) ^ D)
      (pure (nextLoopWord p (s, word.drop (delimit (loopStateEnc B r s)).length))) := by
  supp_cases ha [ProbOracleComp.runWith_sample] with ⟨w1, ⟨bits, hbits, hbeq⟩, hw1_eq, _⟩
  rw [hw1_eq] at hbeq
  rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hbits
  have hword : encBits word = encProd (loopStateEnc B r) encBits (s, bits) := by
    rw [encBits_apply, ← hbeq]
    rfl
  have hwl :
      (encProd (loopStateEnc B r) encBits (s, bits)).length + 1 ≤ 2 * (L + w + prec + 1) := by
    enc_len
  rw [hword, ← hbeq, List.drop_left]
  refine (ComputesTidily.of_deterministic (Operation := Empty) (hNext (s, bits))).mono ?_
  have hp := (Nat.pow_le_pow_left hwl D).trans_eq (mul_pow _ _ D)
  simpa only [mul_assoc] using Nat.mul_le_mul_left cNext hp

private theorem loopStep_round {kF kLen kNext : ℕ} {SF SLen SNext : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {tmNext : Turing.MultiTapeTM kNext Bool SNext} {cF cLen cNext : ℕ} {D : ℕ} (hD : 3 ≤ D)
    {p : Program B r}
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg))
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2)
      (cLen * ((loopStateEnc B r s).length + 1) ^ 2))
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord p q)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cNext * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    {w prec L : ℕ} (s : LoopState B r) (hsL : (loopStateEnc B r s).length ≤ L)
    (hsWP : s.width = w ∧ s.prec = prec) :
    let stepM := (ofDeterministic tmNext).tidyComp
      (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
    stepM.ComputesTidily (loopStateEnc B r s)
      ((cF + 5 * cLen + 21 + cNext * 2 ^ D + 17) * (L + w + prec + 1) ^ D)
      (wordStep p (loopStateEnc B r s)) := by
  intro stepM
  let X := L + w + prec + 1
  have hXpos : 1 ≤ X := by omega
  let b := if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg
  have hbLe : b ≤ w + prec := loopStepBitLen_le p s hsWP
  have hmApp : ((ofDeterministic tmF).appendPTM
      (tidySampleList.tidyComp (ofDeterministic tmLen) true)).ComputesTidily
      (loopStateEnc B r s) ((cF + 5 * cLen + 21) * (L + w + prec + 1) ^ D)
      (encBits <$> ProbOracleComp.sample ((fun bits => delimit (loopStateEnc B r s) ++ bits) <$>
        BitString.sampleList b)) := by
    have henc : (⇑encBits : List Bool → List Bool) = id := funext encBits_apply
    rw [henc, id_map]
    exact loopStep_sample_phase hD hF hLen s hsL hsWP
  have hcomp := hmApp.comp_encoded_of_le (tm₂ := ofDeterministic tmNext) (encode := encBits)
    (t₂ := cNext * 2 ^ D * X ^ D) (l := 2 * L + w + prec + 1)
    (prog₂ := fun word =>
      pure (nextLoopWord p (s, word.drop (delimit (loopStateEnc B r s)).length))) true
    (fun _ _ _ _ _ ha => loopStep_round_mem_le s hsL hbLe ha)
    (fun _ _ _ _ _ ha => loopStep_round_next_tidy hNext s hsL hbLe ha)
  have hmNext : stepM.ComputesTidily (loopStateEnc B r s)
      ((cF + 5 * cLen + 21 + cNext * 2 ^ D + 17) * X ^ D)
      ((ProbOracleComp.sample (BitString.sampleList b)) >>= fun bits =>
        pure (nextLoopWord p (s, bits))) := by
    have hstep : stepM.ComputesTidily (loopStateEnc B r s)
        (((cF + 5 * cLen + 21) * X ^ D + cNext * 2 ^ D * X ^ D) +
          4 * (2 * L + w + prec + 1) + 9)
        ((ProbOracleComp.sample (BitString.sampleList b)) >>= fun bits =>
          pure (nextLoopWord p (s, bits))) := by
      dsimp only [X] at hcomp ⊢
      simpa only [map_eq_pure_bind, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
        bind_assoc, pure_bind, Function.comp_apply, List.drop_left] using hcomp
    refine hstep.mono ?_
    have hxd := Nat.le_self_pow (by omega : D ≠ 0) X
    dsimp only [X] at hxd ⊢
    nlinarith
  rw [wordStep_of_enc]
  by_cases hc : s.remaining = 0
  · simpa [b, hc, nextLoopWord, BitString.sampleList] using hmNext
  · rw [ite_eq_right (fun h => absurd h hc), ProbOracleComp.sample_map, map_eq_pure_bind]
    simpa only [b, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, nextLoopWord] using hmNext

private theorem iterate_wordStep_eq (w prec : ℕ) (p : Program B r) :
    ∀ (T : ℕ) (cfg : FiniteRandCfg B r),
      OracleComp.iterate T (wordStep p) (loopStateEnc B r ⟨T, w, prec, cfg⟩) =
        ProbOracleComp.sample ((fun cfg' => loopStateEnc B r ⟨0, w, prec, cfg'⟩) <$>
          runRandSim w prec p T cfg)
  | 0, cfg => by simp [runRandSim]
  | T + 1, cfg => by
    rw [OracleComp.iterate_succ_bind, wordStep_of_enc]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, ProbOracleComp.sample_map]
    simp only [runRandSim, OracleComp.iterate_succ_bind, stepRandSim_eq_map_sampleList,
      map_eq_pure_bind, ProbOracleComp.sample_bind, bind_assoc, pure_bind]
    exact congrArg (ProbOracleComp.sample (BitString.sampleList _) >>= ·)
      (funext fun bits => by
        have ih := iterate_wordStep_eq w prec p T (stepNextCfg w p cfg bits)
        unfold runRandSim at ih
        simpa [nextLoopWord] using ih)

private theorem loopInvariant_step {w prec T E n : ℕ} (p : Program B r) (hn : n < T)
    {word w' : List Bool}
    (hinv : loopInvariant (B := B) (r := r) w prec T (labelBound p.toGeneric) E n word)
    {OracleState : Type} {st st' : OracleState}
    {oracle : Empty × List Bool → StateT OracleState PMF (List Bool)}
    (hw' : (w', st') ∈ ((wordStep p word).runWith oracle st).support) :
    loopInvariant (B := B) (r := r) w prec T (labelBound p.toGeneric) E (n + 1) w' ∧ w' ≠ [] := by
  rcases hinv with ⟨cfg, rfl, hcfg⟩
  rw [wordStep_of_enc] at hw'
  have hne : T - n ≠ 0 := by omega
  supp_cases hw' [hne, ProbOracleComp.runWith_sample] with ⟨_, ⟨bits, hbits, hbeq⟩, rfl, _⟩
  rw [ProbComp.support_eval] at hbits
  have hsub : T - n - 1 = T - (n + 1) := by omega
  have hmem : stepNextCfg w p cfg bits ∈ (stepRandSim w prec p cfg).support := by
    rw [stepRandSim_eq_map_sampleList]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨bits, hbits, rfl⟩
  refine ⟨⟨stepNextCfg w p cfg bits, by rw [← hbeq, hsub], ?_⟩, ?_⟩
  · simpa only [Nat.add_assoc] using stepRandSim_boundedIn hcfg hmem
  · intro heq
    rw [heq] at hbeq
    have hlen := congrArg List.length hbeq
    enc_len [loopStateEnc_apply, loopStateEncFields] at hlen

private theorem runRandSim_iterate_aux {kF kLen kNext : ℕ} {SF SLen SNext : Type}
    {tmF : Turing.MultiTapeTM kF Bool SF} {tmLen : Turing.MultiTapeTM kLen Bool SLen}
    {tmNext : Turing.MultiTapeTM kNext Bool SNext} {cF cL cN D : ℕ} (hD : 3 ≤ D) (p : Program B r)
    (hF : ∀ x : List Bool, tmF.ComputesTidilyInTimeAndSpace x (delimit x)
      (cF * (x.length + 1)) (cF * (x.length + 1)))
    (hLen : ∀ s : LoopState B r, tmLen.ComputesTidilyInTimeAndSpace (loopStateEnc B r s)
      (encUnary (if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg))
      (cL * ((loopStateEnc B r s).length + 1) ^ 2)
      (cL * ((loopStateEnc B r s).length + 1) ^ 2))
    (hNext : ∀ q : LoopState B r × List Bool,
      tmNext.ComputesTidilyInTimeAndSpace (encProd (loopStateEnc B r) encBits q)
        (nextLoopWord p q)
        (cN * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D)
        (cN * ((encProd (loopStateEnc B r) encBits q).length + 1) ^ D))
    {w prec T E : ℕ} {cfg₀ : FiniteRandCfg B r}
    (hcfg₀ : cfg₀.BoundedIn w (labelBound p.toGeneric) E) :
    let stepM := (ofDeterministic tmNext).tidyComp
      (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
    (stepM.iterateWhile true).ComputesTidily (loopStateEnc B r ⟨T, w, prec, cfg₀⟩)
      (((cF + 5 * cL + 21 + cN * 2 ^ D + 17) + 40) * (T + 1) *
        (loopBound r (labelBound p.toGeneric) w prec E T + w + prec + 1) ^ D)
      (ProbOracleComp.sample ((fun cfg => loopStateEnc B r ⟨0, w, prec, cfg⟩) <$>
        runRandSim w prec p T cfg₀)) := by
  intro stepM
  let L := loopBound r (labelBound p.toGeneric) w prec E T
  let X := L + w + prec + 1
  let tRound := (cF + 5 * cL + 21 + cN * 2 ^ D + 17) * X ^ D
  have hL : ∀ n ≤ T, ∀ word, loopInvariant (B := B) (r := r) w prec T
      (labelBound p.toGeneric) E n word → word.length ≤ L := by
    intro n hn word hinv
    rcases hinv with ⟨cfg, rfl, hcfg⟩
    exact length_loopStateEnc_le_add (Nat.sub_le T n) hn hcfg
  have hit := ComputesTidily.iterateWhile (tm := stepM) true
    (r := T) (t := tRound) (L := L)
    (w₀ := loopStateEnc B r ⟨T, w, prec, cfg₀⟩) (step := wordStep p)
    (loopInvariant w prec T (labelBound p.toGeneric) E)
    ⟨cfg₀, rfl, by simpa using hcfg₀⟩
    (fun n hn _ hinv => by
      rcases hinv with ⟨cfg, rfl, hcfg⟩
      exact loopStep_round hD hF hLen hNext ⟨T - n, w, prec, cfg⟩
        (hL n hn.le _ ⟨cfg, rfl, hcfg⟩) ⟨rfl, rfl⟩)
    (fun _ hn _ hinv _ _ _ _ _ hw' => loopInvariant_step p hn hinv hw')
    (fun _ hinv => by
      rcases hinv with ⟨cfg, rfl, hcfg⟩
      have h0 : wordStep p (loopStateEnc B r ⟨T - T, w, prec, cfg⟩) = pure [] := by
        rw [Nat.sub_self, wordStep_of_enc]
        simp
      rw [← h0]
      exact loopStep_round hD hF hLen hNext ⟨T - T, w, prec, cfg⟩
        (hL T le_rfl _ ⟨cfg, rfl, hcfg⟩) ⟨rfl, rfl⟩)
    hL
  have hit' : (stepM.iterateWhile true).ComputesTidily
      (loopStateEnc B r ⟨T, w, prec, cfg₀⟩) ((T + 1) * (tRound + 10 * L + 23) + 8 * L + 17)
      (ProbOracleComp.sample ((fun cfg => loopStateEnc B r ⟨0, w, prec, cfg⟩) <$>
        runRandSim w prec p T cfg₀)) := by
    simpa only [← iterate_wordStep_eq] using hit
  refine hit'.mono ?_
  have hLX : L + 1 ≤ X ^ D := (Nat.le_self_pow (by omega : D ≠ 0) X).trans' (by omega)
  have h1 : 10 * L + 23 ≤ 23 * X ^ D := by nlinarith
  have h2 : 8 * L + 17 ≤ 17 * (T + 1) * X ^ D := by nlinarith [Nat.le_add_left 1 T]
  dsimp only [tRound, X, L] at h1 h2 ⊢
  nlinarith

/-- Uniformly clocked `T`-step fair-coin `ComputesInTimeOn` realization of `runRandSim` on
bounded `LoopState` values from step bit-length and one-step transition degree certificates. -/
theorem runRandSim_loop_computesInTimeOn {D e : ℕ} (hD : 3 ≤ D) (p : Program B r)
    (hLen : ComputableInDegree
      (fun s : LoopState B r =>
        if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg)
      (loopStateEnc B r) encUnary 2 1)
    (hNext : ComputableInDegree (fun q : LoopState B r × List Bool => nextLoopWord p q)
      (encProd (loopStateEnc B r) encBits) encBits D e) :
    ∃ C : ℕ, ComputesInTimeOn
      ((Function.Embedding.subtype fun s : LoopState B r =>
          s.cfg.BoundedIn s.width (labelBound p.toGeneric) s.cfg.entryCount).trans
        (loopStateEnc B r))
      (loopStateEnc B r)
      (fun s => C * (s.val.remaining + 1) *
        (loopBound r (labelBound p.toGeneric) s.val.width s.val.prec
          s.val.cfg.entryCount s.val.remaining + s.val.width + s.val.prec + 1) ^ D)
      (fun s => (fun cfg => ⟨0, s.val.width, s.val.prec, cfg⟩) <$>
        runRandSim s.val.width s.val.prec p s.val.remaining s.val.cfg) := by
  have mkTidy : ∀ {α β : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {f : α → β}
      {d e : ℕ}, ComputableInDegree f encIn encMid d e →
      ∃ c : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
        ∀ a, tm.ComputesTidilyInTimeAndSpace (encIn a) (encMid (f a))
          (c * ((encIn a).length + 1) ^ d) (c * ((encIn a).length + 1) ^ d) := by
    intro α β encIn encMid f d e ⟨⟨t, s, ⟨ct, ht⟩, ⟨cs, hs⟩, hcomp⟩, _⟩
    obtain ⟨c, k, State, hfin, tm, htm⟩ := hcomp.exists_computableTidilyInTimeAndSpace
    refine ⟨2 * ct + 3 * cs + c + c * (cs + 1), k, State, hfin, tm, fun a => ?_⟩
    have hN : 1 ≤ ((encIn a).length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    have hta := ht a
    have hsa := hs a
    exact (htm a).mono (by nlinarith) (by nlinarith)
  obtain ⟨cF, kF, SF, _, tmF, hF⟩ := mkTidy
    (ComputableInDegree.of_delimit (f := delimit) (encIn := encBits) (encMid := encBits)
      fun _ => rfl)
  obtain ⟨cLen, kLen, SLen, _, tmLen, htmLen⟩ := mkTidy hLen
  obtain ⟨cNext, kNext, SNext, _, tmNext, htmNext⟩ := mkTidy hNext
  let stepM := (ofDeterministic tmNext).tidyComp
    (appendPTM (ofDeterministic tmF) (tidySampleList.tidyComp (ofDeterministic tmLen) true)) true
  refine ⟨(cF + 5 * cLen + 21 + cNext * 2 ^ D + 17) + 40,
    _, _, inferInstance, stepM.iterateWhile true, fun ⟨⟨T, w, prec, cfg₀⟩, hcfg₀⟩ => ?_⟩
  have htidy := runRandSim_iterate_aux (prec := prec) (T := T) hD p
    (fun x => by simpa only [encBits_apply, pow_one] using hF x)
    htmLen (fun q => by simpa only [encBits_apply] using htmNext q) hcfg₀
  dsimp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
  refine ⟨?_, htidy.closed_halted⟩
  rw [← ProbComp.eval_map, Functor.map_map]
  exact htidy.eval_runClosed_sample.symm

end Cslib.WordRAM
