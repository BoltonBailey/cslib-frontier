/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkVerify
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Tactic.RealizePPT

/-!
# Simulation-Bank Samplers, Fork Context Builder, and Length Bounds for Word-Level LSAG

This internal module provides the pre-sampled ideal-signing bank sampler (`lsagSampleBank`,
`lsagIdealSignBankPMF`), fork-context builder (`lsagBuildForkContext`), two-pass forking wrapper
(`lsagTwoForkPasses`), and internal verification/argmax/real-input length bounds used by
`ForkExtractor`, `ForkWalk`, `ForkProg`, `ForkExtract`, `ForkReplay`, and `Unforgeability`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSampleBank`, `lsagIdealSignBankPMF`,
  `lsagBuildForkContext`, `lsagTwoForkPasses`: bank samplers, context builder, and two-pass
  forking runner.

## Main results

* `closeTo_lsagSampleBank_ideal`, `lsagIdealSignBank_eq_lsagSignIdeal`, `isPPTOn_lsagSampleBank`:
  closeness, ideal-signing equivalence, and strict-PPT certificate for `lsagSampleBank`.
* `lsagTotalVerifyLen_le_encForge`, `lsagTotalVerifyLen_le_encLinkOut`, `lsagArgmaxTag_lt`,
  `encWordLSAGPublicInput_real_length_le_of_ideal`: internal verification, argmax, and public-input
  length bounds.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF DecodablePrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

/-! ### Simulation bank samplers, context builder, and two-pass forking wrapper -/

/-- Sample one `WordLSAGSignBank` with `ringMax` scalar words and `ringMax` `m`-bit words. -/
@[expose] noncomputable def lsagSampleBank {F : DecodablePrimeOrderGroupFamily}
    (n : ℕ) (d : F.Desc) (m ringMax : ℕ) : ProbComp WordLSAGSignBank := do
  let sWords ← OracleComp.replicate ringMax
    ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)
  (fun cWords => (⟨sWords, cWords⟩ : WordLSAGSignBank)) <$>
    OracleComp.replicate ringMax (BitString.sampleList m)

/-- Ideal distribution matching `lsagSampleBank`, using uniform `ZMod (F.order d)` scalars. -/
@[expose] noncomputable def lsagIdealSignBankPMF (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) : PMF WordLSAGSignBank := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringMax
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax
  return ⟨List.ofFn fun i => (sVec i).val.bits, List.ofFn fun i => List.ofFn (cVec i)⟩

private theorem eval_replicate_sampleExp_words (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)) =
      PMF.map (fun v : Fin k → ZMod (F.order d) => List.ofFn fun i => (v i).val.bits)
        (PMF.iid ((F.sampleExp n d).eval.map (Nat.cast : ℕ → ZMod (F.order d))) k) := by
  rw [ProbComp.eval_replicate_iid, ProbComp.eval_map, PMF.iid_map, PMF.iid_map,
    PMF.map_comp, PMF.map_comp]
  congr 1 with v
  simp [ZMod.val_natCast]

/-- `lsagSampleBank` is within `ringMax / 2 ^ n` statistical distance of `lsagIdealSignBankPMF`. -/
theorem closeTo_lsagSampleBank_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m ringMax : ℕ) :
    CloseTo (F.lsagSampleBank n d m ringMax).eval (F.lsagIdealSignBankPMF d m ringMax)
      (((ringMax : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) := by
  have hsiid := ((F.closeTo_uniform_sampleExp n d).symm.iid ringMax).bind_left
    fun sVec : Fin ringMax → ZMod (F.order d) =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax).bind fun cVec =>
        PMF.pure (⟨List.ofFn fun i => (sVec i).val.bits,
          List.ofFn fun i => List.ofFn (cVec i)⟩ : WordLSAGSignBank)
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  simpa only [lsagSampleBank, lsagIdealSignBankPMF, ProbComp.eval_bind,
    eval_replicate_sampleExp_words, ProbComp.eval_map, ProbComp.eval_replicate_sampleList,
    pmf_norm, PMF.iid_uniformOfFintype, ← PMF.bind_pure_comp,
    List.map_ofFn, Function.comp_def] using hsiid

/-- Running `lsagIdealSignBankPMF` and erasing tags equals `lsagSignIdeal`. -/
theorem lsagIdealSignBank_unenc_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans)) := by
  unfold lsagIdealSignBankPMF lsagSignIdeal lsagSignIdealWithCoins
  simp only [pmf_norm]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (ZMod (F.order d))) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sVec => ?_)
  dsimp only [Function.comp_def]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (BitString m)) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cVec => ?_)
  have hsTake : (List.ofFn fun i : Fin ringMax => (sVec i).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits :=
    List.ext_getElem (by simp [hle]) fun i hi1 _ => by simp
  have hc0 : (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)).getD 0 [] =
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))).getD 0 [] := by
    simp [List.getD_eq_getElem?_getD, hpos, hpos.trans_le hle]
  have hent : F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ringMax => (sVec i).val.bits)
      (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)) =
      F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits)
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))) := by
    refine List.map_congr_left fun t ht => ?_
    have ht' : t < ring.length := List.mem_range.mp ht
    have hm : (t + 1) % ring.length < ring.length := Nat.mod_lt _ hpos
    simp [List.getD_eq_getElem?_getD, ht', hm, ht'.trans_le hle, hm.trans_le hle]
  have hsLen : (List.ofFn fun i : Fin ring.length =>
      (sVec (Fin.castLE hle i)).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits := by simp
  dsimp only [Function.comp_def]
  rw [lsagInsertForkTable_eraseTags, hsTake, hsLen, hc0, hent]

/-- Ideal bank sampling followed by encoded-signature and tag-erased fork-table insertion
reproduces `lsagSignIdeal`. -/
theorem lsagIdealSignBank_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (encWordLSAGSig ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    (F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans))).map
      (fun r => (encWordLSAGSig r.1, r.2)) := by
  have h := F.lsagIdealSignBank_unenc_eq_lsagSignIdeal d m ringMax hWord keyImage ring msg
    table hpos hle
  simpa only [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun r : WordLSAGSig × List (List Bool × List Bool) =>
      (encWordLSAGSig r.1, r.2)) h

/-- `lsagSampleBank` is uniform strict PPT on `(n, d, m, ringMax)`. -/
theorem isPPTOn_lsagSampleBank {F : DecodablePrimeOrderGroupFamily} :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      encWordLSAGSignBank (fun (n, d, m, ringMax) => F.lsagSampleBank n d m ringMax) := by
  realize_ppt [lsagSampleBank]

/-- Build a `WordLSAGForkContext` embedding the discrete-log challenge `uWord` at `iTarget`. -/
@[expose] def lsagBuildForkContext (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (uWord : List Bool)
    (beta iTarget maxVer kStarGuess qNextGuess : ℕ) (sks : List ℕ) :
    WordLSAGForkContext F :=
  let pkList₀ := sks.map fun s => F.smul (d, s, F.encode d (F.generator d))
  let pkList := if iTarget < sks.length then
      pkList₀.take iTarget ++ uWord :: pkList₀.drop (iTarget + 1)
    else pkList₀
  ⟨n, d, m, F.smul (d, beta, F.encode d (F.generator d)), pkList,
    beta, maxVer, kStarGuess, qNextGuess⟩

/-- Run two correlated native forking passes sharing `(ctx, tape, simBanks)` and splicing `answers'`
at `pass1.forkCode - 1`, returning the extracted discrete-log witness word. -/
@[expose] noncomputable def lsagTwoForkPasses (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (ctx : WordLSAGForkContext F) (tape : List Bool)
    (simBanks : List WordLSAGSignBank) (answers answers' : List (List Bool)) :
    ProbComp (List Bool) := do
  let pass1 ← F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers⟩⟩
  let answers2 := answers.take (pass1.forkCode - 1) ++ answers'.drop (pass1.forkCode - 1)
  (fun pass2 => F.lsagForkOutput ctx.desc pass1 pass2) <$>
    F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers2⟩⟩

/-! ### Verification, argmax, and real-input length bounds -/

/-- Total verification ring length of a singleton forgery list is bounded by its encoding length. -/
theorem lsagTotalVerifyLen_le_encForge (fg : WordLSAGForge) :
    lsagTotalVerifyLen [fg] ≤ (encWordLSAGForge fg).length := by
  have h1 : lsagTotalVerifyLen [fg] = fg.ring.length := by simp [lsagTotalVerifyLen]
  have h2 := length_le_length_encList encBits fg.ring
  have h3 : (encList encBits fg.ring).length ≤ (encWordLSAGForge fg).length := by
    rw [encWordLSAGForge_apply]
    exact length_le_encProd_left (encList encBits) (encProd encBits encWordLSAGSig)
      (fg.ring, fg.msg, fg.sig)
  exact h1 ▸ h2.trans h3

/-- Total verification ring length of a linkability output is bounded by its encoding length. -/
theorem lsagTotalVerifyLen_le_encLinkOut (out : WordLSAGLinkOut) :
    lsagTotalVerifyLen out.sigs ≤ (encWordLSAGLinkOut out).length := by
  have h1 : lsagTotalVerifyLen out.sigs ≤ (encList encWordLSAGForge out.sigs).length := by
    rw [lsagTotalVerifyLen_eq_sum]
    refine (List.sum_le_sum fun fg _ => ?_).trans
      (sum_length_le_length_encList encWordLSAGForge out.sigs)
    simpa [lsagTotalVerifyLen] using lsagTotalVerifyLen_le_encForge fg
  have h2 : (encList encWordLSAGForge out.sigs).length ≤ (encWordLSAGLinkOut out).length := by
    rw [encWordLSAGLinkOut_apply]
    exact length_le_encProd_right (encList (encProd encBits encBits)) (encList encWordLSAGForge)
      (out.corruptKeys, out.sigs)
  exact h1.trans h2

/-- `lsagArgmaxTag tags` is strictly less than `tags.length` whenever `tags` is nonempty. -/
theorem lsagArgmaxTag_lt {tags : List ℕ} (ht : 0 < tags.length) :
    lsagArgmaxTag tags < tags.length := by
  have hfold : ∀ (xs : List ℕ) (best : ℕ × ℕ),
      (∀ x ∈ xs, x < tags.length) → best.1 < tags.length →
      (xs.foldl (fun (best : ℕ × ℕ) (t : ℕ) =>
        let v := tags.getD t 0
        if best.2 < v then (t, v) else best) best).1 < tags.length := by
    intro xs
    induction xs with
    | nil => intro best _ hbest; exact hbest
    | cons x rest ih =>
      intro best hxs hbest
      refine ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) ?_
      dsimp only
      split_ifs
      · exact hxs x (List.mem_cons_self ..)
      · exact hbest
  exact hfold (List.range tags.length) (0, 0) (fun x hx => List.mem_range.mp hx) ht

/-- Any real-setup public input `(n, d, hWord, kp.map Prod.fst)` obeys any length bound `pubBound`
that holds uniformly over ideal group-element public inputs. -/
theorem encWordLSAGPublicInput_real_length_le_of_ideal
    (F : DecodablePrimeOrderGroupFamily) {n ringLen pubBound : ℕ} {d : F.Desc}
    (hlenIdeal : ∀ (beta : ZMod (F.order d)) (sks : Fin ringLen → ZMod (F.order d)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubBound)
    {hWord : List Bool} (hh : hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support)
    {kp : List (List Bool × List Bool)}
    (hkp : kp ∈ (ProbComp.eval (F.lsagKeysGen ringLen n d)).support) :
    (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubBound := by
  rw [lsagTagBaseGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hh
  obtain ⟨βRaw, _, hβeq⟩ := hh
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hβeq
  subst hβeq
  rw [F.smul_encode]
  have hmem := (ProbComp.mem_support_replicate_iff ringLen (F.schnorrSigKeyGen n d) kp).mp hkp
  have hlen := hmem.1
  have hex : ∀ i : Fin ringLen, ∃ α : ZMod (F.order d),
      (kp[i.val]'(by omega)).1 = F.encode d (α • F.generator d) := fun i => by
    have hi := hmem.2 (kp[i.val]'(by omega)) (List.getElem_mem (by omega))
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hi
    obtain ⟨α, _, hα⟩ := hi
    exact ⟨α, congrArg Prod.fst hα.symm⟩
  choose sks hsks using hex
  have hpkList : kp.map Prod.fst =
      List.ofFn fun i : Fin ringLen => F.encode d (sks i • F.generator d) :=
    List.ext_getElem (by simp [hlen]) fun i hi _ => by
      have hi' : i < ringLen := by simpa [hlen] using hi
      simpa [List.getElem_map, List.getElem_ofFn] using hsks ⟨i, hi'⟩
  rw [hpkList]
  exact hlenIdeal (βRaw : ZMod (F.order d)) sks

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
