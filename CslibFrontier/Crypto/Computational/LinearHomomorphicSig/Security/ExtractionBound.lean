/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Extraction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exact co-CDH game reindexing and factor-2 extraction probability bound

Bridges the collision-free real adaptive ROM game (`lhsCleanBody`) to the exact-sampling co-CDH
reduction game (`lhsCoCDHExactDesc`) with a factor-2 security loss:

1. **Exact co-CDH reindexing (`lhsCoCDHExactDesc_eq_reindexed`):** uses reversal invariance
   (`runWith_lhsSimRevExact_obs_eq`), uniform relabeling `bVec = ys - aVec * β` and
   `es = yMiss - cs * β`, and real-to-simulator coupling (`runWith_lhsNoColl_simRev`) to isolate
   the adversary's execution against `lhsNoCollOracle` from the simulator's hidden exponents
   `(aVec, simHT, cs)`.
2. **Tag completion bridge (`lhsCleanBody_eq_fillTags`):** expresses post-adversary evaluation
   `lhsRealEvalForgery` as sampling `yMiss` and evaluating `lhsIsForgery` on `lhsFillTagsMap`.
3. **Information-theoretic extraction (`succProbability_lhsClean_le_twice_coCdhExact`):** shows
   that conditioned on any winning forgery, at least one hidden uniform coordinate (`aVec i₀` for
   Type-2 or Type-1 with `data i₀ ≠ 0`, `cs j₀` for an unqueried Type-1 tag, or `cv` for a
   queried Type-1 tag) enters `A₁` or `A₂` with nonzero coefficient, yielding extraction success
   probability at least `1 - 1/q ≥ 1/2`.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.lhsCoCDHExactDesc`: exact-sampling co-CDH reduction game at
  fixed group description `desc`.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsClean_le_twice_coCdhExact`: Hop 3 bound
  showing that the clean adaptive ROM forgery probability is at most twice the success probability
  of `lhsCoCDHExactDesc`.

## Implementation notes

Intermediate conditioning triples `(aBase, simHT, cs)` / `(aVec, mk, cs)` and the outer
six-component outcome `(α, β, ys, forgery, state, yMiss)` are packaged as private named
structures (`LHSExtractCtx`, `LHSExtractHitCtx`, `LHSCleanOutcome`) rather than nested tuples,
eliminating positional `.2.1`/`.2.2` projections and `let`-bindings from all lemma statements.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Section 4.1 (`NCS_1`, Theorem 1).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Exact co-CDH game reindexing and tag-completion bridge -/

private def lhsResolveTagObs (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (hm : List Bool → ℕ → Option LHSHashWordEntry) (fid : List Bool) (j : ℕ)
    (cs es : List ℕ) : LHSResolvedTag :=
  match hm fid j with
  | none =>
    let cv := modOrder (P.G₀.order c.desc) (cs.getD j 0)
    let cg := modOrder (P.G₀.order c.desc) (es.getD j 0)
    ⟨cv, cg, lhsHashWordOfExps P c.desc c.v₀Word cv cg⟩
  | some e => ⟨e.coeffV, e.coeffG, e.elemWord⟩

private def lhsExtractFromObs (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (forgery : LHSWordForgery) (obs : LHSSimObsState)
    (cs es : List ℕ) : List Bool :=
  let m := tagDim c.secParam
  let resolved := (List.range m).map fun j =>
    lhsResolveTagObs P c obs.hashMap forgery.id j cs es
  let hWords := resolved.map LHSResolvedTag.elemWord
  if !(lhsVerifySim P c hWords forgery) || obs.collided then
    P.G₀.encode c.desc 0
  else
    let signedHits := obs.signedTable.filter fun e => decide (e.fid = forgery.id)
    let raw :=
      if signedHits.isEmpty then lhsExtractType1 P c resolved forgery
      else lhsExtractType2 P c (signedHits.headD ⟨[], [], []⟩) forgery
    P.elem₀OrZero c.desc raw

private theorem lhsResolveTag_eq_obs (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (ht : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) (cs es : List ℕ) :
    lhsResolveTag P c ht fid j cs es =
      lhsResolveTagObs P c (fun f k => (lhsLookupSimHash ht f k).head?) fid j cs es := by
  dsimp only [lhsResolveTag, lhsResolveTagObs]
  cases lhsLookupSimHash ht fid j <;> rfl

private theorem lhsExtractFromSim_eq_obs (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (out : LHSWordForgery × LHSSimState) (cs es : List ℕ) :
    lhsExtractFromSim P tagDim c out cs es =
      lhsExtractFromObs P tagDim c out.1 (lhsSimToObs out.2) cs es := by
  dsimp only [lhsExtractFromSim, lhsExtractFromObs, lhsSimToObs]
  have hres : ((List.range (tagDim c.secParam)).map fun j =>
      lhsResolveTag P c out.2.hashTable out.1.id j cs es) =
      (List.range (tagDim c.secParam)).map fun j =>
        lhsResolveTagObs P c (fun f k => (lhsLookupSimHash out.2.hashTable f k).head?)
          out.1.id j cs es :=
    List.map_congr_left fun j _ => lhsResolveTag_eq_obs P c out.2.hashTable out.1.id j cs es
  rw [hres]

private theorem lhsSimRevExactOracle_caller_indep (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d : ℕ)
    (α β : ZMod (P.G₀.order desc)) (aVec ys : Fin d → ZMod (P.G₀.order desc)) :
    lhsSimRevExactOracle P tagDim idLen (lhsReindexedCaller P n desc d α β ys aVec) =
      lhsSimRevExactOracle P tagDim idLen (lhsExactCaller P n desc d α β 0 ys) := by
  have hge1 := lhsReindexedCaller_gensEnc P n desc α β aVec ys
  have hge2 : (lhsExactCaller P n desc d α β 0 ys).gensEnc =
      List.ofFn fun i : Fin d => P.G₀.encode desc (ys i • P.G₀.generator desc) := by
    dsimp only [lhsExactCaller]
    exact List.ext_getElem (by simp) fun i hi _ => by simp
  have hgen : ∀ (a1 b1 a2 b2 : List ℕ) (g1 g2 : List (List Bool)), g1 = g2 →
      lhsSimRevExactOracle P tagDim idLen
        ⟨n, desc, P.G₀.encode desc (α • P.G₀.generator desc),
          P.G₁.encode desc (α • P.G₁.generator desc),
          P.G₀.encode desc (β • P.G₀.generator desc), a1, b1, g1⟩ =
      lhsSimRevExactOracle P tagDim idLen
        ⟨n, desc, P.G₀.encode desc (α • P.G₀.generator desc),
          P.G₁.encode desc (α • P.G₁.generator desc),
          P.G₀.encode desc (β • P.G₀.generator desc), a2, b2, g2⟩ := by
    rintro a1 b1 a2 b2 g _ rfl
    rfl
  exact hgen _ _ _ _ _ _ (hge1.trans hge2.symm)

/-- Exact-sampling co-CDH reduction game at fixed group description `desc`. -/
@[expose] noncomputable def lhsCoCDHExactDesc (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game :=
  let d := dataDim n
  let m := tagDim n
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
        (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun bVec =>
          let c := lhsExactCaller P n desc d α β aVec bVec
          let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
          (ProbOracleComp.runWith (lhsSimExactOracle P tagDim idLen c)
            (adversary n pkWord) ⟨[], [], [], false⟩).bind fun out =>
              (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun cs =>
                (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun es =>
                  decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
                    (List.ofFn fun j => (cs j).val)
                    (List.ofFn fun j => (es j).val))).getD 0 =
                    (α * β) • P.G₀.generator desc)

private noncomputable def lhsCoCDHExtractLeaf (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n d m : ℕ) (desc : P.G₀.Desc) (α β : ZMod (P.G₀.order desc))
    (ys aVec : Fin d → ZMod (P.G₀.order desc)) (out : LHSWordForgery × LHSSimState)
    (yMiss : Fin m → ZMod (P.G₀.order desc)) : Game :=
  (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun cs =>
    let c := lhsReindexedCaller P n desc d α β ys aVec
    let es := fun j => yMiss j - cs j * β
    decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
      (List.ofFn fun j => (cs j).val) (List.ofFn fun j => (es j).val))).getD 0 =
      (α * β) • P.G₀.generator desc)

private noncomputable def lhsCoCDHReindexed (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game :=
  let d := dataDim n
  let m := tagDim n
  let g₀ := P.G₀.generator desc
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun ys =>
        let gs := fun i => ys i • g₀
        let pk := lhsUniformPK P desc d gs α
        (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n) gs α)
          (adversary n (encLHSWordPublicKey P.G₀ pk)) (lhsRealInit P desc)).bind
          fun (fg, stR) =>
            (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
              (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
                (lhsRealRelate P desc d m gs α β stR).bind fun simSt =>
                  lhsCoCDHExtractLeaf P tagDim n d m desc α β ys aVec (fg, simSt) yMiss

private noncomputable def lhsCoCDHExactRevBody (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n d m : ℕ)
    (desc : P.G₀.Desc) (α β : ZMod (P.G₀.order desc))
    (aVec bVec : Fin d → ZMod (P.G₀.order desc)) : Game :=
  let c := lhsExactCaller P n desc d α β aVec bVec
  let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
  (ProbOracleComp.runWith (lhsSimRevExactOracle P tagDim idLen c)
    (adversary n pkWord) ⟨[], [], [], false⟩).bind fun out =>
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun cs =>
        (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun es =>
          decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
            (List.ofFn fun j => (cs j).val)
            (List.ofFn fun j => (es j).val))).getD 0 =
            (α * β) • P.G₀.generator desc)

private theorem lhsCoCDHExactDesc_eq_rev (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc =
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
          (PMF.uniformOfFintype (Fin (dataDim n) → ZMod (P.G₀.order desc))).bind fun aVec =>
            (PMF.uniformOfFintype (Fin (dataDim n) → ZMod (P.G₀.order desc))).bind fun bVec =>
              lhsCoCDHExactRevBody P tagDim idLen adversary n (dataDim n) (tagDim n)
                desc α β aVec bVec := by
  dsimp only [lhsCoCDHExactDesc, lhsCoCDHExactRevBody]
  peel_binds α β aVec bVec
  let c := lhsExactCaller P n desc (dataDim n) α β aVec bVec
  let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
  let g : LHSWordForgery × LHSSimObsState → Game := fun x =>
    (PMF.uniformOfFintype (Fin (tagDim n) → ZMod (P.G₀.order desc))).bind fun cs =>
      (PMF.uniformOfFintype (Fin (tagDim n) → ZMod (P.G₀.order desc))).map fun es =>
        decide ((P.decode₀ desc (lhsExtractFromObs P tagDim c x.1 x.2
          (List.ofFn fun j => (cs j).val) (List.ofFn fun j => (es j).val))).getD 0 =
          (α * β) • P.G₀.generator desc)
  have hmid := congrArg (fun ν => PMF.bind ν g)
    (runWith_lhsSimRevExact_obs_eq tagDim idLen c (adversary n pkWord)).symm
  simpa only [PMF.bind_map, Function.comp_def, g, lhsExtractFromSim_eq_obs] using hmid

private theorem lhsCoCDHExactDesc_inner_reindexed (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n d m : ℕ)
    (desc : P.G₀.Desc) (α β : ZMod (P.G₀.order desc))
    (aVec : Fin d → ZMod (P.G₀.order desc)) :
    ((PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun bVec =>
      lhsCoCDHExactRevBody P tagDim idLen adversary n d m desc α β aVec bVec) =
    (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun ys =>
      (ProbOracleComp.runWith (lhsSimRevExactOracle P tagDim idLen
          (lhsExactCaller P n desc d α β 0 ys))
        (adversary n (encLHSWordPublicKey P.G₀
          (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
        ⟨[], [], [], false⟩).bind fun out =>
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
            lhsCoCDHExtractLeaf P tagDim n d m desc α β ys aVec out yMiss := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  dsimp only [lhsCoCDHExactRevBody]
  symm
  relabel_uniform (fun ys : Fin d → ZMod (P.G₀.order desc) => fun i => ys i - aVec i * β) with ys
  symm
  have hpk : (⟨desc, (lhsReindexedCaller P n desc d α β ys aVec).gensEnc,
      (lhsReindexedCaller P n desc d α β ys aVec).u₁Word⟩ : LHSWordPublicKey P.G₀) =
      lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α := by
    rw [lhsReindexedCaller_gensEnc]
    rfl
  change (ProbOracleComp.runWith (lhsSimRevExactOracle P tagDim idLen
      (lhsReindexedCaller P n desc d α β ys aVec))
      (adversary n (encLHSWordPublicKey P.G₀
        ⟨desc, (lhsReindexedCaller P n desc d α β ys aVec).gensEnc,
          (lhsReindexedCaller P n desc d α β ys aVec).u₁Word⟩)) _).bind _ = _
  rw [hpk, lhsSimRevExactOracle_caller_indep]
  peel_binds out
  dsimp only [lhsCoCDHExtractLeaf]
  conv_rhs =>
    simp only [PMF.map]
    rw [PMF.bind_comm]
  peel_binds cs
  relabel_uniform (Equiv.addRight (fun j => cs j * β)) with es
  simp only [Function.comp_def, Equiv.coe_addRight, Pi.add_apply, add_sub_cancel_right]
  rfl

private theorem lhsCoCDHExactDesc_step_rel (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n d m : ℕ) (hm : tagDim n = m)
    (desc : P.G₀.Desc) (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (f : (Fin d → ZMod (P.G₀.order desc)) →
      LHSWordForgery × LHSSimState → (Fin m → ZMod (P.G₀.order desc)) → Game) :
    ((PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
      (ProbOracleComp.runWith (lhsSimRevExactOracle P tagDim idLen
          (lhsExactCaller P n desc d α β 0 ys))
        (adversary n (encLHSWordPublicKey P.G₀
          (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
        ⟨[], [], [], false⟩).bind fun out =>
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
            f aVec out yMiss) =
    (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n)
        (fun i => ys i • P.G₀.generator desc) α)
      (adversary n (encLHSWordPublicKey P.G₀
        (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
      (lhsRealInit P desc)).bind fun (fg, stR) =>
        (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
          (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
            (lhsRealRelate P desc d m (fun i => ys i • P.G₀.generator desc) α β stR).bind
              fun simSt => f aVec (fg, simSt) yMiss := by
  have hsimp : (fun i : Fin d => ys i - (0 : Fin d → ZMod (P.G₀.order desc)) i * β) = ys :=
    funext fun i => by simp
  have hspec : LHSCallerSpec P d m tagDim (lhsExactCaller P n desc d α β 0 ys) α β
      (fun i => ys i • P.G₀.generator desc) :=
    (congrArg (fun g => LHSCallerSpec P d m tagDim (lhsExactCaller P n desc d α β 0 g) α β
        (fun i => ys i • P.G₀.generator desc)) hsimp).mp
      (lhsReindexedCaller_spec P n desc tagDim hm α β 0 ys)
  have hrel := runWith_lhsNoColl_simRev idLen hspec
    (adversary n (encLHSWordPublicKey P.G₀
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
  have hrel' : (ProbOracleComp.runWith (lhsSimRevExactOracle P tagDim idLen
        (lhsExactCaller P n desc d α β 0 ys))
      (adversary n (encLHSWordPublicKey P.G₀
        (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
      ⟨[], [], [], false⟩) =
    (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n)
        (fun i => ys i • P.G₀.generator desc) α)
      (adversary n (encLHSWordPublicKey P.G₀
        (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
      (lhsRealInit P desc)).bind fun (a, st') =>
        (lhsRealRelate P desc d m (fun i => ys i • P.G₀.generator desc) α β st').map
          fun simSt => (a, simSt) := hrel.symm
  simp_rw [hrel']
  pmf_swap

private theorem lhsCoCDHExactDesc_eq_reindexed (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc =
      lhsCoCDHReindexed P dataDim tagDim idLen adversary n desc := by
  rw [lhsCoCDHExactDesc_eq_rev]
  dsimp only [lhsCoCDHReindexed]
  peel_binds α β
  simp_rw [lhsCoCDHExactDesc_inner_reindexed P tagDim idLen adversary n (dataDim n) (tagDim n)
    desc α β]
  rw [PMF.bind_comm]
  peel_binds ys
  exact lhsCoCDHExactDesc_step_rel P tagDim idLen adversary n (dataDim n) (tagDim n) rfl desc α β
    ys fun aVec out yMiss =>
      lhsCoCDHExtractLeaf P tagDim n (dataDim n) (tagDim n) desc α β ys aVec out yMiss

private theorem lhsFillTagsMap_cons_update (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fid : List Bool) (m j : ℕ) (hj : j < m) (js : List ℕ)
    (st : LHSRealState P desc) (hlu : lhsLookupRealHash st.hashTable fid j = none)
    (y : ZMod (P.G₀.order desc)) (yVec : Fin m → ZMod (P.G₀.order desc)) :
    lhsFillTagsMap P desc m
        (⟨fid, j, y • P.G₀.generator desc, true⟩ :: st.hashTable) fid js yVec =
      lhsFillTagsMap P desc m st.hashTable fid (j :: js) (Function.update yVec ⟨j, hj⟩ y) := by
  ext fid' j'
  dsimp only [lhsFillTagsMap, lhsLookupRealHash] at hlu ⊢
  rw [List.find?_cons]
  by_cases hp : fid' = fid ∧ j'.val = j
  · rcases hp with ⟨rfl, hj'⟩
    have hjeq : j' = ⟨j, hj⟩ := Fin.ext hj'
    subst hjeq
    simp [hlu]
  · have hb : (fid == fid' && j == j'.val) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact hp ⟨h.1.symm, h.2.symm⟩
    simp only [hb]
    cases hlu' : st.hashTable.find? fun e => e.fid == fid' && e.idx == j'.val with
    | some e => rfl
    | none =>
      by_cases hf : fid' = fid
      · simp only [hf, List.mem_cons, true_and]
        have hne' : j'.val ≠ j := fun hje => hp ⟨hf, hje⟩
        simp [hne', Function.update_of_ne (fun h : j' = ⟨j, hj⟩ => hne' (congrArg Fin.val h))]
      · simp [hf]

private theorem lhsRealFillTags_map_tagMap_cons_none (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fid : List Bool) (m j : ℕ) (hj : j < m) (js : List ℕ)
    (st : LHSRealState P desc) (hinv : LHSRealHashInv P desc m st)
    (hlu : lhsLookupRealHash st.hashTable fid j = none)
    (ih : ∀ st1 : LHSRealState P desc, LHSRealHashInv P desc m st1 →
      (lhsRealFillTags P desc true fid js st1).map (fun p => lhsRealTagMap m p.2.hashTable) =
        (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map
          (lhsFillTagsMap P desc m st1.hashTable fid js)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind (fun y =>
      ((lhsRealFillTags P desc true fid js { st with
          hashTable := ⟨fid, j, y • P.G₀.generator desc, true⟩ :: st.hashTable
          seenIds := lhsInsertSeen fid st.seenIds }).map
        fun p => lhsRealTagMap m p.2.hashTable)) =
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map
        (lhsFillTagsMap P desc m st.hashTable fid (j :: js)) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  have hstep : ∀ y : ZMod q,
      ((lhsRealFillTags P desc true fid js { st with
          hashTable := ⟨fid, j, y • P.G₀.generator desc, true⟩ :: st.hashTable
          seenIds := lhsInsertSeen fid st.seenIds }).map
        fun p => lhsRealTagMap m p.2.hashTable) =
      (PMF.uniformOfFintype (Fin m → ZMod q)).map fun yVec =>
        lhsFillTagsMap P desc m st.hashTable fid (j :: js)
          (Function.update yVec ⟨j, hj⟩ y) := by
    intro y
    let st1 : LHSRealState P desc := { st with
      hashTable := ⟨fid, j, y • P.G₀.generator desc, true⟩ :: st.hashTable
      seenIds := lhsInsertSeen fid st.seenIds }
    have hinv1 := (lhsRealHashStep_preserves_hashInv hj hinv
      (show (y • P.G₀.generator desc, st1) ∈ (lhsRealHashStep P desc true fid j st).support by
        dsimp only [lhsRealHashStep]
        rw [hlu]
        simp [st1])).hashInv
    rw [ih st1 hinv1]
    exact congrArg (fun f => PMF.map f _) (funext fun yVec =>
      lhsFillTagsMap_cons_update P desc fid m j hj js st hlu y yVec)
  simp_rw [hstep]
  have hupd := PMF.iid_bind_update (PMF.uniformOfFintype (ZMod q)) ⟨j, hj⟩
  rw [PMF.iid_uniformOfFintype] at hupd
  conv_rhs => rw [← hupd]
  pmf_swap

private theorem lhsRealFillTags_map_tagMap (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fid : List Bool) (m : ℕ) :
    ∀ (js : List ℕ) (st : LHSRealState P desc),
      js.Nodup → (∀ j ∈ js, j < m) → LHSRealHashInv P desc m st →
      (lhsRealFillTags P desc true fid js st).map
          (fun p => lhsRealTagMap m p.2.hashTable) =
        (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map
          (lhsFillTagsMap P desc m st.hashTable fid js)
  | [], st, _, _, _ => by
    simp only [lhsRealFillTags, PMF.pure_map]
    have hconst : lhsFillTagsMap P desc m st.hashTable fid [] =
        Function.const _ (lhsRealTagMap m st.hashTable) := by
      ext yVec fid' j'
      simp only [lhsFillTagsMap, lhsRealTagMap, Function.const, List.not_mem_nil, and_false,
        ↓reduceIte]
      rfl
    rw [hconst, PMF.map_const]
  | j :: js, st, hnd, hbnd, hinv => by
    have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
    have hj : j < m := hbnd j List.mem_cons_self
    have hnd' : j ∉ js ∧ js.Nodup := List.nodup_cons.mp hnd
    have hbnd' : ∀ j' ∈ js, j' < m := fun j' hj' => hbnd j' (List.mem_cons_of_mem _ hj')
    dsimp only [lhsRealFillTags, lhsRealHashStep]
    cases hlu : lhsLookupRealHash st.hashTable fid j with
    | some e =>
      -- Existing tag entry: `lhsFillTagsMap` already reads `e.elem` from `st.hashTable`.
      simp only [pmf_norm]
      rw [lhsRealFillTags_map_tagMap P desc fid m js st hnd'.2 hbnd' hinv]
      refine congrArg (fun f => PMF.map f _) (funext fun yVec => ?_)
      ext fid' j'
      dsimp only [lhsFillTagsMap]
      cases hlu' : lhsLookupRealHash st.hashTable fid' j'.val with
      | some e' => rfl
      | none =>
        have hne : ¬(fid' = fid ∧ j'.val = j) := by
          rintro ⟨rfl, hje⟩
          rw [hje, hlu] at hlu'
          cases hlu'
        have hiff : (fid' = fid ∧ j'.val ∈ js) ↔ (fid' = fid ∧ j'.val ∈ j :: js) := by
          simp only [List.mem_cons]
          exact ⟨fun h => ⟨h.1, Or.inr h.2⟩,
            fun h => ⟨h.1, h.2.resolve_left fun hje => hne ⟨h.1, hje⟩⟩⟩
        simp only [hiff]
    | none =>
      simp only [pmf_norm]
      exact lhsRealFillTags_map_tagMap_cons_none P desc fid m j hj js st hinv hlu
        fun st1 hinv1 => lhsRealFillTags_map_tagMap P desc fid m js st1 hnd'.2 hbnd' hinv1

private theorem lhsCleanBody_eq_fillTags (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ) (α : ZMod (P.G₀.order desc))
    (ys : Fin d → ZMod (P.G₀.order desc)) :
    lhsCleanBody P desc d m idLen adversary n α ys =
      (ProbOracleComp.runWith
          (lhsNoCollOracle P desc d m idLen (fun i => ys i • P.G₀.generator desc) α)
          (adversary n (encLHSWordPublicKey P.G₀
            (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
          (lhsRealInit P desc)).bind
        fun (fg, stR) =>
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun yMiss =>
            !stR.collided &&
              lhsIsForgery P desc d m
                (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
                (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss)
                stR.signedTable fg := by
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun (fg, stR) hsupp => ?_
  have hinv := ProbOracleComp.runWith_invariant (lhsNoCollOracle P desc d m idLen _ α)
    (LHSRealInv P desc d m) (lhsNoCollOracle_preserves_inv P desc m idLen _ α)
    (adversary n _) (lhsRealInit P desc) (lhsRealInv_init P desc d m) fg stR hsupp
  rcases hc : stR.collided with _ | _
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      lhsRealEvalForgery]
    let pk := lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α
    have hsig : ∀ p ∈ (lhsRealFillTags P desc true fg.id (List.range m) stR).support,
        p.2.signedTable = stR.signedTable := fun p hp =>
      (lhsRealFillTags_preserves_hashInv (List.range m) hinv.hashInv
        (fun j hj => by simpa using hj) hp).signedTable_eq
    rw [Cslib.Probability.PMF.map_congr_on_support _ _ _ fun p hp => by rw [hsig p hp]]
    have htm := lhsRealFillTags_map_tagMap P desc fg.id m (List.range m) stR List.nodup_range
      (fun j hj => by simpa using hj) hinv.hashInv
    calc
      (lhsRealFillTags P desc true fg.id (List.range m) stR).map
          (fun p => lhsIsForgery P desc d m pk (lhsRealTagMap m p.2.hashTable) stR.signedTable fg)
        = ((lhsRealFillTags P desc true fg.id (List.range m) stR).map
            (fun p => lhsRealTagMap m p.2.hashTable)).map
            (fun H => lhsIsForgery P desc d m pk H stR.signedTable fg) := by
          rw [PMF.map_comp]
          rfl
      _ = _ := by
          rw [htm, PMF.map_comp]
          rfl
  · simp [hc, PMF.map, Function.comp_def, PMF.bind_const]

/-! ### Information-theoretic factor-2 extraction bound -/

private theorem half_le_succProbability_uniform_linear {q : ℕ} [Fact q.Prime]
    (coeff constVal : ZMod q) (hcoeff : coeff ≠ 0) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (coeff * x + constVal ≠ 0)) := by
  let xBad : ZMod q := -(coeff⁻¹ * constVal)
  have hne : ∀ x : ZMod q, x ≠ xBad →
      PMF.pure true = PMF.pure (decide (coeff * x + constVal ≠ 0)) := fun x hx => by
    have hnz : coeff * x + constVal ≠ 0 := fun h0 => hx <| by
      have h1 : coeff * x = -constVal := eq_neg_of_add_eq_zero_left h0
      rw [← one_mul x, ← inv_mul_cancel₀ hcoeff, mul_assoc, h1]
      simp [xBad]
    simp [hnz]
  have hadv := Game.advantage_uniform_bind_of_eq_of_ne xBad
    (fun _ => PMF.pure true) (fun x => PMF.pure (decide (coeff * x + constVal ≠ 0))) hne
  have hle := Game.succProbability_le_add_of_advantage_le hadv
  have hpure : Game.succProbability (PMF.pure true) = 1 := ENNReal.coe_injective (by simp)
  rw [PMF.bind_const, hpure] at hle
  change (1 : ℝ≥0) ≤ Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map
      fun x => decide (coeff * x + constVal ≠ 0)) + 1 / (q : ℝ≥0) at hle
  have h1q : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (Fact.out : q.Prime).two_le)
  have hle_r : (1 : ℝ) ≤ (Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map
      fun x => decide (coeff * x + constVal ≠ 0)) : ℝ) + 1 / (q : ℝ) := by
    exact_mod_cast hle
  have hhalf_r : (1 / 2 : ℝ) ≤ (Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map
      fun x => decide (coeff * x + constVal ≠ 0)) : ℝ) := by
    linarith
  exact_mod_cast hhalf_r

private theorem half_le_succProbability_bind_of_linear {α : Type*} {q : ℕ} [Fact q.Prime]
    (μ : PMF α) (f : α → ZMod q → Bool)
    (h : ∀ a ∈ μ.support, ∃ coeff constVal : ZMod q,
      coeff ≠ 0 ∧ ∀ z, coeff * z + constVal ≠ 0 → f a z = true) :
    (1 / 2 : ℝ≥0) ≤
      Game.succProbability (μ.bind fun a => (PMF.uniformOfFintype (ZMod q)).map (f a)) := by
  have hmono : ∀ a ∈ μ.support,
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ ((PMF.uniformOfFintype (ZMod q)).map (f a) true) := fun a ha => by
    obtain ⟨coeff, constVal, hcoeff, hok⟩ := h a ha
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤
        ((PMF.uniformOfFintype (ZMod q)).map fun z => decide (coeff * z + constVal ≠ 0)) true := by
      rw [← Game.coe_succProbability_ennreal]
      exact ENNReal.coe_le_coe.mpr (half_le_succProbability_uniform_linear coeff constVal hcoeff)
    refine hcoe.trans ?_
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : coeff * z + constVal ≠ 0 <;> simp [hz, hok]
  have hsum : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤
      (μ.bind fun a => (PMF.uniformOfFintype (ZMod q)).map (f a)) true := by
    rw [PMF.bind_apply, ← one_mul ((1 / 2 : ℝ≥0) : ℝ≥0∞), ← μ.tsum_coe, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hmono a ha) zero_le
    · simp [(PMF.apply_eq_zero_iff μ a).mpr ha]
  rw [← Game.coe_succProbability_ennreal] at hsum
  exact ENNReal.coe_le_coe.mp hsum

/-- Conditioned inner extraction experiment over `(aVec, simSt, cs)` for a fixed transcript. -/
private noncomputable def lhsInnerExtractGame (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc)) : Game :=
  let g₀ := P.G₀.generator desc
  let gs := fun i => ys i • g₀
  (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
    (lhsRealRelate P desc d m gs α β stR).bind fun simSt =>
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun cs =>
        let c := lhsReindexedCaller P n desc d α β ys aVec
        let es := fun j => yMiss j - cs j * β
        decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c (fg, simSt)
          (List.ofFn fun j => (cs j).val)
          (List.ofFn fun j => (es j).val))).getD 0 = (α * β) • g₀)

/-- Named context `(aVec, simHT, cs)` used when isolating one coordinate of `aVec` or `cs`. -/
private structure LHSExtractCtx (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ) where
  aVec : Fin d → ZMod (P.G₀.order desc)
  simHT : List LHSHashWordEntry
  cs : Fin m → ZMod (P.G₀.order desc)

/-- Named context `(aVec, mkTable, cs)` used when isolating a single `Hash`-entry exponent `cv`. -/
private structure LHSExtractHitCtx (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) where
  aVec : Fin d → ZMod (P.G₀.order desc)
  mkTable : ZMod (P.G₀.order desc) → List LHSHashWordEntry
  cs : Fin m → ZMod (P.G₀.order desc)

private noncomputable def lhsExtractCtxPMF (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (β : ZMod (P.G₀.order desc)) (stR : LHSRealState P desc) :
    PMF (LHSExtractCtx P desc d m) :=
  (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aBase =>
    (lhsRealHTToSim P desc β stR.hashTable).bind fun simHT =>
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun cs => ⟨aBase, simHT, cs⟩

private theorem lhsInnerExtractGame_eq_bind_aBase_update (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) (yMiss : Fin m → ZMod (P.G₀.order desc))
    (i₀ : Fin d) :
    lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss =
      (lhsExtractCtxPMF P desc d m β stR).bind fun ctx =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map fun z =>
          decide ((P.decode₀ desc (lhsExtractFromSim P tagDim
            (lhsReindexedCaller P n desc d α β ys (Function.update ctx.aVec i₀ z))
            (fg, lhsSimStateOfReal P desc d m (fun i => ys i • P.G₀.generator desc) α stR ctx.simHT)
            (List.ofFn fun j => (ctx.cs j).val)
            (List.ofFn fun j => (yMiss j - ctx.cs j * β).val))).getD 0 =
            (α * β) • P.G₀.generator desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  dsimp only [lhsInnerExtractGame, lhsRealRelate, lhsExtractCtxPMF]
  have hupd := PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) i₀
  rw [PMF.iid_uniformOfFintype] at hupd
  conv_lhs => rw [← hupd]
  pmf_swap

private theorem sum_mul_update_eq {q d : ℕ} (w aBase : Fin d → ZMod q)
    (i₀ : Fin d) (z : ZMod q) :
    (∑ i : Fin d, w i * Function.update aBase i₀ z i) =
      w i₀ * z + ∑ i ∈ Finset.univ.erase i₀, w i * aBase i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

private theorem half_le_succProbability_lhsInnerExtractGame_type2 (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : LHSRealInv P desc d m stR)
    (p : List Bool × List (List ℕ)) (hp : p ∈ stR.signedTable) (hpfid : p.1 = fg.id)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  let δ : Fin d → ZMod q := fun i =>
    tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i
  have hne : tv.data ≠ fun i => ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i := by
    have hforg' := hforg
    simp only [lhsIsForgery, Bool.and_eq_true] at hforg'
    have hmatch := List.all_eq_true.mp hforg'.2 p hp
    simpa [hpfid] using hmatch
  have hne0 : ∃ i₀ : Fin d, δ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i => sub_eq_zero.mp (hall i))
  obtain ⟨i₀, hi₀⟩ := hne0
  rw [lhsInnerExtractGame_eq_bind_aBase_update P tagDim n desc d m α β ys fg stR yMiss i₀]
  refine half_le_succProbability_bind_of_linear _ _ fun ctx hctx => ?_
  supp_cases hctx [lhsExtractCtxPMF] with ⟨aBase, simHT, hsim, cs, rfl⟩
  let c0 : ZMod q := ∑ i ∈ Finset.univ.erase i₀, δ i * aBase i
  refine ⟨δ i₀, c0, hi₀, fun z hz => ?_⟩
  rw [decide_eq_true_iff]
  exact decode₀_lhsExtractFromSim_type2 P tagDim n desc hm ys hsim hc hinv cs hp hpfid hforg
    ((sum_mul_update_eq δ aBase i₀ z).symm ▸ hz)

private theorem lhsInnerExtract_type1_data_linear (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aBase : Fin d → ZMod (P.G₀.order desc))
    (simHT : List LHSHashWordEntry) (fid : List Bool)
    (cs yMiss : Fin m → ZMod (P.G₀.order desc)) (tv : TaggedVec (P.G₀.order desc) d m)
    (i₀ : Fin d) (z : ZMod (P.G₀.order desc)) :
    (∑ i : Fin d, tv.data i * Function.update aBase i₀ z i +
      ∑ j : Fin m, tv.coeff j *
        (((lhsReindexedResolved P n desc d m α β ys (Function.update aBase i₀ z)
          simHT fid cs yMiss).getD j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) =
      tv.data i₀ * z + (∑ i ∈ Finset.univ.erase i₀, tv.data i * aBase i +
        ∑ j : Fin m, tv.coeff j *
          (((lhsReindexedResolved P n desc d m α β ys aBase
            simHT fid cs yMiss).getD j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) := by
  have h1 := sum_mul_update_eq tv.data aBase i₀ z
  have h2 : (∑ j : Fin m, tv.coeff j *
        (((lhsReindexedResolved P n desc d m α β ys (Function.update aBase i₀ z)
          simHT fid cs yMiss).getD j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) =
      ∑ j : Fin m, tv.coeff j *
        (((lhsReindexedResolved P n desc d m α β ys aBase
          simHT fid cs yMiss).getD j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc)) :=
    Finset.sum_congr rfl fun j _ => by
      simp only [lhsReindexedResolved, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
      rfl
  rw [h1, h2, add_assoc]

private theorem half_le_succProbability_lhsInnerExtractGame_type1_data
    (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : LHSRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (i₀ : Fin d) (hi₀ : (fg.vec.toTaggedVec (P.G₀.order desc) d m).data i₀ ≠ 0) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  rw [lhsInnerExtractGame_eq_bind_aBase_update P tagDim n desc d m α β ys fg stR yMiss i₀]
  refine half_le_succProbability_bind_of_linear _ _ fun ctx hctx => ?_
  supp_cases hctx [lhsExtractCtxPMF] with ⟨aBase, simHT, hsim, cs, rfl⟩
  let resolved := lhsReindexedResolved P n desc d m α β ys aBase simHT fg.id cs yMiss
  let c0 : ZMod q := ∑ i ∈ Finset.univ.erase i₀, tv.data i * aBase i +
    ∑ j : Fin m, tv.coeff j * ((resolved.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q)
  refine ⟨tv.data i₀, c0, hi₀, fun z hz => ?_⟩
  rw [decide_eq_true_iff]
  exact decode₀_lhsExtractFromSim_type1 tagDim hm hsim hc hinv hforg hnone
    ((lhsInnerExtract_type1_data_linear P n desc d m α β ys aBase simHT fg.id cs yMiss tv i₀
      z).symm ▸ hz)

private theorem lhsInnerExtractGame_eq_bind_cs_update (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) (yMiss : Fin m → ZMod (P.G₀.order desc))
    (j₀ : Fin m) :
    lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss =
      (lhsExtractCtxPMF P desc d m β stR).bind fun ctx =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map fun z =>
          decide ((P.decode₀ desc (lhsExtractFromSim P tagDim
            (lhsReindexedCaller P n desc d α β ys ctx.aVec)
            (fg, lhsSimStateOfReal P desc d m (fun i => ys i • P.G₀.generator desc) α stR ctx.simHT)
            (List.ofFn fun j => (Function.update ctx.cs j₀ z j).val)
            (List.ofFn fun j => (yMiss j - Function.update ctx.cs j₀ z j * β).val))).getD 0 =
            (α * β) • P.G₀.generator desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  dsimp only [lhsInnerExtractGame, lhsRealRelate, lhsExtractCtxPMF]
  have hupd := PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) j₀
  rw [PMF.iid_uniformOfFintype] at hupd
  conv_lhs => rw [← hupd]
  simp only [pmf_norm]
  rfl

private theorem lhsInnerExtract_type1_coeff_sum {q d m : ℕ} [NeZero q] (tv : TaggedVec q d m)
    (aVec : Fin d → ZMod q) (resolved resolvedZ : List LHSResolvedTag)
    (j₀ : Fin m) (z : ZMod q)
    (hstep : ∀ j : Fin m, (resolvedZ.getD j.val ⟨0, 0, []⟩).coeffV =
      if j = j₀ then z.val else (resolved.getD j.val ⟨0, 0, []⟩).coeffV) :
    (∑ i : Fin d, tv.data i * aVec i +
      ∑ j : Fin m, tv.coeff j * ((resolvedZ.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q)) =
      tv.coeff j₀ * z + (∑ i : Fin d, tv.data i * aVec i +
        ∑ j ∈ Finset.univ.erase j₀,
          tv.coeff j * ((resolved.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q)) := by
  have hsum : (∑ j : Fin m, tv.coeff j * ((resolvedZ.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q)) =
      tv.coeff j₀ * z +
        ∑ j ∈ Finset.univ.erase j₀,
          tv.coeff j * ((resolved.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [hstep j₀, ↓reduceIte, ZMod.natCast_zmod_val]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [hstep j, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hsum]
  ring

private theorem lhsInnerExtract_type1_coeff_miss_linear (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (simHT : List LHSHashWordEntry) (fid : List Bool)
    (csBase yMiss : Fin m → ZMod (P.G₀.order desc)) (tv : TaggedVec (P.G₀.order desc) d m)
    (j₀ : Fin m) (his : (lhsLookupSimHash simHT fid j₀.val).isEmpty = true)
    (z : ZMod (P.G₀.order desc)) :
    (∑ i : Fin d, tv.data i * aVec i +
      ∑ j : Fin m, tv.coeff j *
        (((lhsReindexedResolved P n desc d m α β ys aVec simHT fid
          (Function.update csBase j₀ z) yMiss).getD j.val ⟨0, 0, []⟩).coeffV :
          ZMod (P.G₀.order desc))) =
      tv.coeff j₀ * z + (∑ i : Fin d, tv.data i * aVec i +
        ∑ j ∈ Finset.univ.erase j₀, tv.coeff j *
          (((lhsReindexedResolved P n desc d m α β ys aVec simHT fid csBase yMiss).getD
            j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) := by
  have hqpos : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have : NeZero (P.G₀.order desc) := ⟨hqpos.ne'⟩
  have hdesc : (lhsReindexedCaller P n desc d α β ys aVec).desc = desc := rfl
  refine lhsInnerExtract_type1_coeff_sum tv aVec _ _ j₀ z fun j => ?_
  dsimp only [lhsReindexedResolved]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map, List.getElem_range]
  have hgetZ : (List.ofFn fun r : Fin m => (Function.update csBase j₀ z r).val).getD j.val 0 =
      (Function.update csBase j₀ z j).val := by
    simp [List.getD_eq_getElem?_getD]
  have hget0 : (List.ofFn fun r : Fin m => (csBase r).val).getD j.val 0 = (csBase j).val := by
    simp [List.getD_eq_getElem?_getD]
  by_cases hjj₀ : j = j₀
  · subst hjj₀
    dsimp only [lhsResolveTag]
    rw [his, hdesc, hgetZ]
    simp only [↓reduceIte, modOrder, hqpos.ne', Function.update_self]
    exact Nat.mod_eq_of_lt (ZMod.val_lt z)
  · simp only [hjj₀, ↓reduceIte, lhsResolveTag]
    split_ifs with his'
    · rw [hgetZ, hget0, Function.update_of_ne hjj₀]
    · rfl

private theorem half_le_succProbability_lhsInnerExtractGame_type1_coeff_miss
    (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : LHSRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (j₀ : Fin m) (hj₀ : (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j₀ ≠ 0)
    (hluR : lhsLookupRealHash stR.hashTable fg.id j₀.val = none) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  rw [lhsInnerExtractGame_eq_bind_cs_update P tagDim n desc d m α β ys fg stR yMiss j₀]
  refine half_le_succProbability_bind_of_linear _ _ fun ctx hctx => ?_
  supp_cases hctx [lhsExtractCtxPMF] with ⟨aVec, simHT, hsim, csBase, rfl⟩
  have his : (lhsLookupSimHash simHT fg.id j₀.val).isEmpty = true := by
    rw [(lhsLookupSimHash_htToSim fg.id j₀.val (lhsRealHTToSim_spec hsim)).1, hluR]
    rfl
  let resolved := lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id csBase yMiss
  let c0 : ZMod q := ∑ i : Fin d, tv.data i * aVec i +
    ∑ j ∈ Finset.univ.erase j₀, tv.coeff j * ((resolved.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q)
  refine ⟨tv.coeff j₀, c0, hj₀, fun z hz => ?_⟩
  rw [decide_eq_true_iff]
  exact decode₀_lhsExtractFromSim_type1 tagDim hm hsim hc hinv hforg hnone
    ((lhsInnerExtract_type1_coeff_miss_linear P n desc d m α β ys aVec simHT fg.id csBase yMiss
      tv j₀ his z).symm ▸ hz)

private theorem lhsInnerExtract_type1_coeff_hit_linear (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc))
    (tv : TaggedVec (P.G₀.order desc) d m) (j₀ : Fin m)
    (mk : ZMod (P.G₀.order desc) → List LHSHashWordEntry)
    (hlookJ : ∀ cv, (lhsLookupSimHash (mk cv) fid j₀.val).isEmpty = false ∧
      ((lhsLookupSimHash (mk cv) fid j₀.val).headD ⟨[], 0, 0, 0, []⟩).coeffV = cv.val)
    (hlookOther : ∀ cv f j', ¬(f = fid ∧ j' = j₀.val) →
      lhsLookupSimHash (mk cv) f j' = lhsLookupSimHash (mk 0) f j')
    (cv : ZMod (P.G₀.order desc)) :
    (∑ i : Fin d, tv.data i * aVec i +
      ∑ j : Fin m, tv.coeff j *
        (((lhsReindexedResolved P n desc d m α β ys aVec (mk cv) fid cs yMiss).getD
          j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) =
      tv.coeff j₀ * cv + (∑ i : Fin d, tv.data i * aVec i +
        ∑ j ∈ Finset.univ.erase j₀, tv.coeff j *
          (((lhsReindexedResolved P n desc d m α β ys aVec (mk 0) fid cs yMiss).getD
            j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  refine lhsInnerExtract_type1_coeff_sum tv aVec _ _ j₀ cv fun j => ?_
  dsimp only [lhsReindexedResolved]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map, List.getElem_range]
  by_cases hjj₀ : j = j₀
  · subst hjj₀
    obtain ⟨h1, h2⟩ := hlookJ cv
    simp only [lhsResolveTag, h1, Bool.false_eq_true, ↓reduceIte]
    simpa only [List.headD_eq_head?] using h2
  · have hne' : ¬(fid = fid ∧ j.val = j₀.val) := fun ⟨_, heq⟩ => hjj₀ (Fin.ext heq)
    simp only [hjj₀, ↓reduceIte, lhsResolveTag, hlookOther cv fid j.val hne']

private theorem half_le_succProbability_lhsInnerExtractGame_type1_coeff_hit
    (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : LHSRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hFH : ∀ e ∈ stR.hashTable, e.fid = fg.id → e.fromHash = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (j₀ : Fin m) (hj₀ : (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j₀ ≠ 0)
    (eR : LHSRealHashEntry P desc)
    (hluR : lhsLookupRealHash stR.hashTable fg.id j₀.val = some eR) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  have hmemR : eR ∈ stR.hashTable := List.mem_of_find?_eq_some hluR
  have hspecR := List.find?_some hluR
  simp only [Bool.and_eq_true, beq_iff_eq] at hspecR
  -- Isolate the uniform `v₀`-exponent `cv` drawn for `(fg.id, j₀)` in `lhsRealHTToSim`.
  obtain ⟨restPMF, hpmf, hmkSpec⟩ := lhsRealHTToSim_isolate P desc β hmemR hspecR.1 hspecR.2
    (hFH eR hmemR hspecR.1) hinv.hashInv.nodup
  let μ : PMF (LHSExtractHitCtx P desc d m) :=
    (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun aVec =>
      restPMF.bind fun mk =>
        (PMF.uniformOfFintype (Fin m → ZMod q)).map fun cs => ⟨aVec, mk, cs⟩
  have hrewrite : lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss =
      μ.bind fun ctx =>
        (PMF.uniformOfFintype (ZMod q)).map fun cv =>
          decide ((P.decode₀ desc (lhsExtractFromSim P tagDim
            (lhsReindexedCaller P n desc d α β ys ctx.aVec)
            (fg, lhsSimStateOfReal P desc d m (fun i => ys i • P.G₀.generator desc) α stR
              (ctx.mkTable cv))
            (List.ofFn fun j => (ctx.cs j).val)
            (List.ofFn fun j => (yMiss j - ctx.cs j * β).val))).getD 0 =
            (α * β) • P.G₀.generator desc) := by
    dsimp only [lhsInnerExtractGame, lhsRealRelate, μ]
    rw [hpmf]
    pmf_swap
  rw [hrewrite]
  refine half_le_succProbability_bind_of_linear μ _ fun ctx hctx => ?_
  supp_cases hctx [μ] with ⟨aVec, mk, hmk, cs, -, rfl⟩
  let resolved0 := lhsReindexedResolved P n desc d m α β ys aVec (mk 0) fg.id cs yMiss
  let c0 : ZMod q := ∑ i : Fin d, tv.data i * aVec i +
    ∑ j ∈ Finset.univ.erase j₀, tv.coeff j * ((resolved0.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q)
  refine ⟨tv.coeff j₀, c0, hj₀, fun cv hz => ?_⟩
  have hmkS : mk cv ∈ (lhsRealHTToSim P desc β stR.hashTable).support := by
    rw [hpmf, PMF.support_bind]
    simp only [Set.mem_iUnion, PMF.support_map, Set.mem_image]
    exact ⟨mk, hmk, cv, PMF.mem_support_uniformOfFintype _, rfl⟩
  rw [decide_eq_true_iff]
  exact decode₀_lhsExtractFromSim_type1 tagDim hm hmkS hc hinv hforg hnone
    ((lhsInnerExtract_type1_coeff_hit_linear P n desc d m α β ys aVec fg.id cs yMiss tv j₀ mk
      (fun cv' => by
        rw [(hmkSpec mk hmk cv').1]
        exact ⟨rfl, rfl⟩)
      (fun cv' => (hmkSpec mk hmk cv').2) cv).symm ▸ hz)

private theorem half_le_succProbability_lhsInnerExtractGame_type1 (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : LHSRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  have hnz : tv ≠ ⟨0, 0⟩ := by
    have hforg' := hforg
    simp only [lhsIsForgery, Bool.and_eq_true, decide_eq_true_eq] at hforg'
    exact hforg'.1.2
  have hcases : (∃ i₀ : Fin d, tv.data i₀ ≠ 0) ∨ (∃ j₀ : Fin m, tv.coeff j₀ ≠ 0) := by
    by_contra h
    push Not at h
    exact hnz (TaggedVec.ext (funext h.1) (funext h.2))
  rcases hcases with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · exact half_le_succProbability_lhsInnerExtractGame_type1_data P tagDim n desc d m hm α β ys fg
      stR yMiss hc hinv hnone hforg i₀ hi₀
  · cases hluR : lhsLookupRealHash stR.hashTable fg.id j₀.val with
    | none =>
      exact half_le_succProbability_lhsInnerExtractGame_type1_coeff_miss P tagDim n desc d m hm α β
        ys fg stR yMiss hc hinv hnone hforg j₀ hj₀ hluR
    | some eR =>
      exact half_le_succProbability_lhsInnerExtractGame_type1_coeff_hit P tagDim n desc d m hm α β
        ys fg stR yMiss hc hinv hnone (hinv.fromHash_of_not_signed hnone) hforg j₀ hj₀ eR hluR

private theorem half_succProbability_bind_le {α : Type*} (μ : PMF α) (f : α → Bool)
    (G : α → Game) (h : ∀ x ∈ μ.support, f x = true → (1 / 2 : ℝ≥0) ≤ Game.succProbability (G x)) :
    Game.succProbability (μ.map f) ≤ 2 * Game.succProbability (μ.bind G) := by
  have h1 : (μ.map f true) ≤ 2 * (μ.bind G true) := by
    rw [PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · cases hfx : f x with
      | false => simp
      | true =>
        have hx2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ G x true := by
          rw [← Game.coe_succProbability_ennreal]
          exact ENNReal.coe_le_coe.mpr (h x hx hfx)
        have hmul : (1 : ℝ≥0∞) ≤ 2 * G x true := by
          have htwo : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
            rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
            norm_num
          exact htwo ▸ mul_le_mul_of_nonneg_left hx2 zero_le
        simpa [← mul_assoc, mul_comm (2 : ℝ≥0∞)] using mul_le_mul_of_nonneg_left hmul zero_le
    · simp [(PMF.apply_eq_zero_iff μ x).mpr hx]
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    ← ENNReal.coe_ofNat, ← ENNReal.coe_mul] at h1
  exact ENNReal.coe_le_coe.mp h1

/-- Outer transcript outcome `(α, β, ys, forgery, state, yMiss)` shared by `lhsCleanBody` and
`lhsCoCDHReindexed`. -/
private structure LHSCleanOutcome (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) where
  α : ZMod (P.G₀.order desc)
  β : ZMod (P.G₀.order desc)
  ys : Fin d → ZMod (P.G₀.order desc)
  forgery : LHSWordForgery
  state : LHSRealState P desc
  yMiss : Fin m → ZMod (P.G₀.order desc)

private noncomputable def lhsCleanSample (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    PMF (LHSCleanOutcome P desc (dataDim n) (tagDim n)) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      (PMF.uniformOfFintype (Fin (dataDim n) → ZMod (P.G₀.order desc))).bind fun ys =>
        (ProbOracleComp.runWith (lhsNoCollOracle P desc (dataDim n) (tagDim n) (idLen n)
            (fun i => ys i • P.G₀.generator desc) α)
          (adversary n (encLHSWordPublicKey P.G₀
            (lhsUniformPK P desc (dataDim n) (fun i => ys i • P.G₀.generator desc) α)))
          (lhsRealInit P desc)).bind fun (fg, stR) =>
            (PMF.uniformOfFintype (Fin (tagDim n) → ZMod (P.G₀.order desc))).map fun yMiss =>
              ⟨α, β, ys, fg, stR, yMiss⟩

private noncomputable def lhsCleanWin (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (x : LHSCleanOutcome P desc d m) : Bool :=
  !x.state.collided &&
    lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => x.ys i • P.G₀.generator desc) x.α)
      (lhsFillTagsMap P desc m x.state.hashTable x.forgery.id (List.range m) x.yMiss)
      x.state.signedTable x.forgery

private theorem lhsClean_eq_map_win (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (dataDim n)).bind fun ys =>
        lhsCleanBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk ys) =
      (lhsCleanSample P dataDim tagDim idLen adversary n desc).map
        (lhsCleanWin P desc (dataDim n) (tagDim n)) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  rw [PMF.iid_uniformOfFintype]
  simp only [lhsCleanSample, lhsCleanWin, pmf_norm, PMF.bind_const]
  peel_binds α ys
  exact lhsCleanBody_eq_fillTags P desc (dataDim n) (tagDim n) (idLen n) adversary n α ys

/-- **Hop 3:** The clean collision-free adaptive ROM forgery probability is at most twice the
exact-sampling co-CDH reduction success probability `lhsCoCDHExactDesc`. -/
theorem succProbability_lhsClean_le_twice_coCdhExact (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (dataDim n)).bind fun ys =>
        lhsCleanBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk ys) ≤
      2 * Game.succProbability (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let d := dataDim n
  let m := tagDim n
  let G : LHSCleanOutcome P desc d m → Game := fun x =>
    lhsInnerExtractGame P tagDim n desc d m x.α x.β x.ys x.forgery x.state x.yMiss
  have hR : lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc =
      (lhsCleanSample P dataDim tagDim idLen adversary n desc).bind G := by
    rw [lhsCoCDHExactDesc_eq_reindexed]
    dsimp only [lhsCoCDHReindexed, lhsCoCDHExtractLeaf, lhsCleanSample, G, lhsInnerExtractGame,
      d, m]
    simp only [pmf_norm]
  rw [lhsClean_eq_map_win P dataDim tagDim idLen adversary n desc, hR]
  refine half_succProbability_bind_le _ _ G fun x hx hwin => ?_
  supp_cases hx [lhsCleanSample] with ⟨α, β, ys, ⟨fg, stR⟩, hsupp, yMiss, rfl⟩
  simp only [lhsCleanWin, Bool.and_eq_true, Bool.not_eq_true'] at hwin
  have hinv := ProbOracleComp.runWith_invariant (lhsNoCollOracle P desc d m (idLen n) _ α)
    (LHSRealInv P desc d m) (lhsNoCollOracle_preserves_inv P desc m (idLen n) _ α)
    (adversary n _) (lhsRealInit P desc) (lhsRealInv_init P desc d m) fg stR hsupp
  dsimp only [G]
  -- Dispatch to Type-1 (unsigned `fg.id`) or Type-2 (signed `fg.id`) extraction probability bound.
  cases hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty with
  | true =>
    exact half_le_succProbability_lhsInnerExtractGame_type1 P tagDim n desc d m rfl α β ys fg stR
      yMiss hwin.1 hinv hnone hwin.2
  | false =>
    have hhd : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).headD ([], []) ∈
        stR.signedTable.filter fun p => decide (p.1 = fg.id) :=
      List.headD_eq_head? _ _ ▸ by
        cases hlt : stR.signedTable.filter fun p => decide (p.1 = fg.id) with
        | nil => simp [hlt] at hnone
        | cons => simp
    rcases List.mem_filter.mp hhd with ⟨hp, hpfid⟩
    exact half_le_succProbability_lhsInnerExtractGame_type2 P tagDim n desc d m rfl α β ys fg stR
      yMiss hwin.1 hinv _ hp (decide_eq_true_eq.mp hpfid) hwin.2

end Cslib.Crypto.LinearHomomorphicSig
