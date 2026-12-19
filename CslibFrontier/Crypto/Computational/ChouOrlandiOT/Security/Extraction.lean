/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security.Hybrid
public import CslibFrontier.Crypto.Computational.DiffieHellman.SquareDH
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Order -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag -- shake: keep
import CslibFrontier.Probability.BitString.List -- shake: keep
import CslibFrontier.Probability.PMF.Bind -- shake: keep
import CslibFrontier.Probability.PMF.Expect -- shake: keep
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Square-DH extraction (`coToSqDH`) for Chou–Orlandi OT

Constructs the certified uniform strict-PPT reduction `coToSqDH` (`isPPTOn_coToSqDH`) from the
both-keys-queried bad event (`coSimBadOrZeroGame`) to `PrimeOrderGroupFamily.sqDHWordGame`, and
bounds `coSimBadOrZeroGame` by the zero-exponent CDH event plus `(2 * (QMax + 1))²` times the
Square-DH success probability of `coToSqDH`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coToSqDH`: uniform strict-PPT reduction guessing the
  pair `(i₀, i₁)` of RO query indices for `(K₀, K₁)` and outputting `K₀ - K₁ = a² • g`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coZeroEventGame`: event that the uniform group
  exponent equals `0`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_coToSqDH`: uniform strict-PPT
  certificate for `coToSqDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_coSimBadOrZeroGame_le`: reduction
  from `coSimBadOrZeroGame` to `coZeroEventGame` and `sqDHWordGame`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_coZeroEventGame_le_cdhWordGame`:
  dominance of `coZeroEventGame` by `wordZeroCDHSolver`.
-/

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT PrimeOrderGroupFamily
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

public section

/-! ### Cut-and-guess reduction `coToSqDH` and PPT certificate -/

private structure COCutState where
  step : ℕ
  roCache : List (List Bool × List Bool)
  otUsed : Bool
  ct0 : Option (List Bool)
  ct1 : Option (List Bool)
  otQueried : Bool
  ans0 : Option (List Bool)
  ans1 : Option (List Bool)
  cap0 : Option (List Bool)
  cap1 : Option (List Bool)

private def COCutState.init : COCutState :=
  ⟨0, [], false, none, none, false, none, none, none, none⟩

private enc_structure encCOCutState : COCutState where
  step : encUnary,
  roCache : (encList (encProd encBits encBits)),
  otUsed : encBool,
  ct0 : (encSilentOption encBits),
  ct1 : (encSilentOption encBits),
  otQueried : encBool,
  ans0 : (encSilentOption encBits),
  ans1 : (encSilentOption encBits),
  cap0 : (encSilentOption encBits),
  cap1 : (encSilentOption encBits)

private noncomputable def coCutROAt (msgLen : ℕ) (m w : List Bool) (st : COCutState)
    (ctPrev : Option (List Bool)) (isZero : Bool) : ProbComp (List Bool × COCutState) :=
  let cap0 := if isZero then some w else st.cap0
  let cap1 := if isZero then st.cap1 else some w
  if st.otUsed && !st.otQueried then
    ctPrev.elim
      (do
        let ans ← Cslib.BitString.sampleList msgLen
        return (ans, { st with
          step := st.step + 1, roCache := (w, ans) :: st.roCache, cap0 := cap0, cap1 := cap1 }))
      (fun c =>
        let ans := Cslib.BitString.listXor msgLen [c, m]
        pure (ans, { st with
          step := st.step + 1, roCache := (w, ans) :: st.roCache, otQueried := true,
          cap0 := cap0, cap1 := cap1 }))
  else do
    let ans ← Cslib.BitString.sampleList msgLen
    return (ans, { st with
      step := st.step + 1, roCache := (w, ans) :: st.roCache,
      ans0 := if isZero && !st.otUsed then some ans else st.ans0,
      ans1 := if !isZero && !st.otUsed then some ans else st.ans1, cap0 := cap0, cap1 := cap1 })

private noncomputable def coCutROStep (msgLen idx0 idx1 : ℕ) (m0 m1 w : List Bool)
    (st : COCutState) : ProbComp (List Bool × COCutState) :=
  (coLookup st.roCache w).elim
    (if st.step == idx0 then coCutROAt msgLen m0 w st st.ct0 true
     else if st.step == idx1 then coCutROAt msgLen m1 w st st.ct1 false
     else do
       let ans ← Cslib.BitString.sampleList msgLen
       return (ans, { st with step := st.step + 1, roCache := (w, ans) :: st.roCache }))
    (fun ans => pure (ans, { st with step := st.step + 1 }))

private noncomputable def coCutOTStep (msgLen : ℕ) (d : F.Desc) (m0 m1 w : List Bool)
    (st : COCutState) : ProbComp (List Bool × COCutState) :=
  if st.otUsed then pure ([], { st with step := st.step + 1 })
  else if F.isElem (d, w) then
    st.ans0.elim
      (st.ans1.elim
        (do
          let ct0 ← Cslib.BitString.sampleList msgLen
          let ct1 ← Cslib.BitString.sampleList msgLen
          return (coSimEncCt ct0 ct1, { st with
            step := st.step + 1, otUsed := true, ct0 := some ct0, ct1 := some ct1,
            otQueried := false }))
        (fun e1 => do
          let ct0 ← Cslib.BitString.sampleList msgLen
          let ct1 := Cslib.BitString.listXor msgLen [e1, m1]
          return (coSimEncCt ct0 ct1, { st with
            step := st.step + 1, otUsed := true, ct0 := some ct0, otQueried := true })))
      (fun e0 =>
        let ct0 := Cslib.BitString.listXor msgLen [e0, m0]
        st.ans1.elim
          (do
            let ct1 ← Cslib.BitString.sampleList msgLen
            return (coSimEncCt ct0 ct1, { st with
              step := st.step + 1, otUsed := true, ct1 := some ct1, otQueried := true }))
          (fun e1 =>
            let ct1 := Cslib.BitString.listXor msgLen [e1, []]
            pure (coSimEncCt ct0 ct1, { st with
              step := st.step + 1, otUsed := true, otQueried := true })))
  else pure ([], { st with step := st.step + 1, otUsed := true })

private noncomputable def coCutStep (msgLen : ℕ) (d : F.Desc) (idx0 idx1 : ℕ)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COCutState) :
    ProbComp (List Bool × COCutState) :=
  if req.1 then coCutROStep msgLen idx0 idx1 m0 m1 req.2 st
  else F.coCutOTStep msgLen d m0 m1 req.2 st

private theorem encCOCutState_length_eq (s : COCutState) :
    (encCOCutState s).length =
      2 * (encUnary s.step).length +
        2 * (encList (encProd encBits encBits) s.roCache).length +
        2 * (encSilentOption encBits s.ct0).length +
        2 * (encSilentOption encBits s.ct1).length +
        2 * (encSilentOption encBits s.ans0).length +
        2 * (encSilentOption encBits s.ans1).length +
        2 * (encSilentOption encBits s.cap0).length +
        (encSilentOption encBits s.cap1).length + 13 := by
  rcases s with ⟨_, _, _, _, _, _, _, _, _, _⟩
  enc_len [encCOCutState_apply]

private theorem encCutStateGrowth_step {msgLen : ℕ} {w : List Bool} {s s' : COCutState}
    (hst : s'.step = s.step + 1)
    (hrc : s'.roCache = s.roCache ∨
      ∃ ans, ans.length = msgLen ∧ s'.roCache = (w, ans) :: s.roCache := by simp [*])
    (hc0 : s'.ct0 = s.ct0 ∨ ∃ x, s'.ct0 = some x ∧ x.length ≤ msgLen := by simp [*])
    (hc1 : s'.ct1 = s.ct1 ∨ ∃ x, s'.ct1 = some x ∧ x.length ≤ msgLen := by simp [*])
    (ha0 : s'.ans0 = s.ans0 ∨ ∃ x, s'.ans0 = some x ∧ x.length ≤ msgLen := by simp [*])
    (ha1 : s'.ans1 = s.ans1 ∨ ∃ x, s'.ans1 = some x ∧ x.length ≤ msgLen := by simp [*])
    (hp0 : s'.cap0 = s.cap0 ∨ ∃ x, s'.cap0 = some x ∧ x.length ≤ w.length := by simp [*])
    (hp1 : s'.cap1 = s.cap1 ∨ ∃ x, s'.cap1 = some x ∧ x.length ≤ w.length := by simp [*]) :
    (encCOCutState s').length ≤
      (encCOCutState s).length + 16 * w.length + 20 * msgLen + 64 := by
  have hopt (old new : Option (List Bool)) (B : ℕ)
      (h : new = old ∨ ∃ x, new = some x ∧ x.length ≤ B) :
      (encSilentOption encBits new).length ≤
        (encSilentOption encBits old).length + (2 * B + 3) := by
    rcases h with rfl | ⟨x, rfl, hx⟩
    · omega
    · rw [encSilentOption_some]
      enc_len
  have hs0 : (encUnary s'.step).length = (encUnary s.step).length + 1 := by
    simp [hst, encUnary_apply]
  have hcache : (encList (encProd encBits encBits) s'.roCache).length ≤
      (encList (encProd encBits encBits) s.roCache).length + 4 * w.length + 2 * msgLen + 4 := by
    rcases hrc with heq | ⟨ans, hans, heq⟩
    · rw [heq]
      omega
    · rw [heq]
      enc_len [encList_cons, encProd_apply]
  have g0 := hopt s.ct0 s'.ct0 msgLen hc0
  have g1 := hopt s.ct1 s'.ct1 msgLen hc1
  have g2 := hopt s.ans0 s'.ans0 msgLen ha0
  have g3 := hopt s.ans1 s'.ans1 msgLen ha1
  have g4 := hopt s.cap0 s'.cap0 w.length hp0
  have g5 := hopt s.cap1 s'.cap1 w.length hp1
  rw [encCOCutState_length_eq, encCOCutState_length_eq]
  omega

private theorem coCutROAt_preserve {msgLen : ℕ} {m w : List Bool} {st : COCutState}
    {ctPrev : Option (List Bool)} {isZero : Bool} {res : List Bool × COCutState}
    (h : res ∈ (ProbComp.eval (coCutROAt msgLen m w st ctPrev isZero)).support) :
    (encCOCutState res.2).length ≤
      (encCOCutState st).length + 16 * w.length + 20 * msgLen + 64 := by
  have hite {B : ℕ} (b : Bool) (v : List Bool) (a : Option (List Bool)) (hv : v.length ≤ B) :
      (if b then some v else a) = a ∨ ∃ x, (if b then some v else a) = some x ∧ x.length ≤ B := by
    cases b <;> simp [hv]
  have hp0 := hite isZero w st.cap0 le_rfl
  have hp1 : (if isZero then st.cap1 else some w) = st.cap1 ∨
      ∃ x, (if isZero then st.cap1 else some w) = some x ∧ x.length ≤ w.length := by
    cases isZero <;> simp
  unfold coCutROAt at h
  by_cases hcond : st.otUsed && !st.otQueried
  · simp only [hcond, ↓reduceIte] at h
    cases hct : ctPrev <;> simp only [hct, Option.elim_none, Option.elim_some] at h
    · supp_cases h [BitString.eval_sampleList] with ⟨ans, hans, rfl⟩
      exact encCutStateGrowth_step rfl
        (hrc := Or.inr ⟨ans, BitString.length_of_mem_support_uniformList hans, rfl⟩)
        (hp0 := hp0) (hp1 := hp1)
    · supp_cases h
      exact encCutStateGrowth_step rfl (hrc := Or.inr ⟨_, BitString.length_listXor _ _, rfl⟩)
        (hp0 := hp0) (hp1 := hp1)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    supp_cases h [BitString.eval_sampleList] with ⟨ans, hans, rfl⟩
    have hlen := BitString.length_of_mem_support_uniformList hans
    exact encCutStateGrowth_step rfl (hrc := Or.inr ⟨ans, hlen, rfl⟩)
      (ha0 := hite _ ans st.ans0 hlen.le) (ha1 := hite _ ans st.ans1 hlen.le)
      (hp0 := hp0) (hp1 := hp1)

private theorem coCutStep_preserve {msgLen : ℕ} {d : F.Desc} {idx0 idx1 : ℕ}
    {m0 m1 : List Bool} {req : Bool × List Bool} {st : COCutState} {res : List Bool × COCutState}
    (h : res ∈ (ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)).support) :
    (encCOCutState res.2).length ≤
      (encCOCutState st).length + 16 * req.2.length + 20 * msgLen + 64 := by
  unfold coCutStep at h
  by_cases hb : req.1
  · simp only [hb, ↓reduceIte, coCutROStep] at h
    cases hl : coLookup st.roCache req.2 with
    | some _ =>
      simp only [hl, Option.elim_some] at h
      supp_cases h
      exact encCutStateGrowth_step rfl
    | none =>
      simp only [hl, Option.elim_none] at h
      split_ifs at h
      · exact coCutROAt_preserve h
      · exact coCutROAt_preserve h
      · supp_cases h [BitString.eval_sampleList] with ⟨ans, hans, rfl⟩
        exact encCutStateGrowth_step rfl
          (hrc := Or.inr ⟨ans, BitString.length_of_mem_support_uniformList hans, rfl⟩)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, coCutOTStep] at h
    split_ifs at h
    · supp_cases h
      exact encCutStateGrowth_step rfl
    · cases ha0 : st.ans0 <;> cases ha1 : st.ans1 <;>
        simp only [ha0, ha1, Option.elim_none, Option.elim_some] at h
      · supp_cases h [BitString.eval_sampleList] with ⟨c0, hc0, c1, hc1, rfl⟩
        exact encCutStateGrowth_step rfl
          (hc0 := Or.inr ⟨c0, rfl, (BitString.length_of_mem_support_uniformList hc0).le⟩)
          (hc1 := Or.inr ⟨c1, rfl, (BitString.length_of_mem_support_uniformList hc1).le⟩)
      · supp_cases h [BitString.eval_sampleList] with ⟨c0, hc0, rfl⟩
        exact encCutStateGrowth_step rfl
          (hc0 := Or.inr ⟨c0, rfl, (BitString.length_of_mem_support_uniformList hc0).le⟩)
      · supp_cases h [BitString.eval_sampleList] with ⟨c1, hc1, rfl⟩
        exact encCutStateGrowth_step rfl
          (hc1 := Or.inr ⟨c1, rfl, (BitString.length_of_mem_support_uniformList hc1).le⟩)
      · supp_cases h
        exact encCutStateGrowth_step rfl
    · supp_cases h
      exact encCutStateGrowth_step rfl

private noncomputable def coCutTarget (d : F.Desc) (st : COCutState) : List Bool :=
  st.cap0.elim (F.encode d 0) fun k0 =>
    st.cap1.elim (F.encode d 0) fun k1 =>
      if F.isElem (d, k0) && F.isElem (d, k1) then F.wordSub d k0 k1 else F.encode d 0

/-- Explicit uniform strict-PPT reduction from `coSimBadOrZeroGame` to Square Diffie–Hellman:
guesses the query indices `(i₀, i₁)` of `(K₀, K₁)`, runs `R` under `coCutStep`, and outputs
`K₀ - K₁ = a^2 • g` via `F.wordSub`. -/
noncomputable def coToSqDH
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (c deg n : ℕ) (d : F.Desc)
    (pkWord : List Bool) : ProbComp (List Bool) := do
  let input := encProd F.encDesc encBits (d, pkWord)
  let Q := c * (n + input.length + 2) ^ deg
  let msgs ← gen n d
  let i0 ← ProbComp.sampleDyadicIndex Q
  let i1 ← ProbComp.sampleDyadicIndex Q
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (F.coCutStep msgs.1.length d i0 i1 msgs.1 msgs.2))
    (R n input)).run COCutState.init
  return F.coCutTarget d out.2

private abbrev COCutCaller (F : DecodablePrimeOrderGroupFamily) :=
  (ℕ × F.Desc × List Bool) × (List Bool × List Bool) × (ℕ × ℕ)

private abbrev encCOCutCaller (F : DecodablePrimeOrderGroupFamily) :
    COCutCaller F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc encBits))
    (encProd (encProd encBits encBits) (encProd encUnary encUnary))

private theorem isPPTOn_coCutStep :
    IsPPTOn (encHandlerCall (encCOCutCaller F) encBool encCOCutState)
      (encProd encBits encCOCutState)
      fun ⟨⟨⟨_, d, _⟩, ⟨m0, m1⟩, ⟨i0, i1⟩⟩, req, st⟩ =>
        F.coCutStep m0.length d i0 i1 m0 m1 req st := by
  unfold coCutStep coCutROStep coCutROAt coCutOTStep
  realize_ppt

private theorem isPPTOn_coCutRun {R : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hR : IsOraclePPT encBool R) :
    IsPPTOn (encCOCutCaller F) (encProd encBool encCOCutState) fun
      | ((n, d, pk), (m0, m1), (i0, i1)) =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (F.coCutStep m0.length d i0 i1 m0 m1))
          (R n (encProd F.encDesc encBits (d, pk)))).run COCutState.init := by
  let growth : COCutCaller F → List Bool → ℕ
    | (_, (m0, _), _), w => 16 * w.length + 20 * m0.length + 64
  have hgrowth_ppt : ComputableInPolyTime (fun p : COCutCaller F × List Bool => growth p.1 p.2)
      (encProd (encCOCutCaller F) encBits) encUnary := by
    dsimp only [growth]; realize_ppt
  have hgrowth : PolyBounded (fun p => (encProd (encCOCutCaller F) encBits p).length)
      (fun p => growth p.1 p.2) := by
    simpa only [encUnary_apply, List.length_replicate] using hgrowth_ppt.polyBounded_length
  exact hR.run_interpret_preprocess_of_bounded_growth
    (Caller := COCutCaller F) (State := COCutState)
    (input := encCOCutCaller F) (operationEncoding := encBool) (stateEncoding := encCOCutState)
    (handler := fun ⟨⟨_, d, _⟩, ⟨m0, m1⟩, ⟨i0, i1⟩⟩ req st =>
      F.coCutStep m0.length d i0 i1 m0 m1 req st)
    (prepare := fun ⟨⟨n, d, pk⟩, _, _⟩ => (n, encProd F.encDesc encBits (d, pk)))
    (initial := fun _ => COCutState.init) (growth := growth)
    (by fun_prop) F.isPPTOn_coCutStep (.const COCutState.init) (fun _ _ => True)
    (fun _ => trivial) hgrowth
    (fun ⟨⟨_, d, _⟩, ⟨m0, m1⟩, ⟨i0, i1⟩⟩ req st _ _ hx =>
      ⟨trivial, (F.coCutStep_preserve hx).trans (by dsimp only [growth]; omega)⟩)

/-- `coToSqDH` is uniformly strict PPT whenever `gen` and `R` are uniform strict (oracle-)PPT. -/
theorem isPPTOn_coToSqDH
    {gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)}
    (hgen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      fun p => gen p.1 p.2)
    {R : ℕ → List Bool → FunctionOracleComp Bool Bool} (hR : IsOraclePPT encBool R)
    (c deg : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordSqDHInput encBits
      fun ⟨n, d, pk⟩ => F.coToSqDH gen R c deg n d pk := by
  have hrun := F.isPPTOn_coCutRun hR
  have hdy : IsPPTOn encUnary encUnary ProbComp.sampleDyadicIndex :=
    Probability.isPPTOn_sampleDyadicIndex ComputableInPolyTime.id'
  unfold coToSqDH coCutTarget
  realize_ppt

/-! ### Tracked simulator execution and invariants -/

private structure COTrackedState where
  sim : COSimState
  idealUsed : Bool
  step : ℕ
  roSteps : List (List Bool × ℕ)
  otTarget : Option (List Bool × List Bool)

@[local simp]
private def COTrackedState.toJoint (st : COTrackedState) : COSimState × Bool :=
  (st.sim, st.idealUsed)

private def coTrackedInit : COTrackedState :=
  ⟨⟨[], false, none, none, false⟩, false, 0, [], none⟩

private noncomputable def coTrackedHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COTrackedState) :
    PMF (List Bool × COTrackedState) :=
  (F.coSimJointHandler msgLen d keys m0 m1 req st.toJoint).map fun ⟨r, sim', b'⟩ =>
    if req.1 then
      let rs' := if (coLookup st.sim.roCache req.2).isNone then
        (req.2, st.step) :: st.roSteps else st.roSteps
      (r, ⟨sim', b', st.step + 1, rs', st.otTarget⟩)
    else
      let ot' := if !st.sim.otUsed && F.isElem (d, req.2) then
        some (F.smul (d, ofBits keys.secretKey, req.2),
          F.smul (d, ofBits keys.secretKey, F.wordSub d req.2 keys.publicKey))
      else st.otTarget
      (r, ⟨sim', b', st.step + 1, st.roSteps, ot'⟩)

private theorem coTrackedHandler_ro_none_eq {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 w : List Bool} {st : COTrackedState} (hl : coLookup st.sim.roCache w = none) :
    F.coTrackedHandler msgLen d keys m0 m1 (true, w) st =
      (F.coSimJointHandler msgLen d keys m0 m1 (true, w) (st.sim, st.idealUsed)).map
        fun ⟨r, sim', b'⟩ =>
          (r, ⟨sim', b', st.step + 1, (w, st.step) :: st.roSteps, st.otTarget⟩) := by
  simp [coTrackedHandler, hl]

private theorem coTrackedHandler_ot_active_eq {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 w : List Bool} {st : COTrackedState}
    (huf : st.sim.otUsed = false) (his : F.isElem (d, w) = true) :
    F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st =
      (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) (st.sim, st.idealUsed)).map
        fun ⟨r, sim', b'⟩ =>
          (r, ⟨sim', b', st.step + 1, st.roSteps,
            some (F.smul (d, a.val, w),
              F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))))⟩) := by
  simp [coTrackedHandler, huf, his]

private theorem runWith_coTrackedHandler_map {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {α : Type} (prog : FunctionOracleComp Bool α) (st : COTrackedState) :
    (ProbOracleComp.runWith (F.coTrackedHandler msgLen d keys m0 m1) prog st).map
        (fun (r, s') => (r, s'.toJoint)) =
      ProbOracleComp.runWith (F.coSimJointHandler msgLen d keys m0 m1) prog st.toJoint :=
  ProbOracleComp.runWith_map_state _ _ COTrackedState.toJoint (fun req s => by
    unfold coTrackedHandler COTrackedState.toJoint
    rw [PMF.map_comp]
    by_cases hq : req.1 <;> simp [hq, Function.comp_def, PMF.map_id']) prog st

private theorem coTracked_step_le {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} {α : Type} {prog : FunctionOracleComp Bool α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) {st st' : COTrackedState} {r : α}
    (hmem : (r, st') ∈
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d keys m0 m1) prog st).support) :
    st'.step ≤ st.step + Q :=
  ProbOracleComp.IsCostBounded.measure_runWith_le hQ _ (fun s => s.step) (fun req s _ _ h => by
    unfold coTrackedHandler at h
    by_cases hq : req.1 <;>
      · simp only [hq, ↓reduceIte, Bool.false_eq_true] at h; supp_cases h; exact le_rfl) hmem

private structure COTrackedInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : ZMod (F.order d)) (st : COTrackedState) : Prop where
  simInv : COSimInv st.toJoint
  stepLt : ∀ e ∈ st.roSteps, e.2 < st.step
  keysEq : st.roSteps.map Prod.fst = st.sim.roCache.map Prod.fst
  nodup : (st.roSteps.map Prod.fst).Nodup
  stepInj : ∀ e1 ∈ st.roSteps, ∀ e2 ∈ st.roSteps, e1.2 = e2.2 → e1 = e2
  otTargetNone : st.sim.otUsed = false → st.otTarget = none
  queriedPend : st.sim.otQueried = true → st.sim.pend0 = none ∨ st.sim.pend1 = none
  otTargetSpec : ∀ k0 k1, st.otTarget = some (k0, k1) →
    st.sim.otUsed = true ∧ k0 ≠ k1 ∧ F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
    F.wordSub d k0 k1 = F.encode d ((a * a) • F.generator d) ∧
    (∀ p, st.sim.pend0 = some p → p.1 = k0) ∧
    (∀ p, st.sim.pend1 = some p → p.1 = k1) ∧
    (st.sim.pend0 = none → (coLookup st.sim.roCache k0).isSome = true) ∧
    (st.sim.pend1 = none → (coLookup st.sim.roCache k1).isSome = true)
  otUsedNoTarget : st.sim.otUsed = true → st.otTarget = none →
    st.sim.pend0 = none ∧ st.sim.pend1 = none ∧ st.sim.otQueried = false
  unqueriedPendFresh : st.sim.otQueried = false →
    (∀ p, st.sim.pend0 = some p → coLookup st.sim.roCache p.1 = none) ∧
    (∀ p, st.sim.pend1 = some p → coLookup st.sim.roCache p.1 = none)

private theorem coTrackedInv_init (d : F.Desc) (a : ZMod (F.order d)) :
    COTrackedInv F d a coTrackedInit := by
  refine ⟨coSimInv_init, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [coTrackedInit]

private theorem coTrackedInv_roStep_meta {d : F.Desc} {a : ZMod (F.order d)} {st : COTrackedState}
    (hst : COTrackedInv F d a st) {w ans : List Bool} (hl : coLookup st.sim.roCache w = none) :
    (∀ e ∈ (w, st.step) :: st.roSteps, e.2 < st.step + 1) ∧
      ((w, st.step) :: st.roSteps).map Prod.fst = ((w, ans) :: st.sim.roCache).map Prod.fst ∧
      (((w, st.step) :: st.roSteps).map Prod.fst).Nodup ∧
      (∀ e1 ∈ (w, st.step) :: st.roSteps, ∀ e2 ∈ (w, st.step) :: st.roSteps,
        e1.2 = e2.2 → e1 = e2) := by
  have hnotin : w ∉ st.roSteps.map Prod.fst := by
    rw [hst.keysEq]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hl
  refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ Nat.lt_succ_self _)
      (fun h => Nat.lt_succ_of_lt (hst.stepLt e h)),
    by simp [hst.keysEq], by simp [hnotin, hst.nodup], fun e1 h1 e2 h2 heq => ?_⟩
  rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
  · rfl
  · exact absurd heq (hst.stepLt e2 h2').ne'
  · exact absurd heq (hst.stepLt e1 h1').ne
  · exact hst.stepInj e1 h1' e2 h2' heq

private theorem coTrackedHandler_inv_ro {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 w : List Bool} {st : COTrackedState} (hst : COTrackedInv F d a st)
    {r : List Bool} {st' : COTrackedState}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st).support) :
    COTrackedInv F d a st' := by
  simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨r0, sim', b'⟩, hjoin, he⟩
  cases he
  have hsim' := F.coSimJointHandler_inv_preserve (true, w) hst.simInv hjoin
  dsimp only [COTrackedState.toJoint] at hjoin
  cases hl : coLookup st.sim.roCache w with
  | some ans =>
    rw [F.coSimJointHandler_ro_some hl] at hjoin
    supp_cases hjoin
    exact { hst with
      simInv := hsim', stepLt := fun e he => Nat.lt_succ_of_lt (hst.stepLt e he),
      keysEq := by simpa [hl] using hst.keysEq, nodup := by simpa [hl] using hst.nodup,
      stepInj := by simpa [hl] using hst.stepInj }
  | none =>
    dsimp only [Option.isNone_none, ↓reduceIte]
    rcases coSimJointHandler_ro_none_cases st.sim w with hcond | ⟨hcond, c, ct, hp⟩
    · rw [F.coSimJointHandler_ro_fresh hl hcond] at hjoin
      supp_cases hjoin
      obtain ⟨h1, h2, h3, h4⟩ := F.coTrackedInv_roStep_meta hst hl
      refine ⟨hsim', h1, h2, h3, h4, hst.otTargetNone, hst.queriedPend, fun k0 k1 ht => ?_,
        hst.otUsedNoTarget, fun hqf => ?_⟩
      · obtain ⟨hu, hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩ := hst.otTargetSpec k0 k1 ht
        exact ⟨hu, hne, he0, he1, hsub, fp0, fp1,
          fun h => coLookup_isSome_cons_of_isSome (fc0 h),
          fun h => coLookup_isSome_cons_of_isSome (fc1 h)⟩
      · rcases hcond with hcf | hmiss
        · have huf : st.sim.otUsed = false := by cases h' : st.sim.otUsed <;> simp_all
          obtain ⟨hn0, hn1, _⟩ := hst.simInv.unused huf
          dsimp only [COTrackedState.toJoint] at hn0 hn1
          exact ⟨by simp [hn0], by simp [hn1]⟩
        · obtain ⟨hne0, hne1⟩ := (coPendHit_eq_none_iff st.sim w).mp hmiss
          exact ⟨fun p hp => (coLookup_cons_of_ne (hne0 p hp).symm _ _).trans
              ((hst.unqueriedPendFresh hqf).1 p hp),
            fun p hp => (coLookup_cons_of_ne (hne1 p hp).symm _ _).trans
              ((hst.unqueriedPendFresh hqf).2 p hp)⟩
    · have hu : st.sim.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
      rw [F.coSimJointHandler_ro_hit hl hcond hp] at hjoin
      supp_cases hjoin
      obtain ⟨h1, h2, h3, h4⟩ := F.coTrackedInv_roStep_meta hst hl
      refine ⟨hsim', h1, h2, h3, h4, by simp [hu], by cases c <;> simp, fun k0 k1 ht => ?_,
        fun _ hnt => ?_, by simp⟩
      · obtain ⟨_, hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩ := hst.otTargetSpec k0 k1 ht
        cases c
        · have hp0 := (coPendHit_eq_some_false_iff st.sim w ct).mp hp
          exact ⟨hu, hne, he0, he1, hsub, by simp, fp1,
            fun _ => by simp [← fp0 _ hp0], fun h => coLookup_isSome_cons_of_isSome (fc1 h)⟩
        · have hp1 := ((coPendHit_eq_some_true_iff st.sim w ct).mp hp).2
          exact ⟨hu, hne, he0, he1, hsub, fp0, by simp,
            fun h => coLookup_isSome_cons_of_isSome (fc0 h), fun _ => by simp [← fp1 _ hp1]⟩
      · have ⟨hn0, hn1, _⟩ := hst.otUsedNoTarget hu hnt
        simp [coPendHit, hn0, hn1] at hp

private theorem coTrackedHandler_inv_ot {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 w : List Bool} {st : COTrackedState} (hst : COTrackedInv F d a st)
    {r : List Bool} {st' : COTrackedState}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).support) :
    COTrackedInv F d a st' := by
  simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨_, _, _⟩, hjoin, he⟩
  cases he
  have hsim' := F.coSimJointHandler_inv_preserve (false, w) hst.simInv hjoin
  dsimp only [COTrackedState.toJoint] at hjoin
  by_cases hu : st.sim.otUsed = true
  · rw [F.coSimJointHandler_ot_used hu] at hjoin
    supp_cases hjoin
    exact { hst with
      simInv := hsim', stepLt := fun e he => Nat.lt_succ_of_lt (hst.stepLt e he),
      otTargetNone := by simp [hu], otTargetSpec := by simpa [hu] using hst.otTargetSpec,
      otUsedNoTarget := by simpa [hu] using hst.otUsedNoTarget }
  · have huf : st.sim.otUsed = false := Bool.eq_false_iff.mpr hu
    by_cases his : F.isElem (d, w) = true
    · obtain ⟨hne, he0, he1, hsub⟩ := F.wordSub_coSenderKey_eq ha his
      let k0 := F.smul (d, a.val, w)
      let k1 := F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))
      simp only [huf, Bool.not_false, his, Bool.and_self, ↓reduceIte,
        coKeysOfExp_publicKey, ofBits_coKeysOfExp_secretKey]
      have hk0 : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w) = k0 := by simp [k0]
      have hk1 : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
          F.wordSub d w (F.coKeysOfExp d a).publicKey) = k1 := by simp [k1]
      have hot {p0 p1 : Option (List Bool × List Bool)} {q b' : Bool}
          (hsim : COSimInv (⟨st.sim.roCache, true, p0, p1, q⟩, b'))
          (hqp : q = true → p0 = none ∨ p1 = none := by simp)
          (hp0 : ∀ p, p0 = some p → p.1 = k0 := by simp [k0])
          (hp1 : ∀ p, p1 = some p → p.1 = k1 := by simp [k1])
          (hc0 : p0 = none → (coLookup st.sim.roCache k0).isSome = true := by simp)
          (hc1 : p1 = none → (coLookup st.sim.roCache k1).isSome = true := by simp)
          (hf : q = false → (∀ p, p0 = some p → coLookup st.sim.roCache p.1 = none) ∧
            (∀ p, p1 = some p → coLookup st.sim.roCache p.1 = none) := by simp) :
          COTrackedInv F d a ⟨⟨st.sim.roCache, true, p0, p1, q⟩, b', st.step + 1, st.roSteps,
            some (k0, k1)⟩ :=
        ⟨hsim, fun e he => Nat.lt_succ_of_lt (hst.stepLt e he), hst.keysEq, hst.nodup,
          hst.stepInj, by simp, hqp, fun _ _ ht => by
            rcases Option.some.inj ht with ⟨rfl, rfl⟩
            exact ⟨rfl, hne, he0, he1, hsub, hp0, hp1, hc0, hc1⟩, by simp, hf⟩
      cases hl0 : coLookup st.sim.roCache k0 <;> cases hl1 : coLookup st.sim.roCache k1
      · rw [F.coSimJointHandler_ot_none_none huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at hjoin
        supp_cases hjoin
        exact hot hsim' (hf := fun _ => ⟨by simp [k0, hl0], by simp [k1, hl1]⟩)
      · rw [F.coSimJointHandler_ot_none_some huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at hjoin
        supp_cases hjoin
        exact hot hsim' (hc1 := fun _ => by simp [hl1])
      · rw [F.coSimJointHandler_ot_some_none huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at hjoin
        supp_cases hjoin
        exact hot hsim' (hc0 := fun _ => by simp [hl0])
      · rw [F.coSimJointHandler_ot_some_some huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at hjoin
        supp_cases hjoin
        exact hot hsim' (hc0 := fun _ => by simp [hl0]) (hc1 := fun _ => by simp [hl1])
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      rw [F.coSimJointHandler_ot_invalid huf hisf] at hjoin
      supp_cases hjoin
      exact ⟨hsim', fun e he => Nat.lt_succ_of_lt (hst.stepLt e he), hst.keysEq, hst.nodup,
        hst.stepInj, by simp, by simp,
        fun _ _ ht => by simp [huf, hisf, hst.otTargetNone huf] at ht,
        fun _ _ => ⟨rfl, rfl, (hst.simInv.unused huf).2.2⟩, fun _ => ⟨by simp, by simp⟩⟩

private theorem coTrackedHandler_inv_preserve {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (q : Bool × List Bool) {st : COTrackedState}
    (hst : COTrackedInv F d a st) {r : List Bool} {st' : COTrackedState}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support) :
    COTrackedInv F d a st' := by
  rcases q with ⟨_ | _, w⟩
  · exact F.coTrackedHandler_inv_ot ha hst hmem
  · exact F.coTrackedHandler_inv_ro hst hmem

/-! ### Pair-index compatibility and anti-monotonicity -/

private theorem roSteps_fst_inj {l : List (List Bool × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {e1 e2 : List Bool × ℕ} (h1 : e1 ∈ l) (h2 : e2 ∈ l) (heq : e1.1 = e2.1) : e1 = e2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd ⟨e2, h2', heq.symm⟩ hnd.1
    · exact absurd ⟨e1, h1', heq⟩ hnd.1
    · exact ih hnd.2 h1' h2'

private structure COPairOk (idx0 idx1 : ℕ) (t : COTrackedState) : Prop where
  ne : idx0 ≠ idx1
  keyOfIdx0 : ∀ k0 k1, t.otTarget = some (k0, k1) → ∀ e ∈ t.roSteps, e.2 = idx0 → e.1 = k0
  keyOfIdx1 : ∀ k0 k1, t.otTarget = some (k0, k1) → ∀ e ∈ t.roSteps, e.2 = idx1 → e.1 = k1
  idxOfKey0 : ∀ k0 k1, t.otTarget = some (k0, k1) → ∀ e ∈ t.roSteps, e.1 = k0 → e.2 = idx0
  idxOfKey1 : ∀ k0 k1, t.otTarget = some (k0, k1) → ∀ e ∈ t.roSteps, e.1 = k1 → e.2 = idx1

private theorem COPairOk.mono {idx0 idx1 : ℕ} {t t' : COTrackedState}
    (hok : COPairOk idx0 idx1 t')
    (ht : ∀ k0 k1, t.otTarget = some (k0, k1) → t'.otTarget = some (k0, k1))
    (hs : ∀ e ∈ t.roSteps, e ∈ t'.roSteps) : COPairOk idx0 idx1 t :=
  ⟨hok.ne, fun k0 k1 h e he => hok.keyOfIdx0 k0 k1 (ht k0 k1 h) e (hs e he),
    fun k0 k1 h e he => hok.keyOfIdx1 k0 k1 (ht k0 k1 h) e (hs e he),
    fun k0 k1 h e he => hok.idxOfKey0 k0 k1 (ht k0 k1 h) e (hs e he),
    fun k0 k1 h e he => hok.idxOfKey1 k0 k1 (ht k0 k1 h) e (hs e he)⟩

private theorem coTrackedHandler_antiMono {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    {m0 m1 : List Bool} {idx0 idx1 : ℕ} (q : Bool × List Bool) {st : COTrackedState}
    (hst : COTrackedInv F d a st) {r : List Bool} {st' : COTrackedState}
    (hmem : (r, st') ∈
      (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 q st).support)
    (hok : COPairOk idx0 idx1 st') : COPairOk idx0 idx1 st := by
  rcases q with ⟨_ | _, w⟩
  · simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨_, _, _⟩, _, he⟩; cases he
    refine hok.mono (fun k0 k1 ht => ?_) fun _ h => h
    have hu : st.sim.otUsed = true := by
      by_contra huf; rw [hst.otTargetNone (Bool.eq_false_iff.mpr huf)] at ht; cases ht
    simpa [hu] using ht
  · simp only [coTrackedHandler, ↓reduceIte, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨_, _, _⟩, _, he⟩; cases he
    exact hok.mono (fun _ _ h => h) fun e he => by split_ifs <;> simp [he]

private theorem runWith_coTracked_antiMono {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ} {α : Type}
    (prog : FunctionOracleComp Bool α) {st : COTrackedState} (hst : COTrackedInv F d a st)
    {r : α} {st' : COTrackedState}
    (hmem : (r, st') ∈
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog st).support)
    (hok : COPairOk idx0 idx1 st') : COPairOk idx0 idx1 st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure x =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact hok
  | sample_bind m k ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨x, _, hx⟩; exact ih x hst hx
  | query_bind req k ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨r0, st0⟩, hr0, hrest⟩
    exact F.coTrackedHandler_antiMono req hst hr0
      (ih r0 (F.coTrackedHandler_inv_preserve ha req hst hr0) hrest)

private theorem coBad_exists_pair {d : F.Desc} {a : ZMod (F.order d)} {st : COTrackedState}
    (hst : COTrackedInv F d a st) (hbad : coBad st.sim) :
    ∃ k0 k1 idx0 idx1, idx0 < st.step ∧ idx1 < st.step ∧
      st.otTarget = some (k0, k1) ∧
      F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
      F.wordSub d k0 k1 = F.encode d ((a * a) • F.generator d) ∧
      (k0, idx0) ∈ st.roSteps ∧ (k1, idx1) ∈ st.roSteps ∧
      COPairOk idx0 idx1 st := by
  rcases hbad with ⟨hu, hdisj⟩
  obtain ⟨k0, k1, ht⟩ : ∃ k0 k1, st.otTarget = some (k0, k1) := by
    cases ht : st.otTarget with
    | some p => exact ⟨p.1, p.2, rfl⟩
    | none =>
      have ⟨hn0, hn1, hqf⟩ := hst.otUsedNoTarget hu ht
      rcases hdisj with ⟨_, _, hqt⟩ | ⟨p0, hp0, _⟩ | ⟨p1, hp1, _⟩ <;> simp_all
  obtain ⟨_, hne, he0, he1, hsub, fp0, fp1, fc0, fc1⟩ := hst.otTargetSpec k0 k1 ht
  have ⟨hc0, hc1⟩ : (coLookup st.sim.roCache k0).isSome = true ∧
      (coLookup st.sim.roCache k1).isSome = true := by
    rcases hdisj with ⟨hp0, hp1, _⟩ | ⟨p0, hp0, hmem0⟩ | ⟨p1, hp1, hmem1⟩
    · exact ⟨fc0 hp0, fc1 hp1⟩
    · have hqt : st.sim.otQueried = true := Bool.eq_true_of_not_eq_false fun hqf => by
        rw [(hst.unqueriedPendFresh hqf).1 p0 hp0] at hmem0; cases hmem0
      exact ⟨by simpa [fp0 p0 hp0] using hmem0,
        fc1 ((hst.queriedPend hqt).resolve_left (by simp [hp0]))⟩
    · have hqt : st.sim.otQueried = true := Bool.eq_true_of_not_eq_false fun hqf => by
        rw [(hst.unqueriedPendFresh hqf).2 p1 hp1] at hmem1; cases hmem1
      exact ⟨fc0 ((hst.queriedPend hqt).resolve_right (by simp [hp1])),
        by simpa [fp1 p1 hp1] using hmem1⟩
  rw [coLookup_isSome_iff_mem_map_fst, ← hst.keysEq, List.mem_map] at hc0 hc1
  rcases hc0 with ⟨e0, he0m, hk0e⟩; rcases hc1 with ⟨e1, he1m, hk1e⟩
  have hneIdx : e0.2 ≠ e1.2 := fun heq => hne (hk0e.symm.trans (congrArg Prod.fst
    (hst.stepInj e0 he0m e1 he1m heq) |>.trans hk1e))
  refine ⟨k0, k1, e0.2, e1.2, hst.stepLt e0 he0m, hst.stepLt e1 he1m, ht, he0, he1, hsub,
    by cases e0; simpa using hk0e ▸ he0m, by cases e1; simpa using hk1e ▸ he1m, hneIdx,
    fun k0' k1' ht' e he h => ?_, fun k0' k1' ht' e he h => ?_,
    fun k0' k1' ht' e he h => ?_, fun k0' k1' ht' e he h => ?_⟩ <;>
    (rw [ht, Option.some.injEq, Prod.mk.injEq] at ht'; rcases ht' with ⟨rfl, rfl⟩)
  · exact hk0e ▸ congrArg Prod.fst (hst.stepInj e he e0 he0m h)
  · exact hk1e ▸ congrArg Prod.fst (hst.stepInj e he e1 he1m h)
  · exact congrArg Prod.snd (roSteps_fst_inj hst.nodup he he0m (h.trans hk0e.symm))
  · exact congrArg Prod.snd (roSteps_fst_inj hst.nodup he he1m (h.trans hk1e.symm))

/-! ### Stepwise coupling between `coTrackedHandler` and `coCutStep` -/

private structure COSlotMatch (idx : ℕ) (t : COTrackedState)
    (cap ans : Option (List Bool)) : Prop where
  capEq : ∀ w, (w, idx) ∈ t.roSteps → cap = some w
  ansSome : t.sim.otUsed = false → ∀ w, (w, idx) ∈ t.roSteps → ans = coLookup t.sim.roCache w
  ansNone : t.sim.otUsed = false → (∀ e ∈ t.roSteps, e.2 ≠ idx) → ans = none

private theorem COSlotMatch.of_otUsed {idx : ℕ} {t t' : COTrackedState}
    {cap ans ans' : Option (List Bool)} (h : COSlotMatch idx t cap ans)
    (hro : t'.roSteps = t.roSteps) (hu : t'.sim.otUsed = true) :
    COSlotMatch idx t' cap ans' :=
  ⟨fun w hw => h.capEq w (hro ▸ hw), by simp [hu], by simp [hu]⟩

private theorem COSlotMatch.roHit {d : F.Desc} {a : ZMod (F.order d)} {idx : ℕ}
    {t t' : COTrackedState} {cap ans ans' : Option (List Bool)} {k : List Bool} {b : Bool}
    (hst : COTrackedInv F d a t) (h : COSlotMatch idx t cap ans) (hb : b = true ↔ t.step = idx)
    (hro : t'.roSteps = (k, t.step) :: t.roSteps) (hu : t'.sim.otUsed = true) :
    COSlotMatch idx t' (if b then some k else cap) ans' :=
  ⟨fun w hw => by
    rcases List.mem_cons.mp (hro ▸ hw) with heq | he'
    · cases heq; simp [hb.mpr rfl]
    · simp [Bool.eq_false_iff.mpr fun h' => (hst.stepLt _ he').ne' (hb.mp h'), h.capEq w he'],
   by simp [hu], by simp [hu]⟩

private theorem COSlotMatch.roFresh {d : F.Desc} {a : ZMod (F.order d)} {idx : ℕ}
    {t : COTrackedState} {c : COCutState} {cap ao : Option (List Bool)} {w ans : List Bool}
    {b : Bool} (hst : COTrackedInv F d a t) (huEq : c.otUsed = t.sim.otUsed)
    (hl : coLookup t.sim.roCache w = none) (h : COSlotMatch idx t cap ao)
    (hb : b = true ↔ t.step = idx) :
    COSlotMatch idx
      ⟨{ t.sim with roCache := (w, ans) :: t.sim.roCache },
        t.idealUsed, t.step + 1, (w, t.step) :: t.roSteps, t.otTarget⟩
      (if b then some w else cap) (if b && !c.otUsed then some ans else ao) := by
  have hnotin : w ∉ t.roSteps.map Prod.fst := by
    rw [hst.keysEq]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hl
  refine ⟨fun u hu => ?_, fun huf u hu => ?_, fun huf hall => ?_⟩
  · rcases List.mem_cons.mp hu with heq | he'
    · cases heq; simp [hb.mpr rfl]
    · simp [Bool.eq_false_iff.mpr fun h' => (hst.stepLt _ he').ne' (hb.mp h'), h.capEq u he']
  · rcases List.mem_cons.mp hu with heq | he'
    · cases heq; simp [hb.mpr rfl, huEq.trans huf]
    · have hne : u ≠ w := fun heq => hnotin (heq ▸ List.mem_map_of_mem he')
      simp [Bool.eq_false_iff.mpr fun h' => (hst.stepLt _ he').ne' (hb.mp h'),
        h.ansSome huf u he', coLookup_cons_of_ne hne]
  · have hbf : b = false :=
      Bool.eq_false_iff.mpr fun h' => hall (w, t.step) (List.mem_cons_self ..) (hb.mp h')
    simp [hbf, h.ansNone huf fun e he => hall e (List.mem_cons_of_mem _ he)]

private theorem COSlotMatch.ans_eq_coLookup {d : F.Desc} {a : ZMod (F.order d)} {idx : ℕ}
    {t : COTrackedState} {cap ans : Option (List Bool)} {k : List Bool}
    (hst : COTrackedInv F d a t) (h : COSlotMatch idx t cap ans) (huf : t.sim.otUsed = false)
    (he : ∀ e ∈ t.roSteps, e.2 = idx → e.1 = k) (hk : ∀ e ∈ t.roSteps, e.1 = k → e.2 = idx) :
    ans = coLookup t.sim.roCache k := by
  cases hcol : coLookup t.sim.roCache k with
  | none =>
    have hnotin : k ∉ t.roSteps.map Prod.fst := by
      rw [hst.keysEq]; exact (coLookup_none_iff_not_mem_map_fst _ _).mp hcol
    exact h.ansNone huf fun e hem heidx => hnotin (he e hem heidx ▸ List.mem_map_of_mem hem)
  | some _ =>
    have hmem : k ∈ t.roSteps.map Prod.fst := by
      rw [hst.keysEq, ← coLookup_isSome_iff_mem_map_fst, hcol]; rfl
    rcases List.mem_map.mp hmem with ⟨e, hem, rfl⟩
    rw [h.ansSome huf e.1 ((hk e hem rfl) ▸ hem), hcol]

private structure COCutMatch (idx0 idx1 : ℕ) (t : COTrackedState) (c : COCutState) : Prop where
  stepEq : c.step = t.step
  cacheEq : c.roCache = t.sim.roCache
  otUsedEq : c.otUsed = t.sim.otUsed
  otQueriedEq : c.otQueried = t.sim.otQueried
  ct0Eq : t.sim.otQueried = false → c.ct0 = t.sim.pend0.map Prod.snd
  ct1Eq : t.sim.otQueried = false → c.ct1 = t.sim.pend1.map Prod.snd
  slot0 : COSlotMatch idx0 t c.cap0 c.ans0
  slot1 : COSlotMatch idx1 t c.cap1 c.ans1

private theorem coCutMatch_init (idx0 idx1 : ℕ) :
    COCutMatch idx0 idx1 coTrackedInit COCutState.init :=
  ⟨rfl, rfl, rfl, rfl, by simp [coTrackedInit, COCutState.init],
    by simp [coTrackedInit, COCutState.init],
    ⟨by simp [coTrackedInit], by simp [coTrackedInit], by simp [COCutState.init]⟩,
    ⟨by simp [coTrackedInit], by simp [coTrackedInit], by simp [COCutState.init]⟩⟩

private theorem tsum_map_le_map {α β γ : Type*} (μ : PMF α) (ft : α → β) (fc : α → γ)
    (f : β → ENNReal) (g : γ → ENNReal) (h : ∀ x ∈ μ.support, f (ft x) ≤ g (fc x)) :
    (∑' b, (μ.map ft) b * f b) ≤ (∑' c, (μ.map fc) c * g c) := by
  rw [Cslib.Probability.PMF.tsum_map_mul, Cslib.Probability.PMF.tsum_map_mul]
  exact PMF.tsum_mul_mono_support μ h

private theorem COCutMatch.step_succ {idx0 idx1 : ℕ} {t : COTrackedState} {c : COCutState}
    (hm : COCutMatch idx0 idx1 t c) :
    COCutMatch idx0 idx1 { t with step := t.step + 1 } { c with step := c.step + 1 } :=
  ⟨by simp [hm.stepEq], hm.cacheEq, hm.otUsedEq, hm.otQueriedEq, hm.ct0Eq, hm.ct1Eq,
    ⟨hm.slot0.capEq, hm.slot0.ansSome, hm.slot0.ansNone⟩,
    ⟨hm.slot1.capEq, hm.slot1.ansSome, hm.slot1.ansNone⟩⟩

private theorem coCutMatch_roFresh {d : F.Desc} {a : ZMod (F.order d)}
    {w ans : List Bool} {idx0 idx1 : ℕ} {t : COTrackedState} {c : COCutState}
    (hst : COTrackedInv F d a t) (hm : COCutMatch idx0 idx1 t c)
    (hl : coLookup t.sim.roCache w = none) (hneIdx : idx0 ≠ idx1) :
    let t' : COTrackedState :=
      ⟨{ t.sim with roCache := (w, ans) :: t.sim.roCache },
        t.idealUsed, t.step + 1, (w, t.step) :: t.roSteps, t.otTarget⟩
    let c' : COCutState := { c with
      step := c.step + 1, roCache := (w, ans) :: c.roCache,
      ans0 := if (c.step == idx0) && !c.otUsed then some ans else c.ans0,
      ans1 := if !(c.step == idx0) && (c.step == idx1) && !c.otUsed then some ans else c.ans1,
      cap0 := if c.step == idx0 then some w else c.cap0,
      cap1 := if !(c.step == idx0) && (c.step == idx1) then some w else c.cap1 }
    COCutMatch idx0 idx1 t' c' :=
  ⟨by simp [hm.stepEq], by simp [hm.cacheEq], hm.otUsedEq, hm.otQueriedEq, hm.ct0Eq, hm.ct1Eq,
    hm.slot0.roFresh F hst hm.otUsedEq hl (by simp [hm.stepEq]),
    hm.slot1.roFresh F hst hm.otUsedEq hl (by
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, hm.stepEq]
      exact ⟨And.right, fun h => ⟨h ▸ hneIdx.symm, h⟩⟩)⟩

private def COStepCoupled (F : DecodablePrimeOrderGroupFamily) (msgLen : ℕ) (d : F.Desc)
    (a : ZMod (F.order d)) (m0 m1 : List Bool) (idx0 idx1 : ℕ)
    [DecidablePred (COPairOk idx0 idx1)] (st : COTrackedState) (c : COCutState)
    (req : Bool × List Bool) : Prop :=
  ∀ (f : List Bool × COTrackedState → ENNReal) (g : List Bool × COCutState → ENNReal),
    (∀ r t' c', COTrackedInv F d a t' → COPairOk idx0 idx1 t' →
      COCutMatch idx0 idx1 t' c' → f (r, t') ≤ g (r, c')) →
    (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
        (if COPairOk idx0 idx1 p.2 then f p else 0)) ≤
      (∑' q, ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) q * g q)

end

section Coupling

variable {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)} {m0 m1 : List Bool} {idx0 idx1 : ℕ}
  [DecidablePred (COPairOk idx0 idx1)] {st : COTrackedState} {c : COCutState}

private theorem coStepCoupled_of_notOk {req : Bool × List Bool}
    (hnot : ∀ p ∈ (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st).support,
      ¬ COPairOk idx0 idx1 p.2) :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c req := fun _ _ _ =>
  (PMF.tsum_mul_eq_const_of_support _ (c := 0) fun p hp => by simp [hnot p hp]).le.trans bot_le

private theorem coStepCoupled_of_map (ha : a ≠ 0) {req : Bool × List Bool}
    (hst : COTrackedInv F d a st) {γ : Type*} (ρ : PMF γ)
    {ft : γ → List Bool × COTrackedState} {fc : γ → List Bool × COCutState}
    (htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st = ρ.map ft)
    (hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) = ρ.map fc)
    (hm : ∀ x ∈ ρ.support, COPairOk idx0 idx1 (ft x).2 →
      (fc x).1 = (ft x).1 ∧ COCutMatch idx0 idx1 (ft x).2 (fc x).2) :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c req := fun f g hstep => by
  rw [htr, hcu]
  refine tsum_map_le_map ρ ft fc _ g fun x hx => ?_
  split_ifs with hok
  · have hmem := htr ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hm x hx hok
    have hs := hstep (ft x).1 (ft x).2 (fc x).2
      (F.coTrackedHandler_inv_preserve ha req hst hmem) hok h2
    rw [Prod.mk.eta, ← h1, Prod.mk.eta] at hs; exact hs
  · exact bot_le

private theorem coStepCoupled_of_pure (ha : a ≠ 0) {req : Bool × List Bool}
    (hst : COTrackedInv F d a st) (ans : List Bool) (t' : COTrackedState) (c' : COCutState)
    (htr : F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st = PMF.pure (ans, t'))
    (hcu : ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req c) = PMF.pure (ans, c'))
    (hm' : COPairOk idx0 idx1 t' → COCutMatch idx0 idx1 t' c') :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c req :=
  F.coStepCoupled_of_map ha hst (PMF.pure ())
    (ft := fun _ => (ans, t')) (fc := fun _ => (ans, c'))
    (by simpa [PMF.pure_map] using htr)
    (by simpa [PMF.pure_map] using hcu) fun _ _ hok => ⟨rfl, hm' hok⟩

private theorem coTracked_coCut_roFresh_le (ha : a ≠ 0) {w : List Bool}
    (hneIdx : idx0 ≠ idx1) (hst : COTrackedInv F d a st) (hm : COCutMatch idx0 idx1 st c)
    (hl : coLookup st.sim.roCache w = none)
    (hnot : (st.sim.otUsed && !st.sim.otQueried) = false ∨ coPendHit st.sim w = none)
    (hc : (c.otUsed && !c.otQueried) = false ∨ (c.step ≠ idx0 ∧ c.step ≠ idx1) ∨
      (c.ct0 = none ∧ c.ct1 = none)) :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c (true, w) := by
  refine F.coStepCoupled_of_map ha hst (BitString.uniformList msgLen)
    (ft := fun ans => (ans, ⟨{ st.sim with roCache := (w, ans) :: st.sim.roCache },
      st.idealUsed, st.step + 1, (w, st.step) :: st.roSteps, st.otTarget⟩))
    (fc := fun ans => (ans, { c with
      step := c.step + 1, roCache := (w, ans) :: c.roCache,
      ans0 := if (c.step == idx0) && !c.otUsed then some ans else c.ans0,
      ans1 := if !(c.step == idx0) && (c.step == idx1) && !c.otUsed then some ans else c.ans1,
      cap0 := if c.step == idx0 then some w else c.cap0,
      cap1 := if !(c.step == idx0) && (c.step == idx1) then some w else c.cap1 }))
    (by rw [F.coTrackedHandler_ro_none_eq hl, F.coSimJointHandler_ro_fresh hl hnot]
        simp [pmf_norm]) ?_
    fun _ _ _ => ⟨rfl, F.coCutMatch_roFresh hst hm hl hneIdx⟩
  simp only [coCutStep, ↓reduceIte, coCutROStep, hm.cacheEq ▸ hl, Option.elim_none]
  rcases hc with hcond | ⟨hn0, hn1⟩ | ⟨hct0, hct1⟩
  · by_cases h0 : c.step == idx0 <;> by_cases h1 : c.step == idx1 <;>
      simp [coCutROAt, hcond, h0, h1, BitString.eval_sampleList, pmf_norm]
  · simp [beq_false_of_ne hn0, beq_false_of_ne hn1, BitString.eval_sampleList, pmf_norm]
  · by_cases h0 : c.step == idx0 <;> by_cases h1 : c.step == idx1 <;>
      by_cases hu : c.otUsed <;> by_cases hq : c.otQueried <;>
      simp [coCutROAt, hct0, hct1, h0, h1, hu, hq, BitString.eval_sampleList, pmf_norm]

private theorem coTracked_coCut_step_ro_active_k (isZero : Bool) (ha : a ≠ 0)
    {k0 k1 : List Bool} (hneIdx : idx0 ≠ idx1)
    (hmLen : (if isZero then m0 else m1).length = msgLen)
    (hst : COTrackedInv F d a st) (hm : COCutMatch idx0 idx1 st c)
    (hl : coLookup st.sim.roCache (if isZero then k0 else k1) = none)
    (hcond : (st.sim.otUsed && !st.sim.otQueried) = true)
    (ht : st.otTarget = some (k0, k1))
    (hs : st.step = if isZero then idx0 else idx1) :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c (true, if isZero then k0 else k1) := by
  obtain ⟨hu, hqf⟩ : st.sim.otUsed = true ∧ st.sim.otQueried = false := by simpa using hcond
  obtain ⟨_, hne, _, _, _, fp0, fp1, fc0, fc1⟩ := hst.otTargetSpec k0 k1 ht
  set k := if isZero then k0 else k1
  set m := if isZero then m0 else m1
  obtain ⟨ct, hhit⟩ : ∃ ct, coPendHit st.sim k = some (!isZero, ct) := by
    cases isZero
    · rcases h1 : st.sim.pend1 with _ | p1
      · exact absurd (fc1 h1) (by simpa [k] using congrArg Option.isSome hl)
      · exact ⟨p1.2, coPendHit_of_pend1 (fun p0 h0 h => hne (h.trans (fp0 p0 h0)).symm)
          (h1.trans (congrArg some (Prod.ext (fp1 p1 h1) rfl)))⟩
    · rcases h0 : st.sim.pend0 with _ | p0
      · exact absurd (fc0 h0) (by simpa [k] using congrArg Option.isSome hl)
      · exact ⟨p0.2, coPendHit_of_pend0 (h0.trans (congrArg some (Prod.ext (fp0 p0 h0) rfl)))⟩
  have hct_eq : (if isZero then c.ct0 else c.ct1) = some ct := by
    cases isZero
    · simp [hm.ct1Eq hqf, ((coPendHit_eq_some_true_iff st.sim k ct).mp hhit).2]
    · simp [hm.ct0Eq hqf, (coPendHit_eq_some_false_iff st.sim k ct).mp hhit]
  have hbf : st.idealUsed = false := hst.simInv.queriedEq.symm.trans hqf
  refine F.coStepCoupled_of_pure ha hst (BitString.listXor msgLen [ct, m])
    ⟨⟨(k, BitString.listXor msgLen [ct, m]) :: st.sim.roCache, true,
      if isZero then none else st.sim.pend0, if isZero then st.sim.pend1 else none, true⟩,
      true, st.step + 1, (k, st.step) :: st.roSteps, st.otTarget⟩
    { c with
      step := c.step + 1, roCache := (k, BitString.listXor msgLen [ct, m]) :: c.roCache,
      otQueried := true,
      cap0 := if isZero then some k else c.cap0, cap1 := if isZero then c.cap1 else some k }
    (by rw [F.coTrackedHandler_ro_none_eq hl, F.coSimJointHandler_ro_hit hl hcond hhit]
        cases isZero <;> simp [hu, hbf, m,
          List.take_of_length_le (by simpa [m] using hmLen.le), pmf_norm])
    (by have hcut_ro : coCutROStep msgLen idx0 idx1 m0 m1 k c =
            coCutROAt msgLen m k c (if isZero then c.ct0 else c.ct1) isZero := by
          cases isZero <;> simp [coCutROStep, hm.cacheEq, hl, hm.stepEq, hs, hneIdx.symm, m]
        simp only [coCutStep, ↓reduceIte, hcut_ro, coCutROAt, hm.otUsedEq, hm.otQueriedEq, hu, hqf,
          Bool.not_false, Bool.and_self, hct_eq, Option.elim_some, ProbComp.eval_pure])
    fun _ => ⟨by simp [hm.stepEq], by simp [hm.cacheEq], hm.otUsedEq.trans hu, rfl,
      by simp, by simp,
      hm.slot0.roHit F hst (by cases isZero <;> simp [hs, hneIdx.symm]) rfl rfl,
      by cases isZero
         · simpa using hm.slot1.roHit F hst (b := true) (by simp [hs]) rfl rfl
         · simpa using hm.slot1.roHit F hst (b := false) (by simp [hs, hneIdx]) rfl rfl⟩

private theorem coTracked_coCut_step_ro_le (ha : a ≠ 0) {w : List Bool}
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    (hst : COTrackedInv F d a st) (hm : COCutMatch idx0 idx1 st c) :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c (true, w) := by
  cases hl : coLookup st.sim.roCache w with
  | some ans =>
    exact F.coStepCoupled_of_pure ha hst ans { st with step := st.step + 1 }
      { c with step := c.step + 1 }
      (by simp [coTrackedHandler, COTrackedState.toJoint, hl, F.coSimJointHandler_ro_some hl,
        pmf_norm])
      (by simp [coCutStep, coCutROStep, hm.cacheEq ▸ hl])
      fun _ => hm.step_succ
  | none =>
    by_cases hcond : st.sim.otUsed && !st.sim.otQueried
    · have hu : st.sim.otUsed = true := ((Bool.and_eq_true _ _).mp hcond).1
      cases ht0 : st.otTarget with
      | none =>
        have ⟨hn0, hn1, hqf⟩ := hst.otUsedNoTarget hu ht0
        have hmiss : coPendHit st.sim w = none := (coPendHit_eq_none_iff st.sim w).mpr
          ⟨fun _ h => by simp [hn0] at h, fun _ h => by simp [hn1] at h⟩
        exact F.coTracked_coCut_roFresh_le ha hneIdx hst hm hl (Or.inr hmiss)
          (Or.inr (Or.inr ⟨by simpa [hn0] using hm.ct0Eq hqf, by simpa [hn1] using hm.ct1Eq hqf⟩))
      | some pk =>
        rcases pk with ⟨k0, k1⟩
        have hmem_ro : ∀ p ∈
            (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 (true, w) st).support,
            (w, st.step) ∈ p.2.roSteps ∧ p.2.otTarget = some (k0, k1) := fun p hp => by
          simp only [coTrackedHandler, ↓reduceIte, hl, Option.isNone_none,
            PMF.mem_support_map_iff] at hp
          rcases hp with ⟨⟨_, _, _⟩, _, he⟩
          cases he
          exact ⟨List.mem_cons_self .., ht0⟩
        have hnotOk (h : ∀ p, (w, st.step) ∈ p.roSteps → p.otTarget = some (k0, k1) →
            ¬COPairOk idx0 idx1 p) :
            COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c (true, w) :=
          F.coStepCoupled_of_notOk fun p hp => h p.2 (hmem_ro p hp).1 (hmem_ro p hp).2
        by_cases hwk0 : w = k0
        · subst hwk0
          by_cases hs0 : st.step = idx0
          · exact F.coTracked_coCut_step_ro_active_k true ha hneIdx hm0 hst hm hl hcond ht0 hs0
          · exact hnotOk fun _ h1 h2 hok => hs0 (hok.idxOfKey0 w k1 h2 _ h1 rfl)
        · by_cases hwk1 : w = k1
          · subst hwk1
            by_cases hs1 : st.step = idx1
            · exact F.coTracked_coCut_step_ro_active_k false ha hneIdx hm1 hst hm hl hcond ht0 hs1
            · exact hnotOk fun _ h1 h2 hok => hs1 (hok.idxOfKey1 k0 w h2 _ h1 rfl)
          · by_cases hs0 : st.step = idx0
            · exact hnotOk fun _ h1 h2 hok => hwk0 (hok.keyOfIdx0 k0 k1 h2 _ h1 hs0)
            · by_cases hs1 : st.step = idx1
              · exact hnotOk fun _ h1 h2 hok => hwk1 (hok.keyOfIdx1 k0 k1 h2 _ h1 hs1)
              · obtain ⟨_, _, _, _, _, fp0, fp1, _, _⟩ := hst.otTargetSpec k0 k1 ht0
                have hmiss : coPendHit st.sim w = none := (coPendHit_eq_none_iff st.sim w).mpr
                  ⟨fun p0 h0 => by simpa [fp0 p0 h0] using hwk0,
                    fun p1 h1 => by simpa [fp1 p1 h1] using hwk1⟩
                exact F.coTracked_coCut_roFresh_le ha hneIdx hst hm hl (Or.inr hmiss)
                  (Or.inr (Or.inl ⟨hm.stepEq.symm ▸ hs0, hm.stepEq.symm ▸ hs1⟩))
    · have hcf : (st.sim.otUsed && !st.sim.otQueried) = false := Bool.eq_false_iff.mpr hcond
      exact F.coTracked_coCut_roFresh_le ha hneIdx hst hm hl (Or.inl hcf)
        (Or.inl (by simpa [hm.otUsedEq, hm.otQueriedEq] using hcf))

private theorem coTracked_coCut_step_ot_active_le (ha : a ≠ 0) {w : List Bool}
    (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    (hst : COTrackedInv F d a st) (hm : COCutMatch idx0 idx1 st c)
    (huf : st.sim.otUsed = false) (his : F.isElem (d, w) = true) :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c (false, w) := by
  let k0 := F.smul (d, a.val, w)
  let k1 := F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))
  by_cases hokp : COPairOk idx0 idx1 ⟨st.sim, st.idealUsed, st.step + 1, st.roSteps, some (k0, k1)⟩
  · have hans0 : c.ans0 = coLookup st.sim.roCache k0 :=
      hm.slot0.ans_eq_coLookup F hst huf (hokp.keyOfIdx0 k0 k1 rfl) (hokp.idxOfKey0 k0 k1 rfl)
    have hans1 : c.ans1 = coLookup st.sim.roCache k1 :=
      hm.slot1.ans_eq_coLookup F hst huf (hokp.keyOfIdx1 k0 k1 rfl) (hokp.idxOfKey1 k0 k1 rfl)
    have hbf : st.idealUsed = false := hst.simInv.queriedEq.symm.trans (hst.simInv.unused huf).2.2
    have hmatch {p0' p1' : Option (List Bool × List Bool)} {ct0' ct1' : Option (List Bool)}
        {q b' : Bool} (hct0 : q = false → ct0' = p0'.map Prod.snd := by simp)
        (hct1 : q = false → ct1' = p1'.map Prod.snd := by simp) :
        COCutMatch idx0 idx1
          ⟨⟨st.sim.roCache, true, p0', p1', q⟩, b', st.step + 1, st.roSteps, some (k0, k1)⟩
          { c with
            step := c.step + 1, otUsed := true, ct0 := ct0', ct1 := ct1', otQueried := q } :=
      ⟨by simp [hm.stepEq], hm.cacheEq, rfl, rfl, hct0, hct1,
        hm.slot0.of_otUsed rfl rfl, hm.slot1.of_otUsed rfl rfl⟩
    have htr := F.coTrackedHandler_ot_active_eq (msgLen := msgLen) (a := a) (m0 := m0) (m1 := m1)
      huf his
    have hk0 : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w) = k0 := by simp [k0]
    have hk1 : F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
        F.wordSub d w (F.coKeysOfExp d a).publicKey) = k1 := by simp [k1]
    cases hl0 : coLookup st.sim.roCache k0 <;> cases hl1 : coLookup st.sim.roCache k1
    · let μ := (BitString.uniformList msgLen).bind fun c0 =>
        (BitString.uniformList msgLen).map fun c1 => (c0, c1)
      rw [F.coSimJointHandler_ot_none_none huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at htr
      exact F.coStepCoupled_of_map ha hst μ
        (ft := fun p => (coSimEncCt p.1 p.2,
          ⟨⟨st.sim.roCache, true, some (k0, p.1), some (k1, p.2), false⟩,
            false, st.step + 1, st.roSteps, some (k0, k1)⟩))
        (fc := fun p => (coSimEncCt p.1 p.2, { c with
          step := c.step + 1, otUsed := true, ct0 := some p.1, ct1 := some p.2,
          otQueried := false }))
        (by simpa [hbf, pmf_norm, k0, k1, μ] using htr)
        (by simp [coCutStep, coCutOTStep, hm.otUsedEq ▸ huf, his, hans0, hans1, hl0, hl1,
          BitString.eval_sampleList, pmf_norm, μ])
        fun _ _ _ => ⟨rfl, hmatch⟩
    · rename_i e1
      rw [F.coSimJointHandler_ot_none_some huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at htr
      simp only [hbf, Bool.false_eq_true, ↓reduceIte,
        List.take_of_length_le hm1.le, pmf_norm] at htr
      exact F.coStepCoupled_of_map ha hst (BitString.uniformList msgLen) htr
        (fc := fun c0 => (coSimEncCt c0 (BitString.listXor msgLen [e1, m1]), { c with
          step := c.step + 1, otUsed := true, ct0 := some c0, otQueried := true }))
        (by simp [coCutStep, coCutOTStep, hm.otUsedEq ▸ huf, his, hans0, hans1, hl0, hl1,
          BitString.eval_sampleList, pmf_norm])
        fun _ _ _ => ⟨rfl, hmatch⟩
    · rename_i e0
      rw [F.coSimJointHandler_ot_some_none huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at htr
      simp only [hbf, Bool.false_eq_true, ↓reduceIte,
        List.take_of_length_le hm0.le, pmf_norm] at htr
      exact F.coStepCoupled_of_map ha hst (BitString.uniformList msgLen) htr
        (fc := fun c1 => (coSimEncCt (BitString.listXor msgLen [e0, m0]) c1, { c with
          step := c.step + 1, otUsed := true, ct1 := some c1, otQueried := true }))
        (by simp [coCutStep, coCutOTStep, hm.otUsedEq ▸ huf, his, hans0, hans1, hl0, hl1,
          BitString.eval_sampleList, pmf_norm])
        fun _ _ _ => ⟨rfl, hmatch⟩
    · rw [F.coSimJointHandler_ot_some_some huf his (hk0.symm ▸ hl0) (hk1.symm ▸ hl1)] at htr
      simp only [hbf, Bool.false_eq_true, ↓reduceIte,
        List.take_of_length_le hm0.le, pmf_norm] at htr
      exact F.coStepCoupled_of_pure ha hst _ _
        { c with step := c.step + 1, otUsed := true, otQueried := true } htr
        (by simp [coCutStep, coCutOTStep, hm.otUsedEq ▸ huf, his, hans0, hans1, hl0, hl1])
        fun _ => hmatch
  · refine F.coStepCoupled_of_notOk fun p hp hok => hokp ?_
    simp only [coTrackedHandler, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨⟨_, _, _⟩, _, he⟩
    cases he
    exact hok.mono (fun _ _ h => by simpa [huf, his, k0, k1] using h) fun _ h => h

private theorem coTracked_coCut_step_ot_le (ha : a ≠ 0) {w : List Bool}
    (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    (hst : COTrackedInv F d a st) (hm : COCutMatch idx0 idx1 st c) :
    COStepCoupled F msgLen d a m0 m1 idx0 idx1 st c (false, w) := by
  by_cases hu : st.sim.otUsed = true
  · exact F.coStepCoupled_of_pure ha hst [] { st with step := st.step + 1 }
      { c with step := c.step + 1 }
      (by simp [coTrackedHandler, COTrackedState.toJoint, hu, F.coSimJointHandler_ot_used hu,
        pmf_norm])
      (by simp [coCutStep, coCutOTStep, hm.otUsedEq ▸ hu])
      fun _ => hm.step_succ
  · have huf : st.sim.otUsed = false := Bool.eq_false_iff.mpr hu
    by_cases his : F.isElem (d, w) = true
    · exact F.coTracked_coCut_step_ot_active_le ha hm0 hm1 hst hm huf his
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      have hqf := hst.simInv.unused huf
      exact F.coStepCoupled_of_pure ha hst []
        ⟨⟨st.sim.roCache, true, none, none, st.sim.otQueried⟩, st.idealUsed,
          st.step + 1, st.roSteps, st.otTarget⟩
        { c with step := c.step + 1, otUsed := true }
        (by simp [coTrackedHandler, COTrackedState.toJoint, huf, hisf,
          F.coSimJointHandler_ot_invalid huf hisf, pmf_norm])
        (by simp [coCutStep, coCutOTStep, hm.otUsedEq ▸ huf, hisf])
        fun _ => ⟨by simp [hm.stepEq], hm.cacheEq, rfl, hm.otQueriedEq,
          fun hq => (hm.ct0Eq hq).trans (congrArg _ hqf.1),
          fun hq => (hm.ct1Eq hq).trans (congrArg _ hqf.2.1),
          hm.slot0.of_otUsed rfl rfl, hm.slot1.of_otUsed rfl rfl⟩

end Coupling

public section

private theorem runWith_coTracked_le_coCut {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} {idx0 idx1 : ℕ}
    (hneIdx : idx0 ≠ idx1) (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {α : Type} (prog : FunctionOracleComp Bool α)
    (P : α × COTrackedState → Prop) (Q : α × COCutState → Prop)
    (hPQ : ∀ r t' c', COTrackedInv F d a t' → COPairOk idx0 idx1 t' →
      COCutMatch idx0 idx1 t' c' → P (r, t') → Q (r, c'))
    {st : COTrackedState} {c : COCutState}
    (hst : COTrackedInv F d a st) (hm : COCutMatch idx0 idx1 st c) :
    (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog st).toOuterMeasure {x | P x ∧ COPairOk idx0 idx1 x.2} ≤
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) prog c).toOuterMeasure
        {y | Q y} := by
  classical
  induction prog using ProbOracleComp.induction generalizing st c with
  | pure x =>
    simp only [ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hPQ x st c hst h1.2 hm h1.1)).elim
    all_goals exact bot_le
  | sample_bind m k ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    simp only [PMF.toOuterMeasure_bind_apply]
    exact PMF.tsum_mul_mono_support _ fun x _ => ih x hst hm
  | query_bind req k ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
    simp only [PMF.toOuterMeasure_bind_apply]
    let f : List Bool × COTrackedState → ENNReal := fun p =>
      (ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        (k p.1) p.2).toOuterMeasure {x | P x ∧ COPairOk idx0 idx1 x.2}
    have hzero : (∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p * f p) ≤
        ∑' p, F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1 req st p *
          (if COPairOk idx0 idx1 p.2 then f p else 0) :=
      PMF.tsum_mul_mono_support _ fun p hp => by
        split_ifs with hok
        · exact le_rfl
        · rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          rintro ⟨r', s'⟩ hsupp ⟨_, hok'⟩
          exact hok (F.runWith_coTracked_antiMono ha (k p.1)
            (F.coTrackedHandler_inv_preserve ha req hst hp) hsupp hok')
    let g : List Bool × COCutState → ENNReal := fun q =>
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.coCutStep msgLen d idx0 idx1 m0 m1 req st)) (k q.1) q.2).toOuterMeasure
        {y | Q y}
    refine hzero.trans ?_
    rcases req with ⟨_ | _, w⟩
    · exact F.coTracked_coCut_step_ot_le ha hm0 hm1 hst hm f g
        fun r _ _ hinv' _ hm' => ih r hinv' hm'
    · exact F.coTracked_coCut_step_ro_le ha hneIdx hm0 hm1 hst hm f g
        fun r _ _ hinv' _ hm' => ih r hinv' hm'

/-! ### Extraction probability bound and `coZeroEventGame` -/

private theorem coTracked_toOuterMeasure_bad_le_sum {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool} {prog : FunctionOracleComp Bool Bool}
    {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    let μ := ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
      prog coTrackedInit
    μ.toOuterMeasure {x | coBad x.2.sim} ≤
      ∑ i0 : Fin (Probability.dyadicSize Q), ∑ i1 : Fin (Probability.dyadicSize Q),
        μ.toOuterMeasure {x | coBad x.2.sim ∧ COPairOk i0.val i1.val x.2} := by
  classical
  intro μ
  have h1 : μ.toOuterMeasure {x | coBad x.2.sim} ≤
      ∑' x, ∑' j0 : Fin (Probability.dyadicSize Q), ∑' j1 : Fin (Probability.dyadicSize Q),
        Set.indicator {x | coBad x.2.sim ∧ COPairOk j0.val j1.val x.2} μ x := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · by_cases hbad : coBad x.2.sim
      · have hinv := ProbOracleComp.runWith_invariant _ (COTrackedInv F d a)
          (fun q _ hs _ _ hm => F.coTrackedHandler_inv_preserve ha q hs hm)
          prog coTrackedInit (F.coTrackedInv_init d a) x.1 x.2 hx
        obtain ⟨_, _, i0, i1, hi0, hi1, _, _, _, _, _, _, hok⟩ := F.coBad_exists_pair hinv hbad
        have hstep : x.2.step ≤ Q := by simpa [coTrackedInit] using F.coTracked_step_le hQ hx
        have hi0' : i0 < Probability.dyadicSize Q :=
          (lt_of_lt_of_le hi0 hstep).trans (Probability.lt_dyadicSize Q)
        have hi1' : i1 < Probability.dyadicSize Q :=
          (lt_of_lt_of_le hi1 hstep).trans (Probability.lt_dyadicSize Q)
        rw [Set.indicator_of_mem (hbad : x ∈ {x | coBad x.2.sim})]
        refine Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => bot_le)
          (Finset.mem_univ ⟨i0, hi0'⟩) |>.trans' ?_
        have hx01 : x ∈ {x | coBad x.2.sim ∧ COPairOk i0 i1 x.2} := ⟨hbad, hok⟩
        exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ ⟨i1, hi1'⟩) |>.trans'
          (by simp [Set.indicator_of_mem hx01])
      · simp [Set.indicator_of_notMem (show x ∉ {x | coBad x.2.sim} from hbad)]
    · simp [Set.indicator, (PMF.apply_eq_zero_iff μ x).mpr hx]
  refine h1.trans_eq ?_
  rw [tsum_comm]
  refine (tsum_congr fun _ => tsum_comm).trans ?_
  simp only [tsum_fintype, PMF.toOuterMeasure_apply]

private theorem eval_sampleDyadicPair_eq {Q : ℕ} (g : ℕ → ℕ → ProbComp Bool) :
    ((Probability.dyadicSize Q : ENNReal) ^ 2) *
      ProbComp.eval (do
        let i0 ← ProbComp.sampleDyadicIndex Q
        let i1 ← ProbComp.sampleDyadicIndex Q
        g i0 i1) true =
      ∑ i0 : Fin (Probability.dyadicSize Q), ∑ i1 : Fin (Probability.dyadicSize Q),
        ProbComp.eval (g i0.val i1.val) true := by
  have hne0 : (Probability.dyadicSize Q : ENNReal) ≠ 0 := by
    exact_mod_cast (Probability.dyadicSize_pos Q).ne'
  have hcancel :
      (Probability.dyadicSize Q : ENNReal) * (Probability.dyadicSize Q : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top _)
  simp only [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype, Function.comp_def,
    sq, Finset.mul_sum, ← mul_assoc, mul_assoc _ _ (Probability.dyadicSize Q : ENNReal)⁻¹, hcancel,
    mul_one, one_mul]

private theorem eval_run_interpret_decide_eq {α State : Type}
    (h : Bool × List Bool → State → ProbComp (List Bool × State))
    (prog : FunctionOracleComp Bool α) (s : State) (P : α × State → Prop) [DecidablePred P] :
    ProbComp.eval (do
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h) prog).run s
      pure (decide (P out))) true =
    (ProbOracleComp.runWith (fun req x => ProbComp.eval (h req x)) prog s).toOuterMeasure
      {y | P y} := by
  classical
  rw [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith,
    PMF.toOuterMeasure_apply, PMF.bind_apply]
  exact tsum_congr fun y => by by_cases hy : P y <;> simp [Set.indicator, hy]

private theorem prob_coTracked_win_le_coCut {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen)
    {prog : FunctionOracleComp Bool Bool} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    ((ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog coTrackedInit).map fun x => coBadBool x.2.sim) true ≤
      ((Probability.dyadicSize Q : ENNReal) ^ 2) *
        ProbComp.eval (do
          let i0 ← ProbComp.sampleDyadicIndex Q
          let i1 ← ProbComp.sampleDyadicIndex Q
          let out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (F.coCutStep msgLen d i0 i1 m0 m1)) prog).run COCutState.init
          pure (decide (F.coCutTarget d out.2 = F.encode d ((a * a) • F.generator d)))) true := by
  classical
  let μ := ProbOracleComp.runWith (F.coTrackedHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    prog coTrackedInit
  rw [map_coBadBool_eq_toOuterMeasure μ (fun x => x.2.sim), eval_sampleDyadicPair_eq]
  refine (F.coTracked_toOuterMeasure_bad_le_sum ha hQ).trans ?_
  refine Finset.sum_le_sum fun i0 _ => Finset.sum_le_sum fun i1 _ => ?_
  rw [eval_run_interpret_decide_eq]
  by_cases hne : i0.val = i1.val
  · have h0 : μ.toOuterMeasure {x | coBad x.2.sim ∧ COPairOk i0.val i1.val x.2} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      rintro _ _ ⟨_, hok⟩; exact hok.ne hne
    rw [h0]; exact bot_le
  · refine F.runWith_coTracked_le_coCut ha hne hm0 hm1 prog (fun x => coBad x.2.sim)
      (fun y => F.coCutTarget d y.2 = F.encode d ((a * a) • F.generator d))
      (fun r t' c' hinv' hok' hm' hbad' => ?_) (F.coTrackedInv_init d a)
      (coCutMatch_init i0.val i1.val)
    obtain ⟨k0, k1, _, _, _, _, ht', he0, he1, hsub, hmem0, hmem1, _⟩ :=
      F.coBad_exists_pair hinv' hbad'
    have hcap0 : c'.cap0 = some k0 :=
      hm'.slot0.capEq k0 ((hok'.idxOfKey0 k0 k1 ht' _ hmem0 rfl) ▸ hmem0)
    have hcap1 : c'.cap1 = some k1 :=
      hm'.slot1.capEq k1 ((hok'.idxOfKey1 k0 k1 ht' _ hmem1 rfl) ▸ hmem1)
    simp [coCutTarget, hcap0, hcap1, he0, he1, hsub]

/-- Event game testing whether the uniformly sampled group exponent equals `0`. -/
noncomputable def coZeroEventGame (setup : ℕ → PMF F.Desc) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a => PMF.pure (decide (a = 0))

private theorem bind_apply_le_add_mul {α β : Type} (μ : PMF α)
    (G H₁ H₂ : α → PMF β) (c : ENNReal) (y : β)
    (hpt : ∀ a ∈ μ.support, G a y ≤ H₁ a y + c * H₂ a y) :
    (μ.bind G) y ≤ (μ.bind H₁) y + c * (μ.bind H₂) y := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact (PMF.tsum_mul_mono_support μ hpt).trans_eq
    (by simp only [mul_add, mul_left_comm _ c, tsum_add])

/-- `coSimBadOrZeroGame` succeeds with probability at most the zero-exponent event plus
`(2 * (QMax + 1))²` times the Square-DH success probability of `coToSqDH`. -/
theorem succProbability_coSimBadOrZeroGame_le
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) {n c deg QMax : ℕ}
    (hQb : ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R n inp).IsQueryBounded Q ∧ Q ≤ QMax) :
    (Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) : ℝ) ≤
      Game.succProbability (F.coZeroEventGame setup n) +
        ((2 * (QMax + 1) : ℕ) : ℝ) ^ 2 *
          Game.succProbability
            (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) := by
  let M : ℕ := (2 * (QMax + 1)) ^ 2
  have hENN : (F.coSimBadOrZeroGame setup msgLen gen R n) true ≤
      (F.coZeroEventGame setup n) true +
        (M : ENNReal) *
          (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) true := by
    unfold coSimBadOrZeroGame coZeroEventGame PrimeOrderGroupFamily.sqDHWordGame Game.withSetup
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine bind_apply_le_add_mul (setup n) _ _ _ (M : ENNReal) true fun d hd => ?_
    let μa := PMF.uniformOfFintype (ZMod (F.order d))
    let inp (a : ZMod (F.order d)) := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
    have hzero : (μa.bind fun a => PMF.pure (decide (a = 0))) true =
        ((ProbComp.eval (gen n d)).bind fun _ => μa.bind fun a => PMF.pure (decide (a = 0))) true :=
      by rw [PMF.bind_const]
    have hsq : (μa.bind fun a =>
        (ProbComp.eval (F.coToSqDH gen R c deg n d (F.encode d (a • F.generator d)))).bind
          fun guess => PMF.pure (decide (guess = F.encode d ((a * a) • F.generator d)))) =
        (ProbComp.eval (gen n d)).bind fun msgs => μa.bind fun a => ProbComp.eval (do
          let Q := c * (n + (inp a).length + 2) ^ deg
          let i0 ← ProbComp.sampleDyadicIndex Q
          let i1 ← ProbComp.sampleDyadicIndex Q
          let out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (F.coCutStep msgs.1.length d i0 i1 msgs.1 msgs.2))
            (R n (inp a))).run COCutState.init
          pure (decide (F.coCutTarget d out.2 = F.encode d ((a * a) • F.generator d)))) := by
      dsimp only [coToSqDH]
      simp only [pmf_norm]
      rw [PMF.bind_comm]
    dsimp only [μa] at hzero hsq
    rw [hzero, hsq]
    refine bind_apply_le_add_mul _ _ _ _ _ true fun msgs hms =>
      bind_apply_le_add_mul _ _ _ _ _ true fun a _ => ?_
    by_cases ha : a = 0
    · subst ha
      simp
    · simp only [ha, ↓reduceIte, decide_false, PMF.pure_apply,
        show (true = false) ↔ False by decide, zero_add]
      rw [show ((⟨[], false, none, none, false⟩, false) : COSimState × Bool) =
          coTrackedInit.toJoint from rfl,
        ← F.runWith_coTrackedHandler_map (st := coTrackedInit), PMF.map_comp]
      have ⟨hQb1, hQle⟩ := hQb d hd a ha
      have ⟨hm0, hm1⟩ := hgenLen n d msgs hms
      rw [hm0]
      refine (F.prob_coTracked_win_le_coCut ha hm0 hm1 hQb1).trans (mul_le_mul_left ?_ _)
      have hdy : Probability.dyadicSize (c * (n + (inp a).length + 2) ^ deg) ≤ 2 * (QMax + 1) :=
        (Probability.dyadicSize_le _).trans (by
          dsimp only [inp]
          omega)
      exact_mod_cast Nat.pow_le_pow_left hdy 2
  ennreal_to_real at hENN
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, M, Nat.cast_pow] using hENN

/-- `coZeroEventGame` is dominated by the trivial zero-exponent CDH solver `wordZeroCDHSolver`. -/
theorem succProbability_coZeroEventGame_le_cdhWordGame (setup : ℕ → PMF F.Desc) (n : ℕ) :
    Game.succProbability (F.coZeroEventGame setup n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
        F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) := by
  refine Game.succProbability_mono ?_
  unfold coZeroEventGame PrimeOrderGroupFamily.cdhWordGame Game.withSetup wordZeroCDHSolver
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.bind_apply_mono_on_support _ _ fun a _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [PMF.bind_const]
  · simp [ha]

end

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
