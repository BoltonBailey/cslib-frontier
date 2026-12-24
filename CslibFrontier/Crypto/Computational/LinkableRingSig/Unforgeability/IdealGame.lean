/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSignCache
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSign
import CslibFrontier.Tactic.GameHop

/-!
# Generic Real-to-Ideal Word-ROM Game Replacement for Word-Level LSAG

This internal module defines the unified real and ideal word-ROM game templates
(`lsagGenericGameReal`, `lsagGenericGameIdeal`), proves generic real-to-ideal statistical
closeness (`closeTo_lsagGenericGame_ideal`), and instantiates the template for EUF-CMA and
computational `t`-linkability.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagGenericGameReal`, `lsagGenericGameIdeal`:
  unified real and ideal word-ROM game templates instantiated by both EUF-CMA and linkability.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagEufCmaAcceptFunc`, `lsagLinkabilityAcceptOk`,
  `lsagLinkabilityAcceptFunc`, `lsagVerifyListProg`: functional-state acceptance predicates and
  multi-signature verification program.

## Main results

* `closeTo_lsagGenericGame_ideal`: generic real-to-ideal game closeness bound.
* `lsagEufCmaGame_eq_genericReal`, `lsagLinkabilityGame_eq_genericReal`: instantiations for
  EUF-CMA and computational `t`-linkability.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

/-! ### Generic real-to-ideal game templates and closeness -/

/-- Generic real word-ROM game template for LSAG EUF-CMA and computational linkability. -/
@[expose] noncomputable def lsagGenericGameReal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

/-- Generic ideal word-ROM game template using uniform `(β, sks)` and `lsagIdealROHandler`. -/
@[expose] noncomputable def lsagGenericGameIdeal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let hWord := F.encode d (beta • F.generator d)
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)
  let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
  let res ← ProbOracleComp.runWith
    (F.lsagIdealROHandler d (chalBits n) hWord pkList beta)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

private theorem runWith_lsagHashStep_toFunc {α : Type} (m : ℕ)
    (program : FunctionOracleComp Bool α) (table : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      program table).map (Prod.map id fun tbl y => tbl.lookup y) =
      ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
        program (fun y => table.lookup y) :=
  ProbOracleComp.runWith_map_state _ _ (fun tbl y => tbl.lookup y)
    (fun q s => lsagHashStep_toFunc m q.2 s) program table

/-- Post-verification continuation depends on `LSAGOracleState` only through `lsagStateToFunc`. -/
private theorem lsagPostVerify_congr_state {Out Ver : Type} (F : DecodablePrimeOrderGroupFamily)
    (m : ℕ) (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool))
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ out st ver, accept d pkList out st ver =
      acceptFunc d pkList out (lsagStateToFunc st) ver)
    (out : Out) (s₁ s₂ : LSAGOracleState)
    (htbl : (fun y => s₁.table.lookup y) = fun y => s₂.table.lookup y)
    (hpairs : s₁.signedPairs = s₂.signedPairs)
    (hkeys : s₁.signedHonestKeys = s₂.signedHonestKeys) :
    ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (verifyProg out m d hWord) s₁.table).bind fun ver =>
        PMF.pure (accept d pkList out s₁ ver.1)) =
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) s₂.table).bind fun ver =>
          PMF.pure (accept d pkList out s₂ ver.1)) := by
  have hto (s : LSAGOracleState) :
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) s.table).bind fun ver =>
          PMF.pure (accept d pkList out s ver.1)) =
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
          (verifyProg out m d hWord) (lsagStateToFunc s).cache).map
            (fun ver => acceptFunc d pkList out (lsagStateToFunc s) ver.1) := by
    dsimp only [lsagStateToFunc]
    rw [← runWith_lsagHashStep_toFunc, PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1 with ver
    simp [Function.comp_def, Prod.map, haccept, lsagStateToFunc]
  have hst : lsagStateToFunc s₁ = lsagStateToFunc s₂ := by
    ext <;> simp [lsagStateToFunc, htbl, hpairs, hkeys]
  rw [hto s₁, hto s₂, hst]

/-- Bounded statistical closeness between `lsagGenericGameReal` and `lsagGenericGameIdeal`. -/
theorem closeTo_lsagGenericGame_ideal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver)
    (n : ℕ) (Q ringMax : ℕ)
    (hQ : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded Q ∧
        (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    (qMin : ℕ) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ F.order d) (hqPos : 0 < qMin) :
    let stepMax := max 1 ringMax
    let err : ℝ≥0 := ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n +
      ((Q : ℕ) : ℝ≥0) * ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / qMin)
    CloseTo
      (F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n)
      (F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n)
      err := by
  intro stepMax err
  unfold lsagGenericGameReal lsagGenericGameIdeal
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  peel_binds d
  have hord : (qMin : ℝ≥0) ≤ F.order d := Nat.cast_le.mpr (hqMin d d_mem)
  let cont (hWord : List Bool) (pkList : List (List Bool)) (res : Out × LSAGOracleState) : Game :=
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
      (verifyProg res.1 (chalBits n) d hWord) res.2.table).bind fun ver =>
      PMF.pure (accept d pkList res.1 res.2 ver.1)
  have htag : ProbComp.eval (F.lsagTagBaseGen n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        (fun beta => F.encode d (beta • F.generator d)) := by
    simp only [lsagTagBaseGen, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, Function.comp_def,
      F.smul_encode, PMF.map]
  rw [htag, PMF.bind_map]
  let realRun (beta : ZMod (F.order d)) (keyPairs : List (List Bool × List Bool)) : Game :=
    let hWord := F.encode d (beta • F.generator d)
    let pkList := keyPairs.map Prod.fst
    (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
      (program (n, ⟨d, hWord, pkList⟩)) {}).bind (cont hWord pkList)
  have hpkMap (sks : Fin (ringSize n) → ZMod (F.order d)) :
      (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (sks i • F.generator d), (sks i).val.bits)).map Prod.fst =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp [Function.comp_def]
  have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun beta =>
    (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind (realRun beta)
  have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    ((F.closeTo_lsagKeysGen_ideal (ringSize n) n d).symm).bind_left (realRun beta)
  have h3 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    CloseTo.bind_right (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n))
      fun sks _ => by
        let hWord := F.encode d (beta • F.generator d)
        let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
        obtain ⟨hqb1, hqb2⟩ := hQ d d_mem hWord pkList
        have hr := F.closeTo_bind_lsagRestrictedWordROHandler_ideal (n := n) (m := chalBits n)
          (ringMax := ringMax) (b := 0) d beta sks (fun _ => false)
          (program (n, ⟨d, hWord, pkList⟩)) hqb1 hqb2 {} le_rfl (cont hWord pkList)
          fun out s₁ s₂ ht hp hk =>
            F.lsagPostVerify_congr_state (chalBits n) d hWord pkList verifyProg acceptFunc accept
              (haccept d pkList) out s₁ s₂ ht hp hk
        simpa only [lsagRestrictedWordROHandler_false, lsagRestrictedIdealROHandler_false,
          hpkMap, zero_add] using hr
  simp only [PMF.bind_map, Function.comp_def, realRun, hpkMap] at h2
  have htot := (h1.trans h2).trans h3
  refine htot.mono ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr ?_
  have hdiv : ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / F.order d ≤
      ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / qMin :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hqPos) hord
  dsimp only [err]
  rw [show ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n = 1 / 2 ^ n + (ringSize n : ℝ≥0) / 2 ^ n by
    rw [Nat.cast_add, Nat.cast_one, add_div]]
  gcongr

/-! ### Instantiations for EUF-CMA and computational linkability -/

/-- Functional-state view of `lsagEufCmaAccept`. -/
@[expose] def lsagEufCmaAcceptFunc (pkList : List (List Bool)) (fg : WordLSAGForge)
    (st : LSAGFuncState) (verifyOk : Bool) : Bool :=
  verifyOk && fg.ring.all (fun pk => pkList.contains pk) &&
    !st.signedPairs.contains (fg.ring, fg.msg)

/-- `lsagEufCmaGame` is definitionally an instance of `lsagGenericGameReal`. -/
theorem lsagEufCmaGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) (n : ℕ) :
    F.lsagEufCmaGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        (fun fg m d hWord => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok) n :=
  rfl

/-- Linkability acceptance check taking the already-aggregated verification Boolean `ok`. -/
@[expose] def lsagLinkabilityAcceptOk (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGOracleState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  let usedPks := out.sigs.flatMap WordLSAGForge.ring
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (((corruptPks ++ st.signedHonestKeys).filter usedPks.contains).dedup.length <
      out.sigs.length)

/-- Functional-state view of `lsagLinkabilityAcceptOk`. -/
@[expose] def lsagLinkabilityAcceptFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGFuncState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  let usedPks := out.sigs.flatMap WordLSAGForge.ring
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (((corruptPks ++ st.signedHonestKeys).filter usedPks.contains).dedup.length <
      out.sigs.length)

/-- Verification oracle program checking every signature in `out.sigs`. -/
@[expose] noncomputable def lsagVerifyListProg (F : DecodablePrimeOrderGroupFamily)
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) :
    FunctionOracleComp Bool (List Bool) :=
  out.sigs.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig

private theorem lsagVerifyListProg_length (F : DecodablePrimeOrderGroupFamily) {Store : Type}
    (oracle : Bool × List Bool → StateT Store PMF (List Bool))
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) (st : Store)
    {res : List Bool × Store}
    (hmem : res ∈ (ProbOracleComp.runWith oracle
      (F.lsagVerifyListProg out m d hWord) st).support) :
    res.1.length = out.sigs.length := by
  suffices ∀ (l : List WordLSAGForge) (st0 : Store) (r : List Bool × Store),
      r ∈ (ProbOracleComp.runWith oracle
        (l.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) st0).support →
        r.1.length = l.length from this out.sigs st res hmem
  intro l
  induction l with
  | nil =>
    intro st0 r hr
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hr
    rw [hr]
    rfl
  | cons hd tl ih =>
    intro st0 r hr
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨r1, _, ⟨r2, hr2, rfl⟩⟩
    simp [ih r1.2 r2 hr2]

/-- `lsagLinkabilityGame` coincides with `lsagGenericGameReal` instantiated with
`lsagVerifyListProg` and `lsagLinkabilityAcceptOk`. -/
theorem lsagLinkabilityGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) (n : ℕ) :
    F.lsagLinkabilityGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        F.lsagVerifyListProg (fun d pkList out st ver =>
          F.lsagLinkabilityAcceptOk d pkList out st (ver.all id)) n := by
  unfold lsagLinkabilityGame lsagGenericGameReal lsagVerifyListProg
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  peel_binds d hWord keyPairs res ver
  have hlen := F.lsagVerifyListProg_length _ res.1 (chalBits n) d _ res.2.table ver_mem
  simp only [lsagLinkabilityAccept, lsagLinkabilityAcceptOk, hlen, beq_self_eq_true, Bool.and_true]

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
