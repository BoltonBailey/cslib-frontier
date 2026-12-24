/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.SeparationFsmt
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Unconditional non-erasing separation for `bhOTPChannel.withWriteOnce .nonErasing`

Original result in this library's model (not a cited theorem): proves an unconditional `≥ 1 / 2`
(and parameterized `≥ 1 - M⁻¹` for positive `M ≤ F.order (d κ)`) adaptive distinguishing advantage
separating `(bhOTPChannel F d).withWriteOnce .nonErasing` (`UC.AdaptiveStorage`) from
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` in the call-bounded snapshot adaptive UC model
of `CslibFrontier.Crypto.Protocols.UC.Adaptive` (inspired by [Canetti2020], Section 7.1.1; not
Canetti's interactive Turing machine model).

Targeting `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` (rather than the bare erasing
`fsmtGroupAdaptive F d`) gives the ideal simulator access to every corrupted party's full
input/output tape and snapshot history, ruling out protocol-independent input-echo or history-count
attacks (in particular, `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` trivially emulates
itself by `AdaptiveEmulates.refl`).

`bhWriteOnceSepEnvGen F d M` uses 1 coin draw (`ProbOracleComp.sample`) and 10 external oracle
queries (`Polynomial.C 11` total calls for `PolyBounded`, budget `10` under
`ProbOracleComp.IsQueryBounded` / `Game.WithinQueries`): it draws a uniform `k : Fin M`, runs one
honest session (`0 → A → 1 → B → 0 → c`) on `m := k • g`, checks `status = ∅`, corrupts receiver
`1`, reads `1`'s first logged `ProbComp.unifFin` draw `b`, and accepts iff
`b • g = B ∧ m + b • A = c`. Under `(bhOTPChannel F d).withWriteOnce .nonErasing`, `b` is logged
on `tapes 1`, giving probability `1`. Against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`
and every simulator `S`, `(A, B, c)` is independent of `m` while `corrupted = ∅`, and
`F.smul_generator_injective` bounds acceptance by `M⁻¹` (specializing at `M = 2` to
`bhWriteOnceSepEnv` and `1 / 2`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhSepCheckElem`: generalized verification predicate checked by
  `bhWriteOnceSepEnvGen` for an arbitrary group message `mElem`.
* `Cslib.Crypto.Protocols.UC.bhSepCheck`: Boolean specialization of `bhSepCheckElem` checked by
  `bhWriteOnceSepEnv`.
* `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnvGen`: generalized adaptive separating environment
  over `M` group messages (`Polynomial.C 11` calls).
* `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnv`: `M = 2` Boolean specialization (`Polynomial.C 11`
  calls: 1 coin draw and 10 oracle queries).

## Main results

* `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnvGen_polyBounded`,
  `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnv_polyBounded`: constant call budget `Polynomial.C 11`.
* `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnvGen_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnv_isQueryBounded`: sharp `10`-query external oracle
  budget (`ProbOracleComp.IsQueryBounded`).
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhWriteOnceSepEnvGen_real`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhWriteOnceSepEnv_real`: real acceptance `= 1`.
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhWriteOnceSepEnvGen_ideal_le`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_bhWriteOnceSepEnv_ideal_le`: ideal acceptance
  `≤ M⁻¹` (`≤ 1 / 2` at `M = 2`) against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.
* `Cslib.Crypto.Protocols.UC.advantage_bhOTP_withWriteOnce_ge_one_sub_inv`,
  `Cslib.Crypto.Protocols.UC.advantage_bhOTP_withWriteOnce_ge_half`: parameterized `≥ 1 - M⁻¹` and
  `M = 2` (`≥ 1 / 2`) adaptive distinguishing advantage.
* `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound`,
  `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_bhOTP_withWriteOnce`: concrete impossibility
  against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.
* `Cslib.Crypto.Protocols.UC.not_adaptiveEmulates_bhOTP_withWriteOnce`: asymptotic impossibility
  against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing ephemeral
  Diffie–Hellman one-time-pad channel design.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing adaptive corruptions and write-once coin logs).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure)
open scoped ENNReal NNReal

private abbrev BHWONetR : Type := AdaptiveNetR (List Bool) BHNetR BHWOView
private abbrev FsmtWOSim : Type 1 :=
  AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
    (AdaptiveNetQ 2 SmtInput BHNetQ) BHWONetR

private structure BHWordTriple : Type where
  wA : List Bool
  wB : List Bool
  wC : List Bool
  deriving DecidableEq, Repr

/-! ### Separating environment and call budget -/

/-- Verification predicate evaluated by `bhWriteOnceSepEnvGen` on a known group message `mElem`,
transcript words `(wA, wB, wC)`, and receiver `1`'s write-once corruption report `rep`. -/
abbrev bhSepCheckElem (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (mElem : F.Carrier desc) (wA wB wC : List Bool)
    (rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView)) : Bool :=
  match F.decode desc wA, F.decode desc wB, F.decode desc wC,
      firstLoggedCoin rep.current.tape with
  | some aElem, some bElem, some cElem, some b =>
    let bZ : ZMod (F.order desc) := (b : ZMod (F.order desc))
    decide (bZ • F.generator desc = bElem ∧ mElem + bZ • aElem = cElem)
  | _, _, _, _ => false

/-- Verification predicate evaluated by `bhWriteOnceSepEnv` on pre-corruption words
`(wA, wB, wC)`, challenge bit `bit`, and receiver `1`'s write-once corruption report `rep`. -/
@[expose] def bhSepCheck (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (bit : Bool)
    (wA wB wC : List Bool)
    (rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView)) : Bool :=
  bhSepCheckElem F desc (if bit then F.generator desc else 0) wA wB wC rep

private def bhLeakWord : BHWONetR → Option (List Bool)
  | .net (.leak o) => o
  | _ => none

private def bhCorruptReport : BHWONetR → Option (CorruptionReport BHWOView)
  | .corrupt rep? => rep?
  | _ => none

private def isEmptyCorrupt (c : Finset (Fin 2)) : Bool := decide (c = ∅)

private def bhSepPhase1 : ProbOracleComp BHWriteOnceSpec (Option (List Bool × List Bool)) := do
  let rA ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net .leakA))
  match bhLeakWord rA with
  | none => return none
  | some wA =>
    let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net (.deliverA wA)))
    let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party 1 .recv))
    let rB ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net .leakB))
    match bhLeakWord rB with
    | none => return none
    | some wB =>
      let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net (.deliverB wB)))
      return some (wA, wB)

private def bhSepPhase2Body (ab : List Bool × List Bool) :
    ProbOracleComp BHWriteOnceSpec (Option BHWordTriple) := do
  let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party 0 .recv))
  let rC ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net .leakC))
  return match bhLeakWord rC with
    | none => none
    | some wC => some ⟨ab.1, ab.2, wC⟩

private def bhSepPhase2 (ab : List Bool × List Bool) :
    ProbOracleComp BHWriteOnceSpec (Option BHWordTriple) := do
  match ← bhSepPhase2Body ab with
  | none => return none
  | some t =>
    let cPre ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl .status)
    return if isEmptyCorrupt cPre then some t else none

private def bhSepPrefix (wM : List Bool) :
    ProbOracleComp BHWriteOnceSpec (Option BHWordTriple) := do
  let _ ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party 0 (.send wM)))
  match ← bhSepPhase1 with
  | none => return none
  | some ab => bhSepPhase2 ab

private def bhSepTailCheckElem (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (mElem : F.Carrier desc) (tri? : Option BHWordTriple) :
    ProbOracleComp BHWriteOnceSpec Bool :=
  match tri? with
  | none => return false
  | some t => do
    let rCor ← ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.corrupt 1))
    return match bhCorruptReport rCor with
      | some rep => bhSepCheckElem F desc mElem t.wA t.wB t.wC rep
      | none => false

private def bhSepProgElem (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (mElem : F.Carrier desc) : ProbOracleComp BHWriteOnceSpec Bool :=
  bhSepPrefix (F.encode desc mElem) >>= bhSepTailCheckElem F desc mElem

private def bhSepBitProg (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (bit : Bool) :
    ProbOracleComp BHWriteOnceSpec Bool :=
  bhSepProgElem F desc (if bit then F.generator desc else 0)

/-- Generalized `11`-call adaptive separating environment (`1` coin draw and `10` oracle queries):
draws `k ← Fin M` uniformly (`ProbComp.unifFin M.natPred`, `M : ℕ+`), sends `k • g` as honest party
`0`, completes one honest `bhOTPChannel` run checking `status = ∅`, corrupts receiver `1`, and
verifies `1`'s logged exponent `b` against `(A, B, c)` and `k • g`. -/
def bhWriteOnceSepEnvGen (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (M : ℕ+) :
    AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)) :=
  fun κ _ => do
    let k ← ProbOracleComp.sample (ProbComp.unifFin M.natPred)
    bhSepProgElem F (d κ) ((k.val : ZMod (F.order (d κ))) • F.generator (d κ))

/-- Public defining equation for `bhWriteOnceSepEnvGen`, unfolding its private phase helpers
into the explicit coin sample, `10` oracle queries, and `bhSepCheckElem` check. -/
theorem bhWriteOnceSepEnvGen_apply (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (M : ℕ+) (κ : ℕ) (z : List Bool) :
    bhWriteOnceSepEnvGen F d M κ z = do
      let k ← ProbOracleComp.sample (ProbComp.unifFin M.natPred)
      let spec := adaptiveProtocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR
        (WriteOnceView SmtInput (List Bool) BHView)
      let mElem : F.Carrier (d κ) := (k.val : ZMod (F.order (d κ))) • F.generator (d κ)
      let _ ← ProbOracleComp.query (spec := spec) (.inl (.party 0 (.send (F.encode (d κ) mElem))))
      let rA ← ProbOracleComp.query (spec := spec) (.inr (.net .leakA))
      match rA with
      | .net (.leak (some wA)) =>
        let _ ← ProbOracleComp.query (spec := spec) (.inr (.net (.deliverA wA)))
        let _ ← ProbOracleComp.query (spec := spec) (.inl (.party 1 .recv))
        let rB ← ProbOracleComp.query (spec := spec) (.inr (.net .leakB))
        match rB with
        | .net (.leak (some wB)) =>
          let _ ← ProbOracleComp.query (spec := spec) (.inr (.net (.deliverB wB)))
          let _ ← ProbOracleComp.query (spec := spec) (.inl (.party 0 .recv))
          let rC ← ProbOracleComp.query (spec := spec) (.inr (.net .leakC))
          match rC with
          | .net (.leak (some wC)) =>
            let cPre : Finset (Fin 2) ← ProbOracleComp.query (spec := spec) (.inl .status)
            if decide (cPre = ∅) then
              let rCor ← ProbOracleComp.query (spec := spec) (.inr (.corrupt 1))
              match rCor with
              | .corrupt (some rep) => return bhSepCheckElem F (d κ) mElem wA wB wC rep
              | _ => return false
            else return false
          | _ => return false
        | _ => return false
      | _ => return false := by
  dsimp only [bhWriteOnceSepEnvGen, bhSepProgElem, bhSepPrefix, bhSepPhase1, bhSepPhase2,
    bhSepPhase2Body, bhSepTailCheckElem, bhLeakWord, bhCorruptReport, isEmptyCorrupt]
  refine congrArg (ProbOracleComp.sample (spec := BHWriteOnceSpec) (ProbComp.unifFin M.natPred)
    >>= ·) (funext fun k => ?_)
  simp only [bind_assoc]
  refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun rA => ?_))
  rcases rA with _ | _ | ((_ | wA) | _) <;> simp only [pure_bind, bhSepTailCheckElem, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun _ =>
    congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun rB => ?_)))
  rcases rB with _ | _ | ((_ | wB) | _) <;> simp only [pure_bind, bhSepTailCheckElem, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun _ =>
    congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun rC => ?_)))
  rcases rC with _ | _ | ((_ | wC) | _) <;> simp only [pure_bind, bhSepTailCheckElem, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun cPre => ?_)
  split_ifs with hc
  · simp only [hc, ↓reduceIte]
    refine congrArg (_ >>= ·) (funext fun rCor => ?_)
    rcases rCor with _ | (_ | rep) | _ <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Explicit adaptive environment (1 coin draw and 10 oracle queries, budget `Polynomial.C 11`)
separating `(bhOTPChannel F d).withWriteOnce .nonErasing` from
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`: runs one honest session on a uniform
`m ∈ {0, g}`, checks `status = ∅`, then corrupts receiver `1` and checks `1`'s logged
`ProbComp.unifFin` draw against `(A, B, c)`. -/
def bhWriteOnceSepEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)) :=
  fun κ _ => do
    let bitFin ← ProbOracleComp.sample (ProbComp.unifFin 1)
    bhSepBitProg F (d κ) (decide (bitFin.val = 1))

/-- `bhWriteOnceSepEnv` coincides with the `M = 2` instantiation of `bhWriteOnceSepEnvGen`. -/
theorem bhWriteOnceSepEnv_eq_gen (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    bhWriteOnceSepEnv F d = bhWriteOnceSepEnvGen F d 2 := by
  funext κ _
  refine congrArg (ProbOracleComp.sample (spec := BHWriteOnceSpec) (ProbComp.unifFin 1) >>= ·)
    (funext fun k => ?_)
  fin_cases k <;> simp [bhSepBitProg]

private theorem isQueryBounded_query_bind {ι : Type} {spec : ι → Type} {α : Type}
    (q : ι) (k : spec q → ProbOracleComp spec α) (m : ℕ)
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (m + 1) :=
  (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q)) hk).mono (by omega)

private theorem isQueryBounded_bhSepPrefix (wM : List Bool) :
    OracleComp.IsQueryBounded (bhSepPrefix wM) 9 := by
  have hp1 : OracleComp.IsQueryBounded bhSepPhase1 5 :=
    isQueryBounded_query_bind _ _ 4 fun rA => by
      cases bhLeakWord rA with
      | none => exact .pure _ 4
      | some _ =>
        refine isQueryBounded_query_bind _ _ 3 fun _ =>
          isQueryBounded_query_bind _ _ 2 fun _ => isQueryBounded_query_bind _ _ 1 fun rB => ?_
        cases bhLeakWord rB with
        | none => exact .pure _ 1
        | some _ => exact isQueryBounded_query_bind _ _ 0 fun _ => .pure _ 0
  have hp2 (ab : List Bool × List Bool) : OracleComp.IsQueryBounded (bhSepPhase2 ab) 3 := by
    dsimp only [bhSepPhase2, bhSepPhase2Body]
    exact (OracleComp.IsCostBounded.bind
      (isQueryBounded_query_bind _ _ 1 fun _ => isQueryBounded_query_bind _ _ 0 fun _ => .pure _ 0)
      fun
        | none => .pure _ 1
        | some _ => isQueryBounded_query_bind _ _ 0 fun _ => .pure _ 0).mono (by decide)
  dsimp only [bhSepPrefix]
  refine isQueryBounded_query_bind _ _ 8 fun _ =>
    (OracleComp.IsCostBounded.bind (m := 3) hp1 fun ab? => ?_).mono (by decide)
  cases ab? with
  | none => exact .pure _ 3
  | some ab => exact hp2 ab

private theorem isQueryBounded_bhSepProgElem (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (mElem : F.Carrier desc) :
    OracleComp.IsQueryBounded (bhSepProgElem F desc mElem) 10 := by
  dsimp only [bhSepProgElem, bhSepTailCheckElem]
  refine (OracleComp.IsCostBounded.bind (m := 1) (isQueryBounded_bhSepPrefix _) fun tri? => ?_).mono
    (by decide)
  cases tri? with
  | none => exact .pure _ 1
  | some _ => exact isQueryBounded_query_bind _ _ 0 fun _ => .pure _ 0

/-- `bhWriteOnceSepEnvGen` makes at most `11` calls (`1` coin draw and `10` oracle queries) at
every security parameter. -/
theorem bhWriteOnceSepEnvGen_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (M : ℕ+) : (bhWriteOnceSepEnvGen F d M).PolyBounded (Polynomial.C 11) := fun κ _ => by
  rw [Polynomial.eval_C]
  exact (OracleComp.IsCostBounded.bind (by
      rw [ProbOracleComp.sample_unifFin]
      exact OracleComp.IsCostBounded.query (Sum.inl _)) fun _ =>
    isQueryBounded_bhSepProgElem F (d κ) _).mono (by decide)

/-- `bhWriteOnceSepEnvGen` makes at most `10` external oracle queries at every security parameter
(private coin draws do not count toward `ProbOracleComp.IsQueryBounded`). -/
theorem bhWriteOnceSepEnvGen_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (M : ℕ+) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (bhWriteOnceSepEnvGen F d M κ z) 10 :=
  (OracleComp.IsCostBounded.bind
    (ProbOracleComp.isCostBounded_sample (spec := BHWriteOnceSpec) (fun _ => 1)
      (ProbComp.unifFin M.natPred))
    fun _ => (isQueryBounded_bhSepProgElem F (d κ) _).of_le fun q => by cases q <;> simp).mono
    (by decide)

/-- `bhWriteOnceSepEnv` makes at most `11` calls (`1` coin draw and `10` oracle queries) at every
security parameter. -/
theorem bhWriteOnceSepEnv_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    (bhWriteOnceSepEnv F d).PolyBounded (Polynomial.C 11) := by
  rw [bhWriteOnceSepEnv_eq_gen]
  exact bhWriteOnceSepEnvGen_polyBounded F d 2

/-- `bhWriteOnceSepEnv` makes at most `10` external oracle queries at every security parameter. -/
theorem bhWriteOnceSepEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (bhWriteOnceSepEnv F d κ z) 10 := by
  rw [bhWriteOnceSepEnv_eq_gen]
  exact bhWriteOnceSepEnvGen_isQueryBounded F d 2 κ z

/-! ### Real-world probability `1` under `withWriteOnce .nonErasing` -/

private theorem bhSepPhase2Elem_real_pure (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (mElem : F.Carrier (d κ)) (a b : ℕ)
    (tapes : Fin 2 → List (PartyActivationRecord SmtInput (List Bool) BHView))
    (ht1 : firstLoggedCoin (some (tapes 1)) = some b) (tr : Fin 2 → List BHWOView) :
    let q := F.order (d κ); let g := F.generator (d κ)
    let wA := F.encode (d κ) ((a : ZMod q) • g)
    let wB := F.encode (d κ) ((b : ZMod q) • g)
    let R := adaptiveRouter .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing) κ ∅
    (closeEval (R.runFrom (bhSepPhase2 (wA, wB) >>= bhSepTailCheckElem F (d κ) mElem)
      (AdaptiveRouterState.mk ⟨bhHonestStateBDel F (d κ) mElem a b, tapes⟩ ∅ tr))).map Prod.fst =
      PMF.pure true := by
  intro q g wA wB R
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hpubC : (bhHonestStateC F (d κ) mElem a b).pubC =
      some (F.encode (d κ) (mElem + (a : ZMod q) • ((b : ZMod q) • g))) := rfl
  dsimp only [bhSepPhase2, bhSepPhase2Body]
  simp only [bind_assoc]
  refine (bhWriteOnce_step_party F d κ 0 .recv _ _ tr).trans ?_
  simp only [↓reduceIte, bhSenderStep_honest_finish, recordCoins, recordCoinsFrom_pure,
    closeEval_pure, PMF.pure_bind]
  generalize hT : (fun j : Fin 2 => if j = 0 then tapes 0 ++ _ else tapes j) = tapes₁
  have ht1' : firstLoggedCoin (some (tapes₁ 1)) = some b := by simpa [← hT, hne] using ht1
  clear hT
  refine (bhWriteOnce_step_net F d κ .leakC _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind]
  simp only [hpubC, bhLeakWord, pure_bind, bind_assoc]
  refine (bhWriteOnce_step_status F d κ _ _ _).trans ?_
  simp only [isEmptyCorrupt, decide_true, ↓reduceIte, bhSepTailCheckElem]
  refine (bhWriteOnce_step_corrupt1 F d κ _ _ _).trans ?_
  uc_norm [bhCorruptReport, bhSepCheckElem, ht1', wA, wB, q, g, F.decode_encode, smul_smul,
    mul_comm, and_self, decide_true]

private theorem bhSepProgElem_real_pure (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (mElem : F.Carrier (d κ)) (tr : Fin 2 → List BHWOView) :
    let R := adaptiveRouter .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing) κ ∅
    (closeEval (R.runFrom (bhSepProgElem F (d κ) mElem)
      (AdaptiveRouterState.mk ⟨{}, fun _ => []⟩ ∅ tr))).map Prod.fst = PMF.pure true := by
  intro R
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hpubA (a : ℕ) : (bhHonestStateA F (d κ) mElem a).pubA =
      some (F.encode (d κ) ((a : ZMod (F.order (d κ))) • F.generator (d κ))) := rfl
  have hpubB (a b : ℕ) : (bhHonestStateB F (d κ) mElem a b).pubB =
      some (F.encode (d κ) ((b : ZMod (F.order (d κ))) • F.generator (d κ))) := rfl
  dsimp only [bhSepProgElem, bhSepPrefix, bhSepPhase1]
  simp only [bind_assoc]
  refine (bhWriteOnce_step_party F d κ 0 (.send _) _ _ _).trans ?_
  simp only [↓reduceIte, bhSenderStep_honest_fresh, recordCoins_map_unifFinVal, closeEval_bind,
    closeEval_sample, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun aFin _ => ?_).trans (PMF.bind_const _ _)
  rw [recordCoinsFrom_pure, closeEval_pure, PMF.pure_bind]; dsimp only
  generalize hT₁ : (fun j : Fin 2 => if j = 0 then _ else []) = tapes₁
  have ht1 : tapes₁ 1 = [] := by simp [← hT₁, hne]
  clear hT₁
  refine (bhWriteOnce_step_net F d κ .leakA _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind]
  simp only [hpubA, bhLeakWord, bind_assoc]
  refine (bhWriteOnce_step_net F d κ (.deliverA _) _ _ _).trans ?_
  rw [bhNetStep, bhDeliverA_honest_fresh, closeEval_pure, PMF.pure_bind]; dsimp only
  refine (bhWriteOnce_step_party F d κ 1 .recv _ _ _).trans ?_
  simp only [hne, ↓reduceIte, bhRecvStep_honest_afterA, recordCoins_map_unifFinVal, closeEval_bind,
    closeEval_sample, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun bFin _ => ?_).trans (PMF.bind_const _ _)
  rw [recordCoinsFrom_pure, closeEval_pure, PMF.pure_bind]; dsimp only
  generalize hT₂ : (fun j : Fin 2 => if j = 1 then tapes₁ 1 ++ _ else tapes₁ j) = tapes₂
  have ht1' : firstLoggedCoin (some (tapes₂ 1)) = some bFin.val := by
    simp [← hT₂, ht1, firstLoggedCoin]
  clear hT₂
  refine (bhWriteOnce_step_net F d κ .leakB _ _ _).trans ?_
  rw [bhNetStep, closeEval_pure, PMF.pure_bind]
  simp only [hpubB, bind_assoc]
  refine (bhWriteOnce_step_net F d κ (.deliverB _) _ _ _).trans ?_
  rw [bhNetStep, bhDeliverB_honest_afterB, closeEval_pure, PMF.pure_bind]
  simp only [pure_bind]
  exact bhSepPhase2Elem_real_pure F d κ mElem aFin.val bFin.val tapes₂ ht1' _

/-- In the real execution on `(bhOTPChannel F d).withWriteOnce .nonErasing` against the adaptive
dummy adversary (`C₀ = ∅`), `bhWriteOnceSepEnvGen F d M` outputs `true` with probability `1`. -/
theorem eval_adaptiveExec_bhWriteOnceSepEnvGen_real (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (M : ℕ+) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhWriteOnceSepEnvGen F d M) κ z).eval = PMF.pure true := by
  let P := (bhOTPChannel F d).withWriteOnce .nonErasing
  let R := adaptiveRouter .adaptive P κ ∅
  let ws₀ : BHWOState := ⟨{}, fun _ => []⟩
  let rs₀ : R.State := AdaptiveRouterState.mk ws₀ ∅ (fun i => [P.view κ i ws₀])
  have hfold : P.applyInitialCorruptions κ ∅ ws₀ = ws₀ :=
    (withWriteOnce_applyInitialCorruptions_eq (bhOTPChannel F d) .nonErasing κ ∅ ws₀).trans
      (by rw [applyInitialCorruptions_bhOTPChannel]; rfl)
  have hinit : R.init.eval = PMF.pure rs₀ := by
    change ProbComp.eval ((fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) <$> pure ({} : BHState) >>=
      fun s₀ => pure (AdaptiveRouterState.mk (P.applyInitialCorruptions κ ∅ s₀) ∅
        (fun i => [P.view κ i (P.applyInitialCorruptions κ ∅ s₀)]) : R.State)) = PMF.pure rs₀
    uc_norm [hfold]
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_of_init_pure R _ hinit]
  uc_norm [bhWriteOnceSepEnvGen]
  exact (PMF.bind_congr_on_support _ _ _ fun k _ =>
    bhSepProgElem_real_pure F d κ _ _).trans (PMF.bind_const _ _)

/-- In the real execution on `(bhOTPChannel F d).withWriteOnce .nonErasing` against the adaptive
dummy adversary (`C₀ = ∅`), `bhWriteOnceSepEnv` outputs `true` with probability `1`. -/
theorem eval_adaptiveExec_bhWriteOnceSepEnv_real (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhWriteOnceSepEnv F d) κ z).eval = PMF.pure true := by
  rw [bhWriteOnceSepEnv_eq_gen]
  exact eval_adaptiveExec_bhWriteOnceSepEnvGen_real F d 2 κ z

/-! ### Ideal-world probability `≤ M⁻¹` for every simulator `S` -/

private def bhSepGoodElem (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (mElem : F.Carrier desc) (t : BHWordTriple) : Prop :=
  ∃ (aElem bElem cElem : F.Carrier desc) (b : ℕ),
    F.decode desc t.wA = some aElem ∧ F.decode desc t.wB = some bElem ∧
    F.decode desc t.wC = some cElem ∧
    (b : ZMod (F.order desc)) • F.generator desc = bElem ∧
    mElem + (b : ZMod (F.order desc)) • aElem = cElem

private def bhSepGoodOptElem (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (mElem : F.Carrier desc) : Option BHWordTriple → Prop
  | some t => bhSepGoodElem F desc mElem t
  | none => False

private theorem bhSepGoodElem_of_check {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {mElem : F.Carrier desc} {t : BHWordTriple} {rep : CorruptionReport BHWOView}
    (h : bhSepCheckElem F desc mElem t.wA t.wB t.wC rep = true) :
    bhSepGoodElem F desc mElem t := by
  dsimp only [bhSepCheckElem] at h
  split at h
  · obtain ⟨h1, h2⟩ := of_decide_eq_true h
    exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, h1, h2⟩
  · cases h

private theorem bhSepGoodOptElem_disjoint (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {M : ℕ} (hMq : M ≤ F.order desc) (j₁ j₂ : Fin M) (hne : j₁ ≠ j₂) (o : Option BHWordTriple)
    (h1 : bhSepGoodOptElem F desc ((j₁.val : ZMod (F.order desc)) • F.generator desc) o)
    (h2 : bhSepGoodOptElem F desc ((j₂.val : ZMod (F.order desc)) • F.generator desc) o) :
    False := by
  cases o with
  | none => exact h1
  | some t =>
    obtain ⟨a₁, b₁, c₁, k₁, hA₁, hB₁, hC₁, hbg₁, hmc₁⟩ := h1
    obtain ⟨a₂, b₂, c₂, k₂, hA₂, hB₂, hC₂, hbg₂, hmc₂⟩ := h2
    obtain rfl : a₁ = a₂ := Option.some.inj (hA₁.symm.trans hA₂)
    obtain rfl : b₁ = b₂ := Option.some.inj (hB₁.symm.trans hB₂)
    obtain rfl : c₁ = c₂ := Option.some.inj (hC₁.symm.trans hC₂)
    rw [F.smul_generator_injective desc (hbg₁.trans hbg₂.symm)] at hmc₁
    have hval := congrArg ZMod.val
      (F.smul_generator_injective desc (add_right_cancel (hmc₁.trans hmc₂.symm)))
    have : NeZero (F.order desc) := ⟨Nat.Prime.ne_zero (F.prime_order desc)⟩
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hMq),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hMq)] at hval
    exact hne (Fin.ext hval)

private theorem pmf_bind_le_map_indicator {α β : Type} (ν : PMF (α × β)) (P : α → Prop)
    [DecidablePred P] (g : α × β → PMF Bool) (hg : ∀ a b, ¬P a → g (a, b) true = 0) :
    ν.bind g true ≤ ∑' a, (ν.map Prod.fst) a * if P a then (1 : ℝ≥0∞) else 0 := by
  rw [PMF.bind_apply]
  have hrhs : ∑' a, (ν.map Prod.fst) a * (if P a then (1 : ℝ≥0∞) else 0) =
      ∑' y, ν y * if P y.1 then (1 : ℝ≥0∞) else 0 := by
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    rw [tsum_eq_single y.1 (fun o ho => by simp [ho])]
    simp only [↓reduceIte]
  rw [hrhs]
  refine tsum_le_tsum fun ⟨a, b⟩ => mul_le_mul' le_rfl ?_
  by_cases h : P a
  · simp [h, PMF.coe_le_one]
  · simp [h, hg a b h]

private theorem fsmtWOExec_dead_runFrom {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (S : FsmtWOSim) (κ : ℕ) (prog : ProbOracleComp BHWriteOnceSpec α)
    (st : (S.machine κ).State × FsmtWORouterState) (hd : fsmtWODead st.2 = true)
    {x : α × ((S.machine κ).State × FsmtWORouterState)}
    (hx : x ∈ (closeEval ((adaptiveExecMachine .adaptive
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ).runFrom prog st)).support) :
    fsmtWODead x.2.2 = true :=
  Machine.mem_support_closeEval_runFrom_invariant
    (adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ)
    (fun _ => True) (fun a b => fsmtWODead a.2 = true → fsmtWODead b.2 = true)
    (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) st hx
    (fun q ⟨sA, r⟩ {y} _ hy hd' => fsmtWOExec_dead_keep F d S κ q sA r hd' hy) hd

private theorem bhSepPhase2_out_none {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {S : FsmtWOSim} {κ : ℕ} {ab : List Bool × List Bool}
    {st : (S.machine κ).State × FsmtWORouterState}
    {y : Option BHWordTriple × ((S.machine κ).State × FsmtWORouterState)}
    (hy : y ∈ (closeEval ((adaptiveExecMachine .adaptive
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ).runFrom
      (bhSepPhase2 ab) st)).support) (hdy : fsmtWODead y.2.2 = true) : y.1 = none := by
  let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
  let M := adaptiveExecMachine .adaptive Fwo S κ
  uc_norm [bhSepPhase2] at hy
  supp_cases hy with ⟨⟨o, sA, r⟩, -, hy⟩
  cases o with
  | none =>
    uc_norm at hy
    supp_cases hy
    rfl
  | some t =>
    have hst : (M.handle (.inl .status)).run (sA, r) = pure (r.corrupted, (sA, r)) :=
      adaptiveExecMachine_handle_inl_status .adaptive Fwo S κ sA r
    dsimp only [M, Fwo] at hst
    uc_norm! [hst] at hy
    supp_cases hy
    simp [isEmptyCorrupt, of_decide_eq_true hdy]

private theorem bhSepPhase2_dead_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (ab : List Bool × List Bool)
    (st : (S.machine κ).State × FsmtWORouterState) (hd : fsmtWODead st.2 = true) :
    let M := adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ
    (closeEval (M.runFrom (bhSepPhase2 ab) st)).map Prod.fst = PMF.pure none := by
  intro M
  refine (PMF.bind_congr_on_support _ _ _ fun y hy => ?_).trans (PMF.bind_const _ _)
  simp [bhSepPhase2_out_none hy (fsmtWOExec_dead_runFrom F d S κ (bhSepPhase2 ab) st hd hy)]

private theorem bhSepPrefix_dead_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (w : List Bool) (st : (S.machine κ).State × FsmtWORouterState)
    (hd : fsmtWODead st.2 = true) :
    let M := adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ
    (closeEval (M.runFrom (bhSepPrefix w) st)).map Prod.fst = PMF.pure none := by
  intro M
  uc_norm [bhSepPrefix]
  refine (PMF.bind_congr_on_support _ _ _ fun x1 hx1 => ?_).trans (PMF.bind_const _ _)
  have hd1 := fsmtWOExec_dead_keep F d S κ _ st.1 st.2 hd hx1
  refine (PMF.bind_congr_on_support _ _ _ fun x2 hx2 => ?_).trans (PMF.bind_const _ _)
  have hd2 := fsmtWOExec_dead_runFrom F d S κ bhSepPhase1 x1.2 hd1 hx2
  cases x2.1 with
  | none => uc_norm
  | some ab => exact bhSepPhase2_dead_none F d S κ ab x2.2 hd2

private theorem bhSepPrefix_step_honest (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (hc0 : S.initial κ = ∅) (sS : (S.machine κ).State)
    (w : List Bool) (hw : F.isElem (d κ, w) = true) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let M := adaptiveExecMachine .adaptive Fwo S κ
    let ws₀ : FsmtWOState := ⟨{ smt := { secParam := κ } }, fun _ => []⟩
    let rs₀ : FsmtWORouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fwo.view κ i ws₀])
    let r0 : PartyActivationRecord SmtInput (List Bool) (Option (List Bool)) :=
      { input := .send w, output := none, coins := [], postView := some w }
    let ws₁ : FsmtWOState :=
      ⟨{ smt := { secParam := κ, msg := some w } }, fun j => if j = 0 then [r0] else []⟩
    let rs₁ : FsmtWORouterState := Fwo.recordSnapshot κ ws₁ ∅ rs₀.trace
    (closeEval (M.runFrom (bhSepPrefix w) (sS, rs₀))).map Prod.fst =
      closeEval (M.runFrom bhSepPhase1 (sS, rs₁) >>= fun x =>
        match x.1 with
        | none => pure none
        | some ab => Prod.fst <$> M.runFrom (bhSepPhase2 ab) x.2) := by
  intro Fwo M ws₀ rs₀ r0 ws₁ rs₁
  dsimp only [bhSepPrefix]
  have hp1 : (M.handle (.inl (.party 0 (.send w)))).run (sS, rs₀) = pure (none, (sS, rs₁)) := by
    refine (adaptiveExecMachine_handle_inl_party .adaptive Fwo S κ 0 (.send w) sS rs₀).trans ?_
    simp only [rs₀, rs₁, ws₀, ws₁, r0, hc0, Finset.notMem_empty, ↓reduceIte, Fwo,
      AdaptiveProtocol.withWriteOnce, fsmtGroupAdaptive, fsmtGroupReveal,
      AdaptiveSmtState.input, StateT.run, recordCoins, recordCoinsFrom_pure, pure_bind,
      List.nil_append, hw, Option.isNone_none, Bool.true_or, Bool.and_self]
    rfl
  uc_norm [bhSepPrefix, hp1]
  refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  cases x.1 <;> uc_norm

private theorem queriesSatisfy_bhSepPhase1 :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (SafeSepPartyQ true) (fun _ => True))) bhSepPhase1 := by
  refine .bind (.query trivial) fun rA => ?_
  cases bhLeakWord rA with
  | none => exact .pure _
  | some _ =>
    refine .bind (.query trivial) fun _ => .bind (.query rfl) fun _ =>
      .bind (.query trivial) fun rB => ?_
    cases bhLeakWord rB with
    | none => exact .pure _
    | some _ => exact .bind (.query trivial) fun _ => .pure _

private theorem queriesSatisfy_bhSepPhase2 (ab : List Bool × List Bool) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (SafeSepPartyQ false) (fun _ => True)))
      (bhSepPhase2 ab) := by
  have hb : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (SafeSepPartyQ false) (fun _ => True)))
      (bhSepPhase2Body ab) :=
    .bind (.query rfl) fun _ => .bind (.query trivial) fun _ => .pure _
  refine .bind hb fun t? => ?_
  cases t? with
  | none => exact .pure _
  | some _ => exact .bind (.query trivial) fun _ => .pure _

private theorem bhSepPrefix_map_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (sS : (S.machine κ).State) (w₁ w₂ : List Bool)
    (hw₁ : F.isElem (d κ, w₁) = true) (hw₂ : F.isElem (d κ, w₂) = true) (t : BHWordTriple) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let M := adaptiveExecMachine .adaptive Fwo S κ
    let ws₀ : FsmtWOState :=
      ⟨{ smt := { secParam := κ }, senderCorrupt := decide ((0 : Fin 2) ∈ S.initial κ) },
       fun _ => []⟩
    let rs₀ : FsmtWORouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fwo.view κ i ws₀])
    (closeEval (M.runFrom (bhSepPrefix w₁) (sS, rs₀))).map Prod.fst (some t) ≤
      (closeEval (M.runFrom (bhSepPrefix w₂) (sS, rs₀))).map Prod.fst (some t) := by
  intro Fwo M ws₀ rs₀
  by_cases hc0 : S.initial κ = ∅
  · let ws0 : FsmtWOState := ⟨{ smt := { secParam := κ } }, fun _ => []⟩
    have hws : ws₀ = ws0 := by simp [ws₀, ws0, hc0]
    dsimp only [rs₀]
    rw [hws]
    change (PMF.map Prod.fst (closeEval ((adaptiveExecMachine .adaptive Fwo S κ).runFrom
        (bhSepPrefix w₁) (sS, _)))) (some t) ≤
      (PMF.map Prod.fst (closeEval ((adaptiveExecMachine .adaptive Fwo S κ).runFrom
        (bhSepPrefix w₂) (sS, _)))) (some t)
    rw [bhSepPrefix_step_honest F d S κ hc0 sS w₁ hw₁,
        bhSepPrefix_step_honest F d S κ hc0 sS w₂ hw₂]
    let mkR (w : List Bool) : FsmtWORouterState :=
      let r0 : PartyActivationRecord SmtInput (List Bool) (Option (List Bool)) :=
        { input := .send w, output := none, coins := [], postView := some w }
      Fwo.recordSnapshot κ
        ⟨{ smt := { secParam := κ, msg := some w } }, fun j => if j = 0 then [r0] else []⟩
        ∅ (AdaptiveRouterState.mk ws0 (S.initial κ) (fun i => [Fwo.view κ i ws0])).trace
    let f (x : Option (List Bool × List Bool) × ((S.machine κ).State × FsmtWORouterState)) :
        ProbOracleComp OracleSpec.empty (Option BHWordTriple) :=
      match x.1 with
      | none => pure none
      | some ab => Prod.fst <$> M.runFrom (bhSepPhase2 ab) x.2
    have hzero : ∀ a sA r, fsmtWODead r = true → closeEval (f (a, sA, r)) (some t) = 0 :=
      fun a sA r hr => by
        cases a with
        | none => simp [f, closeEval_pure]
        | some ab =>
          exact (congrArg (fun μ : PMF _ => μ (some t)) ((closeEval_map _ _).trans
            (bhSepPhase2_dead_none F d S κ ab (sA, r) hr))).trans (by simp)
    refine fsmtWOExec_couple F d S κ true w₁ w₂ bhSepPhase1 queriesSatisfy_bhSepPhase1 sS
      (mkR w₁) (mkR w₂) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ f f (some t)
      (fun ab? sA t₁ t₂ ht => ?_) hzero
    cases ab? with
    | none => exact le_rfl
    | some ab =>
      dsimp only [f]
      have hmask : closeEval (Prod.fst <$> M.runFrom (bhSepPhase2 ab) (sA, t₁)) (some t) =
          closeEval (M.runFrom (bhSepPhase2 ab) (sA, t₁) >>= fun x =>
            pure (if fsmtWODead x.2.2 then none else x.1)) (some t) := by
        rw [closeEval_map, closeEval_bind]
        refine congrArg (fun μ : PMF _ => μ (some t))
          (PMF.bind_congr_on_support _ _ _ fun x hx => ?_)
        rw [closeEval_pure]
        by_cases hd : fsmtWODead x.2.2 = true <;> simp [hd, bhSepPhase2_out_none hx]
      have hg : closeEval (Prod.fst <$> M.runFrom (bhSepPhase2 ab) (sA, t₂)) (some t) =
          closeEval (M.runFrom (bhSepPhase2 ab) (sA, t₂) >>= fun x => pure x.1) (some t) := by
        uc_norm
      refine (hmask.le.trans ?_).trans hg.symm.le
      exact fsmtWOExec_couple F d S κ false w₁ w₂ (bhSepPhase2 ab) (queriesSatisfy_bhSepPhase2 ab)
        sA t₁ t₂ ⟨ht.cor1, ht.cor2, ht.sc1, ht.sc2, ht.msg1, ht.msg2, ht.fieldsEq,
          fun h => nomatch h⟩ _ _ (some t) (fun a _ _ _ h' => by simp [fsmtWODead, h'.cor1])
        (fun _ _ _ hx => by simp [hx, closeEval_pure])
  · exact (congrArg (fun μ : PMF _ => μ (some t))
      (bhSepPrefix_dead_none F d S κ w₁ (sS, rs₀) (decide_eq_true hc0))).le.trans (by simp)

private theorem bhSepProgElem_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (κ : ℕ) (mElem : F.Carrier (d κ))
    (st : (S.machine κ).State × FsmtWORouterState)
    [DecidablePred (bhSepGoodOptElem F (d κ) mElem)] :
    let M := adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ
    (closeEval (M.runFrom (bhSepProgElem F (d κ) mElem) st)).map Prod.fst true ≤
      ∑' o, ((closeEval (M.runFrom (bhSepPrefix (F.encode (d κ) mElem)) st)).map Prod.fst) o *
        if bhSepGoodOptElem F (d κ) mElem o then (1 : ℝ≥0∞) else 0 := by
  intro M
  uc_norm [bhSepProgElem]
  refine pmf_bind_le_map_indicator _ (bhSepGoodOptElem F (d κ) mElem) _ fun o st' hng => ?_
  cases o with
  | none =>
    uc_norm [bhSepTailCheckElem]
    simp [PMF.pure_apply]
  | some t =>
    uc_norm [bhSepTailCheckElem]
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun x => mul_eq_zero_of_right _ ?_
    cases hrep : bhCorruptReport x.1 with
    | none => simp
    | some rep =>
      have hchk : bhSepCheckElem F (d κ) mElem t.wA t.wB t.wC rep = false :=
        Bool.eq_false_iff.mpr fun ht => hng (bhSepGoodElem_of_check ht)
      simp [hchk]

private theorem bhSepGen_ideal_le_inv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FsmtWOSim) (M : ℕ+) (κ : ℕ) (hMq : (M : ℕ) ≤ F.order (d κ))
    (sS : (S.machine κ).State) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let R := adaptiveExecMachine .adaptive Fwo S κ
    let ws₀ : FsmtWOState :=
      ⟨{ smt := { secParam := κ }, senderCorrupt := decide ((0 : Fin 2) ∈ S.initial κ) },
       fun _ => []⟩
    let rs₀ : FsmtWORouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fwo.view κ i ws₀])
    (closeEval (R.runFrom (ProbOracleComp.sample (spec := BHWriteOnceSpec)
      (ProbComp.unifFin M.natPred) >>= fun k =>
        bhSepProgElem F (d κ) ((k.val : ZMod (F.order (d κ))) • F.generator (d κ)))
      (sS, rs₀))).map Prod.fst true ≤ ((M : ℕ) : ℝ≥0∞)⁻¹ := by
  intro Fwo R ws₀ rs₀
  classical
  have hcast : M.natPred + 1 = (M : ℕ) := PNat.natPred_add_one M
  have hfin : ∑ j : Fin (M.natPred + 1),
      (closeEval (R.runFrom (bhSepProgElem F (d κ)
        ((j.val : ZMod (F.order (d κ))) • F.generator (d κ))) (sS, rs₀))).map Prod.fst true ≤
      1 := by
    have hbound := Probability.PMF.sum_toOuterMeasure_le_one
      ((closeEval (R.runFrom (bhSepPrefix (F.encode (d κ) 0)) (sS, rs₀))).map Prod.fst)
      Finset.univ (B := fun j : Fin (M.natPred + 1) =>
        {o | bhSepGoodOptElem F (d κ) ((j.val : ZMod (F.order (d κ))) • F.generator (d κ)) o})
      fun j₁ _ j₂ _ hne => Set.disjoint_left.mpr fun o h₁ h₂ =>
        bhSepGoodOptElem_disjoint F (d κ) (hcast ▸ hMq) j₁ j₂ hne o h₁ h₂
    simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq] at hbound
    refine (Finset.sum_le_sum fun j _ => (bhSepProgElem_ideal_le F d S κ _ (sS, rs₀)).trans
      (tsum_le_tsum fun o => ?_)).trans hbound
    cases o with
    | none => simp [bhSepGoodOptElem]
    | some t =>
      dsimp only
      split_ifs
      · rw [mul_one]
        exact bhSepPrefix_map_le F d S κ sS
          (F.encode (d κ) ((j.val : ZMod (F.order (d κ))) • F.generator (d κ)))
          (F.encode (d κ) 0) (F.isElem_encode _ _) (F.isElem_encode _ _) t
      · simp
  uc_norm
  rw [PMF.bind_apply, ProbComp.eval_unifFin, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum, ← hcast]
  exact (mul_le_mul_of_nonneg_left hfin zero_le).trans (by rw [mul_one])

/-- For **every** unrestricted adaptive simulator `S`, the ideal execution of
`bhWriteOnceSepEnvGen F d M` against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` outputs
`true` with probability at most `(M : ℝ≥0∞)⁻¹` whenever `M ≤ F.order (d κ)`. -/
theorem eval_adaptiveExec_bhWriteOnceSepEnvGen_ideal_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    {M : ℕ+} (κ : ℕ) (hMq : (M : ℕ) ≤ F.order (d κ)) (z : List Bool) :
    (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S
      (bhWriteOnceSepEnvGen F d M) κ z).eval true ≤ ((M : ℕ) : ℝ≥0∞)⁻¹ := by
  let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
  let wsInit : FsmtWOState := ⟨{ smt := { secParam := κ } }, fun _ => []⟩
  let ws₀ : FsmtWOState :=
    ⟨{ smt := { secParam := κ }, senderCorrupt := decide ((0 : Fin 2) ∈ S.initial κ) },
     fun _ => []⟩
  have hfold : Fwo.applyInitialCorruptions κ (S.initial κ) wsInit = ws₀ := by
    have hfin : List.finRange 2 = [0, 1] := by decide
    refine (withWriteOnce_applyInitialCorruptions_eq (fsmtGroupAdaptive F d) .nonErasing κ
      (S.initial κ) wsInit).trans ?_
    simp only [AdaptiveProtocol.applyInitialCorruptions, hfin, List.foldl_cons, List.foldl_nil,
      fsmtGroupAdaptive, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ite_self, wsInit, ws₀]
    by_cases h0 : (0 : Fin 2) ∈ S.initial κ <;>
      simp only [h0, ↓reduceIte, decide_true, decide_false] <;> rfl
  change closeEval ((adaptiveExecMachine .adaptive Fwo S κ).link
    (bhWriteOnceSepEnvGen F d M κ z)) true ≤ ((M : ℕ) : ℝ≥0∞)⁻¹
  dsimp only [Machine.link]
  refine (congrArg (fun p => closeEval p true)
    (sample_adaptiveExecMachine_init .adaptive Fwo S κ _)).le.trans ?_
  change closeEval (ProbOracleComp.sample ((fun s₀ => WriteOnceState.mk s₀ (fun _ => [])) <$>
    pure ({ smt := { secParam := κ } } : AdaptiveSmtState)) >>= fun _ => _) true ≤
      ((M : ℕ) : ℝ≥0∞)⁻¹
  rw [map_pure, ProbOracleComp.sample_pure, pure_bind, closeEval_bind, closeEval_sample,
    PMF.bind_apply]
  refine (tsum_le_tsum (g := fun sS => (S.machine κ).init.eval sS * ((M : ℕ) : ℝ≥0∞)⁻¹) fun sS =>
    mul_le_mul' le_rfl (by
      rw [closeEval_map, hfold]
      exact bhSepGen_ideal_le_inv F d S M κ hMq sS)).trans ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- For **every** adaptive simulator `S` (without complexity or call-budget restrictions), the
ideal execution of `bhWriteOnceSepEnv` against `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`
outputs `true` with probability at most `1 / 2`. -/
theorem eval_adaptiveExec_bhWriteOnceSepEnv_ideal_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S
      (bhWriteOnceSepEnv F d) κ z).eval true ≤ 1 / 2 := by
  rw [bhWriteOnceSepEnv_eq_gen, one_div]
  simpa using eval_adaptiveExec_bhWriteOnceSepEnvGen_ideal_le F d S (M := 2) κ
    (Nat.Prime.two_le (F.prime_order (d κ))) z

/-! ### Headline separation theorems -/

/-- Original result in this library's model: parameterized adaptive non-erasing separation showing
that for every positive `M ≤ F.order (d κ)` and every unrestricted simulator `S`,
`bhWriteOnceSepEnvGen F d M` separates `(bhOTPChannel F d).withWriteOnce .nonErasing` (dummy
adversary, `C₀ = ∅`) from `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with concrete
advantage at least `1 - M⁻¹` (`10` external queries, `11` total calls). -/
theorem advantage_bhOTP_withWriteOnce_ge_one_sub_inv (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    {M : ℕ+} (κ : ℕ) (hMq : (M : ℕ) ≤ F.order (d κ)) (z : List Bool) :
    (1 - ((M : ℕ) : ℝ≥0)⁻¹) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel F d).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen F d M) κ z := by
  have hideal : Game.succProbability
      (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S
        (bhWriteOnceSepEnvGen F d M) κ z).eval ≤ ((M : ℕ) : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using
      eval_adaptiveExec_bhWriteOnceSepEnvGen_ideal_le F d S κ hMq z
  rw [adaptiveAdvantage, eval_adaptiveExec_bhWriteOnceSepEnvGen_real F d M κ z]
  exact Game.tsub_le_advantage_of_le (by simp [Game.succProbability]) hideal

private theorem one_sub_inv_two_eq_half :
    (1 : ℝ≥0) - (((2 : ℕ+) : ℕ) : ℝ≥0)⁻¹ = 1 / 2 := by
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

/-- Original result in this library's model: unconditional `≥ 1 / 2` adaptive separation showing
that for every simulator `S`, `bhWriteOnceSepEnv` distinguishes
`(bhOTPChannel F d).withWriteOnce .nonErasing` (with the dummy adversary, `C₀ = ∅`) from
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with advantage at least `1 / 2`. -/
theorem advantage_bhOTP_withWriteOnce_ge_half (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) (z : List Bool) :
    (1 / 2 : ℝ≥0) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel F d).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S (bhWriteOnceSepEnv F d) κ z := by
  rw [bhWriteOnceSepEnv_eq_gen, ← one_sub_inv_two_eq_half]
  exact advantage_bhOTP_withWriteOnce_ge_one_sub_inv F d S (M := 2) κ
    (Nat.Prime.two_le (F.prime_order (d κ))) z

/-- Concrete impossibility in `AdaptiveEmulatesWithin`:
`(bhOTPChannel F d).withWriteOnce .nonErasing` cannot adaptively emulate
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with any concrete error satisfying
`ε 1 (Polynomial.C 11) κ < 1 - (M : ℝ≥0)⁻¹` (for `M ≤ F.order (d κ)`). At `M = 1` the error
bound `< 0` is unsatisfiable, so the statement has content only for `M ≥ 2`. -/
theorem not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {M : ℕ+} (κ : ℕ)
    (hMq : (M : ℕ) ≤ F.order (d κ))
    (hε : ε 1 (Polynomial.C 11) κ < 1 - ((M : ℕ) : ℝ≥0)⁻¹) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel F d).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _
    (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) 1
    (adaptiveDummyAdversary_polyBounded (fun _ => ∅) BHNetQ BHNetR)
  exact absurd ((advantage_bhOTP_withWriteOnce_ge_one_sub_inv F d S κ hMq []).trans
    (hadv (bhWriteOnceSepEnvGen F d M) (Polynomial.C 11)
      (bhWriteOnceSepEnvGen_polyBounded F d M) κ []))
    (not_le_of_gt hε)

/-- Original result in this library's model: concrete impossibility showing
`(bhOTPChannel F d).withWriteOnce .nonErasing` cannot concretely adaptively emulate
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with any error `ε` satisfying
`ε 1 (Polynomial.C 11) κ < 1 / 2`. -/
theorem not_adaptiveEmulatesWithin_bhOTP_withWriteOnce (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (κ : ℕ) (hε : ε 1 (Polynomial.C 11) κ < 1 / 2) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel F d).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) g ε :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound F d g ε (M := 2) κ
    (Nat.Prime.two_le (F.prime_order (d κ))) (one_sub_inv_two_eq_half.symm ▸ hε)

/-- Original result in this library's model: asymptotic impossibility showing
`(bhOTPChannel F d).withWriteOnce .nonErasing` does not adaptively emulate
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` in the call-bounded adaptive UC model. -/
theorem not_adaptiveEmulates_bhOTP_withWriteOnce (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) :
    ¬ AdaptiveEmulates .adaptive
        ((bhOTPChannel F d).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) := by
  intro h
  obtain ⟨S, _, _, hadv⟩ := h _ _
    (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) 1
    (adaptiveDummyAdversary_polyBounded (fun _ => ∅) BHNetQ BHNetR)
  obtain ⟨ν, hν, hbound⟩ := hadv (Polynomial.C 11)
  obtain ⟨κ, hκ⟩ := ((hν 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
  simp only [pow_zero, one_mul] at hκ
  exact absurd ((advantage_bhOTP_withWriteOnce_ge_half F d S κ []).trans
    (hbound (bhWriteOnceSepEnv F d) (bhWriteOnceSepEnv_polyBounded F d) κ []))
    (not_le_of_gt hκ)

end Cslib.Crypto.Protocols.UC
