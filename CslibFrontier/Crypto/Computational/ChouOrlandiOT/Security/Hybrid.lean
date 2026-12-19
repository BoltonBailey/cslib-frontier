/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.CloseTo -- shake: keep
import CslibFrontier.Crypto.Game.Order -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag -- shake: keep
import CslibFrontier.Probability.BitString.List -- shake: keep
import CslibFrontier.Probability.PMF.Bind -- shake: keep
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Hybrid game equivalence for Chou–Orlandi OT up to `coBad`

Proves the three hybrid game hops bridging `coSenderRealGame` and `coSenderIdealGame` with `coSim`
up to the both-keys-queried bad event (`coBad`) and zero-exponent event (`coSimBadOrZeroGame`):

1. `advantage_coSenderRealGame_coRealUniformGame_le`: uniform `ZMod q` exponent and functional RO.
2. `advantage_coSimJointUniform_coSenderIdeal_le`: folds `coSim` + `coIdealOTHandler` into
   `coSimJointHandler` with uniform `ZMod q` exponent.
3. `advantage_coRealUniform_coSimJointUniform_le`: couples `coSimJointHandler` to
   `coMatchedSimHandler` until `coBad` (`ProbOracleComp.closeTo_runWith_of_untilBad_inv`), then
   collapses onto `coFnRealHandler` via `coSimTable`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coRealUniformGame`, `coSimJointUniformGame`,
  `coSimBadOrZeroGame`: intermediate uniform-exponent real, joint-simulator, and bad-event games.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coBad`, `coBadBool`, `COSimInv`: bad-event
  predicate, Boolean indicator, and structural invariant for `coSimJointHandler`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coSenderRealGame_coRealUniformGame_le`,
  `advantage_coSimJointUniform_coSenderIdeal_le`,
  `advantage_coRealUniform_coSimJointUniform_le`: hybrid game-hop bounds.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSimJointHandler_inv_preserve`: invariant
  preservation for `coSimJointHandler`.
-/

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT PrimeOrderGroupFamily
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

public section

/-! ### Functional-table real game and uniform-exponent hops -/

private abbrev COFnState := (List Bool → Option (List Bool)) × Bool

private noncomputable def coFnLazyStep (msgLen : ℕ) (w : List Bool)
    (tbl : List Bool → Option (List Bool)) :
    PMF (List Bool × (List Bool → Option (List Bool))) :=
  match tbl w with
  | some ans => PMF.pure (ans, tbl)
  | none => (Cslib.BitString.uniformList msgLen).map fun ans =>
      (ans, Function.update tbl w (some ans))

private theorem run_coLazyROHandler_map (msgLen : ℕ) (w : List Bool)
    (cache : List (List Bool × List Bool)) :
    (ProbComp.eval (coLazyROHandler msgLen ((), w) cache)).map
        (fun (a, c') => (a, coLookup c')) =
      coFnLazyStep msgLen w (coLookup cache) := by
  unfold coLazyROHandler coFnLazyStep
  cases h : cache.find? (fun entry => entry.1 == w) with
  | none =>
    simp only [coLookup, h, Option.map_none, BitString.eval_sampleList, pmf_norm]
    exact congrArg ((BitString.uniformList msgLen).map ·)
      (funext fun ans => Prod.ext rfl (coLookup_cons w ans cache))
  | some entry => simp [coLookup, h, pmf_norm]

private noncomputable def coFnRealHandler (msgLen : ℕ) (d : F.Desc) (a : ZMod (F.order d))
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COFnState) :
    PMF (List Bool × COFnState) :=
  if req.1 then (coFnLazyStep msgLen req.2 st.1).map fun p => (p.1, (p.2, st.2))
  else if st.2 then PMF.pure ([], st)
  else if F.isElem (d, req.2) then
    let k0 := F.smul (d, a.val, req.2)
    let k1 := F.smul (d, a.val, F.wordSub d req.2 (F.encode d (a • F.generator d)))
    (coFnLazyStep msgLen k0 st.1).bind fun (pad0, t1) =>
      (coFnLazyStep msgLen k1 t1).bind fun (pad1, t2) =>
        PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [pad0, m0])
          (Cslib.BitString.listXor msgLen [pad1, m1]), (t2, true))
  else PMF.pure ([], (st.1, true))

/-- Real-world game with uniform exponent `a ← ZMod (F.order d)` and functional RO table. -/
noncomputable def coRealUniformGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith (F.coFnRealHandler (msgLen n) d a msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (fun _ => none, false)).map Prod.fst

private theorem coLazyROHandler_len (msgLen : ℕ) (u : Unit × List Bool)
    (c : List (List Bool × List Bool)) (hc : ∀ e ∈ c, e.2.length = msgLen)
    {x : List Bool × List (List Bool × List Bool)}
    (hx : x ∈ (ProbComp.eval (coLazyROHandler msgLen u c)).support) :
    x.1.length = msgLen ∧ ∀ e ∈ x.2, e.2.length = msgLen := by
  unfold coLazyROHandler at hx
  cases hf : c.find? (fun entry => entry.1 == u.2) with
  | none =>
    simp only [hf] at hx
    supp_cases hx [BitString.eval_sampleList] with ⟨y, hy, rfl⟩
    refine ⟨BitString.length_of_mem_support_uniformList hy, fun e he => ?_⟩
    exact (List.mem_cons.mp he).elim (fun h => h ▸ BitString.length_of_mem_support_uniformList hy)
      (hc e)
  | some entry =>
    simp only [hf] at hx; supp_cases hx
    exact ⟨hc entry (List.mem_of_find?_eq_some hf), hc⟩

private theorem coRealHandler_roLenInv (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (q : Bool × List Bool) (s : CORealState)
    (hs : ∀ e ∈ s.roCache, e.2.length = msgLen) (ans : List Bool) (s' : CORealState)
    (hmem : (ans, s') ∈ (ProbComp.eval (F.coRealHandler msgLen d keys m0 m1 q s)).support) :
    ∀ e ∈ s'.roCache, e.2.length = msgLen := by
  unfold coRealHandler at hmem
  split_ifs at hmem with h1 h2
  · supp_cases hmem with ⟨r, hr, _, rfl⟩
    exact (coLazyROHandler_len msgLen ((), q.2) s.roCache hs hr).2
  · supp_cases hmem
    exact hs
  · supp_cases hmem with ⟨otRes, hot, _, rfl⟩
    rw [ProbOracleComp.eval_runState] at hot
    exact ProbOracleComp.runWith_invariant _ _
      (fun u c hc _ _ hx => (coLazyROHandler_len msgLen u c hc hx).2) _ _ hs otRes.1 otRes.2 hot

private theorem coRealHandler_sim_fn (msgLen : ℕ) (d : F.Desc) (aNat : ℕ) (m0 m1 : List Bool)
    (prog : FunctionOracleComp Bool Bool) :
    let keys : COKeyPair := ⟨F.smul (d, aNat, F.encode d (F.generator d)), encNat aNat⟩
    let a : ZMod (F.order d) := aNat
    (ProbOracleComp.runWith (fun q s => ProbComp.eval (F.coRealHandler msgLen d keys m0 m1 q s))
        prog ⟨[], false⟩).map Prod.fst =
      (ProbOracleComp.runWith (F.coFnRealHandler msgLen d a m0 m1) prog
        (fun _ => none, false)).map Prod.fst := by
  intro keys a
  let inv (s : CORealState) : Prop := ∀ e ∈ s.roCache, e.2.length = msgLen
  let proj (s : CORealState) : COFnState := (coLookup s.roCache, s.otUsed)
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ proj inv
    (F.coRealHandler_roLenInv msgLen d keys m0 m1) ?_ prog ⟨[], false⟩ fun _ h => by simp at h
  intro q s hs
  unfold coRealHandler coFnRealHandler
  split_ifs with h1 h2 h3
  · simp only [pmf_norm]
    have hstep := congrArg (PMF.map fun p : List Bool × (List Bool → Option (List Bool)) =>
      (p.1, (p.2, s.otUsed))) (run_coLazyROHandler_map msgLen q.2 s.roCache)
    simpa only [PMF.map, pmf_norm, proj] using hstep
  · simp [proj, pmf_norm]
  · simp only [coSenderEncOracle, h3, ↓reduceIte, ProbOracleComp.eval_runState, runWith_norm,
      pmf_norm]
    have hpk : keys.publicKey = F.encode d (a • F.generator d) := by simp [keys, a, F.smul_encode]
    have hsmul {w : List Bool} (hw : F.isElem (d, w) = true) :
        F.smul (d, ofBits keys.secretKey, w) = F.smul (d, a.val, w) := by
      simpa only [keys, encNat_apply, ofBits_bits] using
        F.smul_ofBits_encNat_eq d (ZMod.natCast_zmod_val a).symm hw
    rw [hsmul h3, hpk, hsmul (F.wordSub_of_isElem d (a • F.generator d) h3)]
    set k0 := F.smul (d, a.val, q.2)
    set k1 := F.smul (d, a.val, F.wordSub d q.2 (F.encode d (a • F.generator d)))
    rw [← run_coLazyROHandler_map msgLen k0 s.roCache, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x0 hx0 => ?_
    have hx0' := coLazyROHandler_len msgLen ((), k0) s.roCache hs hx0
    simp only [Function.comp_def]
    rw [← run_coLazyROHandler_map msgLen k1 x0.2, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x1 hx1 => ?_
    have hx1' := coLazyROHandler_len msgLen ((), k1) x0.2 hx0'.2 hx1
    simp [proj, coSimEncCt, List.take_of_length_le hx0'.1.le, List.take_of_length_le hx1'.1.le]
  · simp [proj, coSenderEncOracle, h3]

private theorem advantage_bind_sampleExp_congr_le (n : ℕ) (d : F.Desc)
    (f : ℕ → Game) (g : ZMod (F.order d) → Game)
    (h : ∀ a, f a = g (a : ZMod (F.order d))) :
    Game.advantage ((ProbComp.eval (F.sampleExp n d)).bind f)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind g) ≤ 1 / 2 ^ n := by
  rw [PMF.bind_congr_on_support (ProbComp.eval (F.sampleExp n d)) f
    (fun a => g (a : ZMod (F.order d))) fun a _ => h a]
  exact F.advantage_bind_sampleExp_le n d g

/-- Replacing `sampleExp` by uniform `ZMod (F.order d)` and the RO cache by a functional table in
`coSenderRealGame` incurs distinguishing advantage at most `1 / 2 ^ n`. -/
theorem advantage_coSenderRealGame_coRealUniformGame_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (F.coRealUniformGame setup msgLen gen R n) ≤ 1 / 2 ^ n := by
  unfold coSenderRealGame coRealUniformGame coSetupProb Game.withSetup
  simp only [ProbOracleComp.eval_runState, pmf_norm]
  peel_binds d msgs
  refine F.advantage_bind_sampleExp_congr_le n d _ _ fun a => ?_
  simpa only [F.smul_encode, PMF.map, Function.comp_def] using
    F.coRealHandler_sim_fn (msgLen n) d a msgs.1 msgs.2
      (R n (encProd F.encDesc encBits (d, F.smul (d, a, F.encode d (F.generator d)))))

/-- Ideal game rewritten via `coSimJointHandler` and uniform exponent `a ← ZMod (F.order d)`. -/
noncomputable def coSimJointUniformGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
          (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map Prod.fst

/-- Folding `coSim` with `coIdealOTHandler` and replacing `sampleExp` by uniform `ZMod (F.order d)`
incurs distinguishing advantage at most `1 / 2 ^ n`. -/
theorem advantage_coSimJointUniform_coSenderIdeal_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (coSenderIdealGame setup gen (F.coSim msgLen R) n)
      (F.coSimJointUniformGame setup msgLen gen R n) ≤ 1 / 2 ^ n := by
  unfold coSenderIdealGame coSimJointUniformGame Game.withSetup
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  peel_binds d msgs
  have hfold := F.eval_runState_coSim msgLen R msgs.1 msgs.2 n d
  conv at hfold => lhs; simp only [PMF.map, Function.comp_def]
  rw [hfold]
  exact F.advantage_bind_sampleExp_congr_le n d _ _ fun _ => rfl

/-! ### Simulator equivalence up to `coBad` (`BothQueried`) -/

/-- Bad-state predicate: the OT query occurred and both sender keys have been queried in the RO. -/
@[expose] def coBad (s : COSimState) : Prop :=
  s.otUsed = true ∧
    ((s.pend0 = none ∧ s.pend1 = none ∧ s.otQueried = true) ∨
     (∃ p, s.pend0 = some p ∧ (coLookup s.roCache p.1).isSome = true) ∨
     (∃ p, s.pend1 = some p ∧ (coLookup s.roCache p.1).isSome = true))

/-- Executable Boolean indicator for `coBad`. -/
def coBadBool (s : COSimState) : Bool :=
  s.otUsed && ((s.pend0.isNone && s.pend1.isNone && s.otQueried) ||
    (s.pend0.elim false fun p => (coLookup s.roCache p.1).isSome) ||
    (s.pend1.elim false fun p => (coLookup s.roCache p.1).isSome))

/-- `coBad` holds iff `coBadBool` evaluates to `true`. -/
theorem coBad_iff_coBadBool (s : COSimState) : coBad s ↔ coBadBool s = true := by
  unfold coBad coBadBool
  cases s.pend0 <;> cases s.pend1 <;> simp [Bool.and_eq_true, Bool.or_eq_true]

/-- Mapping a distribution through `coBadBool ∘ proj` evaluates the outer measure of `coBad`. -/
theorem map_coBadBool_eq_toOuterMeasure {α : Type*} (μ : PMF α) (proj : α → COSimState) :
    (μ.map fun x => coBadBool (proj x)) true = μ.toOuterMeasure {x | coBad (proj x)} := by
  rw [PMF.toOuterMeasure_apply, PMF.map_apply]
  exact tsum_congr fun x => by
    by_cases hb : coBadBool (proj x) <;> simp [Set.indicator, hb, coBad_iff_coBadBool]

/-- Minimal structural invariant maintained by `coSimJointHandler` and `coMatchedSimHandler`. -/
structure COSimInv (st : COSimState × Bool) : Prop where
  /-- Before the OT call occurs, no pending slots exist and the ideal OT has not been queried. -/
  unused : st.1.otUsed = false →
    st.1.pend0 = none ∧ st.1.pend1 = none ∧ st.1.otQueried = false
  /-- `st.1.otQueried` stays synchronized with the ideal OT oracle's `used` flag `st.2`. -/
  queriedEq : st.1.otQueried = st.2

/-- The initial joint simulator state satisfies `COSimInv`. -/
theorem coSimInv_init : COSimInv (⟨[], false, none, none, false⟩, false) :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩

/-- `coSimJointHandler` preserves `COSimInv` on every supported transition. -/
theorem coSimJointHandler_inv_preserve {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (q : Bool × List Bool) {st : COSimState × Bool} (hst : COSimInv st)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coSimJointHandler msgLen d keys m0 m1 q st).support) :
    COSimInv st' := by
  rcases st with ⟨s, b⟩
  rcases q with ⟨_ | _, w⟩
  · by_cases hu : s.otUsed = true
    · rw [F.coSimJointHandler_ot_used hu] at hmem
      supp_cases hmem
      exact hst
    · have huf : s.otUsed = false := Bool.eq_false_iff.mpr hu
      by_cases his : F.isElem (d, w) = true
      · cases hl0 : coLookup s.roCache (F.smul (d, ofBits keys.secretKey, w)) <;>
          cases hl1 : coLookup s.roCache
            (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey))
        · rw [F.coSimJointHandler_ot_none_none huf his hl0 hl1] at hmem
          supp_cases hmem
          exact ⟨by simp, (hst.queriedEq.symm.trans (hst.unused huf).2.2).symm⟩
        all_goals
          first
            | rw [F.coSimJointHandler_ot_none_some huf his hl0 hl1] at hmem
            | rw [F.coSimJointHandler_ot_some_none huf his hl0 hl1] at hmem
            | rw [F.coSimJointHandler_ot_some_some huf his hl0 hl1] at hmem
          supp_cases hmem
          exact ⟨by simp, rfl⟩
      · rw [F.coSimJointHandler_ot_invalid huf (Bool.eq_false_iff.mpr his)] at hmem
        supp_cases hmem
        exact ⟨by simp, hst.queriedEq⟩
  · cases hl : coLookup s.roCache w with
    | some _ =>
      rw [F.coSimJointHandler_ro_some hl] at hmem
      supp_cases hmem
      exact hst
    | none =>
      rcases coSimJointHandler_ro_none_cases s w with hfresh | ⟨hc, _, _, hp⟩
      · rw [F.coSimJointHandler_ro_fresh hl hfresh] at hmem
        supp_cases hmem
        exact ⟨hst.unused, hst.queriedEq⟩
      · rw [F.coSimJointHandler_ro_hit hl hc hp] at hmem
        supp_cases hmem
        exact ⟨fun h => absurd h (by simp [((Bool.and_eq_true _ _).mp hc).1]), rfl⟩

private theorem coBad_cons_of_pendHit {s : COSimState} {w ans : List Bool} {c : Bool}
    {ct : List Bool} (hu : s.otUsed = true) (hp : coPendHit s w = some (c, ct)) :
    coBad { s with roCache := (w, ans) :: s.roCache } := by
  cases c
  · exact ⟨hu, Or.inr (Or.inl ⟨(w, ct), (coPendHit_eq_some_false_iff s w ct).mp hp, by simp⟩)⟩
  · exact ⟨hu, Or.inr (Or.inr ⟨(w, ct), ((coPendHit_eq_some_true_iff s w ct).mp hp).2, by simp⟩)⟩

private theorem coSimJointHandler_bad_absorb (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (q : Bool × List Bool) (st : COSimState × Bool) (hb : coBad st.1)
    {r : List Bool} {s' : COSimState} {b' : Bool}
    (hx : (r, (s', b')) ∈ (F.coSimJointHandler msgLen d keys m0 m1 q st).support) :
    coBad s' := by
  rcases st with ⟨s, b⟩
  rcases hb with ⟨hu, hdisj⟩
  rcases q with ⟨_ | _, w⟩
  · rw [F.coSimJointHandler_ot_used hu] at hx
    supp_cases hx
    exact ⟨hu, hdisj⟩
  · cases hl : coLookup s.roCache w with
    | some _ =>
      rw [F.coSimJointHandler_ro_some hl] at hx
      supp_cases hx
      exact ⟨hu, hdisj⟩
    | none =>
      rcases coSimJointHandler_ro_none_cases s w with hfresh | ⟨hc, c, ct, hp⟩
      · rw [F.coSimJointHandler_ro_fresh hl hfresh] at hx
        supp_cases hx
        rcases hdisj with h0 | ⟨p, hp, hs⟩ | ⟨p, hp, hs⟩
        · exact ⟨hu, Or.inl h0⟩
        · exact ⟨hu, Or.inr (Or.inl ⟨p, hp, coLookup_isSome_cons_of_isSome hs⟩)⟩
        · exact ⟨hu, Or.inr (Or.inr ⟨p, hp, coLookup_isSome_cons_of_isSome hs⟩)⟩
      · have hqf : s.otQueried = false := by simpa using ((Bool.and_eq_true _ _).mp hc).2
        rw [F.coSimJointHandler_ro_hit hl hc hp] at hx
        supp_cases hx
        rcases hdisj with ⟨_, _, hqt⟩ | ⟨p0, hp0, hs⟩ | ⟨p1, hp1, hs⟩
        · simp [hqf] at hqt
        · cases c
          · rw [(coPendHit_eq_some_false_iff s w ct).mp hp, Option.some.injEq] at hp0
            subst hp0
            simp [hl] at hs
          · exact ⟨hu, Or.inr (Or.inl ⟨p0, hp0, coLookup_isSome_cons_of_isSome hs⟩)⟩
        · cases c
          · exact ⟨hu, Or.inr (Or.inr ⟨p1, hp1, coLookup_isSome_cons_of_isSome hs⟩)⟩
          · rw [((coPendHit_eq_some_true_iff s w ct).mp hp).2, Option.some.injEq] at hp1
            subst hp1
            simp [hl] at hs

private noncomputable def coMatchedSimHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COSimState × Bool) :
    PMF (List Bool × COSimState × Bool) :=
  let s := st.1
  if req.1 then
    match coLookup s.roCache req.2 with
    | some ans => PMF.pure (ans, st)
    | none =>
      if s.otUsed && s.otQueried then
        match coPendHit s req.2 with
        | some (c, ct) =>
          let ans := Cslib.BitString.listXor msgLen [ct, if c then m1 else m0]
          PMF.pure (ans, ({ s with roCache := (req.2, ans) :: s.roCache }, st.2))
        | none => F.coSimJointHandler msgLen d keys m0 m1 req st
      else F.coSimJointHandler msgLen d keys m0 m1 req st
  else if !s.otUsed ∧ F.isElem (d, req.2) then
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, req.2)
    let k1 := F.smul (d, a, F.wordSub d req.2 keys.publicKey)
    match coLookup s.roCache k0, coLookup s.roCache k1 with
    | some e0, some e1 =>
      PMF.pure (coSimEncCt (Cslib.BitString.listXor msgLen [e0, m0])
        (Cslib.BitString.listXor msgLen [e1, m1]), (⟨s.roCache, true, none, none, true⟩, true))
    | _, _ => F.coSimJointHandler msgLen d keys m0 m1 req st
  else F.coSimJointHandler msgLen d keys m0 m1 req st

private theorem coSimJointHandler_agree_matched {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (q : Bool × List Bool) (st : COSimState × Bool)
    (ans : List Bool) (st' : COSimState × Bool) (hb' : ¬coBad st'.1) :
    F.coSimJointHandler msgLen d keys m0 m1 q st (ans, st') =
      F.coMatchedSimHandler msgLen d keys m0 m1 q st (ans, st') := by
  have hzero {μ : PMF (List Bool × COSimState × Bool)}
      (h : ∀ y s' b', (y, (s', b')) ∈ μ.support → coBad s') : μ (ans, st') = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hm => hb' (h ans st'.1 st'.2 hm)
  have hpure {y : List Bool} {s' : COSimState} {b' : Bool} (hb : coBad s') :
      PMF.pure (y, (s', b')) (ans, st') = 0 :=
    hzero fun _ _ _ hy => by
      supp_cases hy
      exact hb
  rcases st with ⟨s, b⟩
  rcases q with ⟨_ | _, w⟩
  · unfold coMatchedSimHandler
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcond
    · have huf : s.otUsed = false := by simpa using hcond.1
      cases hl0 : coLookup s.roCache (F.smul (d, ofBits keys.secretKey, w)) <;>
        cases hl1 : coLookup s.roCache
          (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)) <;> try rfl
      have hbad : coBad ⟨s.roCache, true, none, none, true⟩ := ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      rw [F.coSimJointHandler_ot_some_some huf hcond.2 hl0 hl1, hpure hbad, hpure hbad]
    · rfl
  · unfold coMatchedSimHandler
    simp only [↓reduceIte]
    cases hl : coLookup s.roCache w with
    | some _ => rw [F.coSimJointHandler_ro_some hl]
    | none =>
      by_cases hot : s.otUsed && s.otQueried
      · obtain ⟨hu, hoq⟩ : s.otUsed = true ∧ s.otQueried = true := by simpa using hot
        simp only [hot, ↓reduceIte]
        cases hp : coPendHit s w with
        | none => rfl
        | some p =>
          rw [F.coSimJointHandler_ro_fresh hl (Or.inl (by simp [hu, hoq])),
            hzero (fun _ _ _ hy => by
              supp_cases hy
              exact coBad_cons_of_pendHit hu hp),
            hpure (coBad_cons_of_pendHit hu hp)]
      · simp [hot]

private theorem closeTo_coSimJoint_coMatchedSim (msgLen : ℕ) (d : F.Desc)
    (a : ZMod (F.order d)) (m0 m1 : List Bool) (prog : FunctionOracleComp Bool Bool) :
    let init : COSimState × Bool := (⟨[], false, none, none, false⟩, false)
    let joint := ProbOracleComp.runWith
      (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1) prog init
    CloseTo joint
      (ProbOracleComp.runWith (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1) prog init)
      (joint.toOuterMeasure {x | let (_, s, _) := x; coBad s}) :=
  ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (F.coSimJointHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
    COSimInv (fun st => coBad st.1)
    (fun q _ hst _ _ _ hmem _ => F.coSimJointHandler_inv_preserve q hst hmem)
    (fun q st hb ⟨_, _, _⟩ hx => F.coSimJointHandler_bad_absorb msgLen d (F.coKeysOfExp d a) m0 m1
      q st hb hx)
    (fun q st _ _ ans st' hb' => F.coSimJointHandler_agree_matched q st ans st' hb')
    prog coSimInv_init (by simp [coBad])

private theorem coMatchedSimHandler_inv_preserve {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (q : Bool × List Bool) {st : COSimState × Bool} (hst : COSimInv st)
    {ans : List Bool} {st' : COSimState × Bool}
    (hmem : (ans, st') ∈ (F.coMatchedSimHandler msgLen d keys m0 m1 q st).support) :
    COSimInv st' := by
  rcases st with ⟨s, b⟩
  rcases q with ⟨_ | _, w⟩ <;>
    (unfold coMatchedSimHandler at hmem; simp only [Bool.false_eq_true, ↓reduceIte] at hmem)
  · split_ifs at hmem
    · cases hl0 : coLookup s.roCache (F.smul (d, ofBits keys.secretKey, w)) <;>
        cases hl1 : coLookup s.roCache
          (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)) <;>
        simp only [hl0, hl1] at hmem <;>
        try exact F.coSimJointHandler_inv_preserve (false, w) hst hmem
      supp_cases hmem; exact ⟨by simp, rfl⟩
    · exact F.coSimJointHandler_inv_preserve (false, w) hst hmem
  · cases hl : coLookup s.roCache w with
    | some _ => simp only [hl] at hmem; supp_cases hmem; exact hst
    | none =>
      simp only [hl] at hmem
      split_ifs at hmem
      · cases hp : coPendHit s w with
        | none => simp only [hp] at hmem; exact F.coSimJointHandler_inv_preserve (true, w) hst hmem
        | some _ => simp only [hp] at hmem; supp_cases hmem; exact ⟨hst.unused, hst.queriedEq⟩
      · exact F.coSimJointHandler_inv_preserve (true, w) hst hmem

/-! ### Collapse of `coMatchedSimHandler` onto `coFnRealHandler` -/

/-- Effective RO table induced by a simulator state: committed `roCache` entries take priority,
with uncommitted `pend0` / `pend1` slots defining the lazily programmed values. -/
private def coSimTable (msgLen : ℕ) (m0 m1 : List Bool) (s : COSimState) (w : List Bool) :
    Option (List Bool) :=
  match coLookup s.roCache w with
  | some ans => some ans
  | none =>
    (coPendHit s w).map fun (c, ct) => Cslib.BitString.listXor msgLen [ct, if c then m1 else m0]

private theorem coSimTable_cons_of_miss {msgLen : ℕ} {m0 m1 w ans : List Bool} {s : COSimState}
    (hmiss : coPendHit s w = none) :
    coSimTable msgLen m0 m1 { s with roCache := (w, ans) :: s.roCache } =
      Function.update (coSimTable msgLen m0 m1 s) w (some ans) := by
  funext x
  by_cases hx : x = w
  · subst hx; simp [coSimTable]
  · simp [coSimTable, coLookup_cons_of_ne hx, Function.update_of_ne hx, coPendHit]

private theorem coSimTable_of_pendHit_none {msgLen : ℕ} {m0 m1 w : List Bool} {s : COSimState}
    (h : coPendHit s w = none) :
    coSimTable msgLen m0 m1 s w = coLookup s.roCache w := by
  unfold coSimTable; cases coLookup s.roCache w <;> simp [h]

private theorem coSimTable_of_none (msgLen : ℕ) (m0 m1 : List Bool)
    (ro : List (List Bool × List Bool)) (u q : Bool) :
    coSimTable msgLen m0 m1 ⟨ro, u, none, none, q⟩ = coLookup ro :=
  funext fun _ => coSimTable_of_pendHit_none (coPendHit_of_none ..)

private theorem listXor_cancel_right (msgLen : ℕ) {p m : List Bool} (hp : p.length = msgLen) :
    BitString.listXor msgLen [BitString.listXor msgLen [p, m], m] = p := by
  rw [BitString.listXor_pair_comm msgLen p m, BitString.listXor_pair_comm msgLen _ m,
    BitString.listXor_pair_self_left_of_length m hp]

private theorem coSimTable_set_pend (isOne : Bool) {msgLen : ℕ} {m0 m1 k p : List Bool}
    {ro : List (List Bool × List Bool)} {q : Bool}
    (hl : coLookup ro k = none) (hp : p.length = msgLen) :
    let e := some (k, BitString.listXor msgLen [p, if isOne then m1 else m0])
    coSimTable msgLen m0 m1 ⟨ro, true, if isOne then none else e, if isOne then e else none, q⟩ =
      Function.update (coLookup ro) k (some p) := by
  funext x
  by_cases hx : x = k
  · subst hx; cases isOne <;> simp [coSimTable, hl, coPendHit, listXor_cancel_right msgLen hp]
  · rw [coSimTable_of_pendHit_none (by cases isOne <;> simp [coPendHit, hx]),
      Function.update_of_ne hx]

private theorem coSimTable_set_pend01 {msgLen : ℕ} {m0 m1 k0 k1 p0 p1 : List Bool}
    {ro : List (List Bool × List Bool)} (hk_ne : k0 ≠ k1)
    (hl0 : coLookup ro k0 = none) (hl1 : coLookup ro k1 = none)
    (hp0 : p0.length = msgLen) (hp1 : p1.length = msgLen) :
    coSimTable msgLen m0 m1
        ⟨ro, true, some (k0, BitString.listXor msgLen [p0, m0]),
          some (k1, BitString.listXor msgLen [p1, m1]), false⟩ =
      Function.update (Function.update (coLookup ro) k0 (some p0)) k1 (some p1) := by
  funext x
  by_cases hx1 : x = k1
  · subst hx1
    simp [coSimTable, hl1, coPendHit, hk_ne.symm, listXor_cancel_right msgLen hp1]
  · by_cases hx0 : x = k0
    · subst hx0
      simp [coSimTable, hl0, coPendHit, Function.update_of_ne hx1, listXor_cancel_right msgLen hp0]
    · rw [coSimTable_of_pendHit_none (by simp [coPendHit, hx0, hx1]),
        Function.update_of_ne hx1, Function.update_of_ne hx0]

private theorem uniformList_map_eq_bind_xor {α : Type*} (msgLen : ℕ) (m : List Bool)
    (f : List Bool → α) (g : List Bool → PMF α)
    (h : ∀ p, p.length = msgLen → PMF.pure (f (BitString.listXor msgLen [p, m])) = g p) :
    (BitString.uniformList msgLen).map f = (BitString.uniformList msgLen).bind g := by
  conv_lhs => rw [← BitString.uniformList_map_listXor msgLen m, PMF.map_comp, PMF.map]
  exact PMF.bind_congr_on_support _ _ _ fun p hp =>
    h p (BitString.length_of_mem_support_uniformList hp)

private theorem coSimTable_cons_of_hit {msgLen : ℕ} {m0 m1 w : List Bool} {s : COSimState}
    {c : Bool} {ct : List Bool} (hl : coLookup s.roCache w = none)
    (hp : coPendHit s w = some (c, ct)) (p0 p1 : Option (List Bool × List Bool))
    (hp0 : p0 = s.pend0 ∨ (c = false ∧ p0 = none))
    (hp1 : p1 = s.pend1 ∨ (c = true ∧ p1 = none)) (u q : Bool) :
    let ans := Cslib.BitString.listXor msgLen [ct, if c then m1 else m0]
    coSimTable msgLen m0 m1 ⟨(w, ans) :: s.roCache, u, p0, p1, q⟩ = coSimTable msgLen m0 m1 s := by
  funext x
  by_cases hx : x = w
  · subst hx; simp [coSimTable, hl, hp]
  · have hpend : coPendHit ⟨(w, BitString.listXor msgLen [ct, if c then m1 else m0]) :: s.roCache,
        u, p0, p1, q⟩ x = coPendHit s x := by
      rcases hp0 with rfl | ⟨rfl, rfl⟩ <;> rcases hp1 with rfl | ⟨hc, rfl⟩
      · rfl
      · subst hc
        simp [coPendHit, Option.filter, ((coPendHit_eq_some_true_iff s w ct).mp hp).2, hx]
      · simp [coPendHit, Option.filter, (coPendHit_eq_some_false_iff s w ct).mp hp, hx]
      · cases hc
    simp only [coSimTable, coLookup_cons_of_ne hx]
    cases coLookup s.roCache x <;> simp [hpend]

private def coCollapse (msgLen : ℕ) (m0 m1 : List Bool) (st : COSimState × Bool) : COFnState :=
  (coSimTable msgLen m0 m1 st.1, st.1.otUsed)

private theorem coMatchedSimHandler_step_ro {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {m0 m1 : List Bool} (hm0Len : m0.length = msgLen) (hm1Len : m1.length = msgLen)
    (w : List Bool) (st : COSimState × Bool) (hst : COSimInv st) :
    (F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      (coFnLazyStep msgLen w (coSimTable msgLen m0 m1 st.1)).map
        fun p => (p.1, (p.2, st.1.otUsed)) := by
  rcases st with ⟨s, b⟩
  cases hl : coLookup s.roCache w with
  | some ans =>
    simp [coMatchedSimHandler, coFnLazyStep, coCollapse, coSimTable, hl, pmf_norm]
  | none =>
    cases hp : coPendHit s w with
    | none =>
      have hfresh : F.coMatchedSimHandler msgLen d keys m0 m1 (true, w) (s, b) =
          (BitString.uniformList msgLen).map fun ans =>
            (ans, ({ s with roCache := (w, ans) :: s.roCache }, b)) := by
        unfold coMatchedSimHandler
        simp only [↓reduceIte, hl, hp, F.coSimJointHandler_ro_fresh hl (Or.inr hp)]
        split_ifs <;> rfl
      rw [hfresh, coFnLazyStep]
      simp only [coSimTable, hl, hp, Option.map_none, pmf_norm]
      exact congrArg ((BitString.uniformList msgLen).map ·)
        (funext fun _ => Prod.ext rfl (Prod.ext (coSimTable_cons_of_miss hp) rfl))
    | some p =>
      rcases p with ⟨c, ct⟩
      have hu : s.otUsed = true := by
        by_contra hnu
        obtain ⟨hn0, hn1, _⟩ := hst.unused (Bool.eq_false_iff.mpr hnu)
        dsimp only at hn0 hn1
        simp [coPendHit, hn0, hn1] at hp
      rw [coFnLazyStep, show coSimTable msgLen m0 m1 s w =
        some (BitString.listXor msgLen [ct, if c then m1 else m0]) by simp [coSimTable, hl, hp]]
      by_cases hoq : s.otQueried = true
      · simp only [coMatchedSimHandler, ↓reduceIte, hl, hu, hoq, Bool.and_self, hp, coCollapse,
          pmf_norm]
        exact congrArg PMF.pure (Prod.ext rfl (Prod.ext
          (coSimTable_cons_of_hit hl hp s.pend0 s.pend1 (Or.inl rfl) (Or.inl rfl) _ _) rfl))
      · have hqf : s.otQueried = false := Bool.eq_false_iff.mpr hoq
        have hbf : b = false := hst.queriedEq.symm.trans hqf
        have hlen : (if c then m1 else m0).length = msgLen := by cases c <;> assumption
        unfold coMatchedSimHandler
        simp only [↓reduceIte, hl, hu, hqf, Bool.and_false, Bool.false_eq_true, coCollapse,
          F.coSimJointHandler_ro_hit hl (by simp [hu, hqf]) hp, hbf,
          List.take_of_length_le hlen.le, pmf_norm]
        exact congrArg PMF.pure (Prod.ext rfl (Prod.ext
          (coSimTable_cons_of_hit hl hp _ _
            (by cases c <;> simp) (by cases c <;> simp) _ _) rfl))

private theorem coMatchedSimHandler_step_ot {msgLen : ℕ} {d : F.Desc} {a : ZMod (F.order d)}
    (ha : a ≠ 0) {m0 m1 : List Bool} (hm0Len : m0.length = msgLen)
    (hm1Len : m1.length = msgLen) (w : List Bool) (st : COSimState × Bool) (hst : COSimInv st) :
    (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1 (false, w) st).map
        (fun (r, s') => (r, coCollapse msgLen m0 m1 s')) =
      F.coFnRealHandler msgLen d a m0 m1 (false, w) (coCollapse msgLen m0 m1 st) := by
  rcases st with ⟨s, b⟩
  by_cases hu : s.otUsed = true
  · simp [coMatchedSimHandler, coFnRealHandler, coCollapse, hu,
      F.coSimJointHandler_ot_used hu, pmf_norm]
  · have huf : s.otUsed = false := Bool.eq_false_iff.mpr hu
    obtain ⟨h0, h1, hqf⟩ := hst.unused huf
    have hbf : b = false := hst.queriedEq.symm.trans hqf
    have htbl : coSimTable msgLen m0 m1 s = coLookup s.roCache := by
      rcases s with ⟨ro, _, _, _, _⟩
      dsimp only at h0 h1
      subst h0 h1
      exact coSimTable_of_none ..
    by_cases his : F.isElem (d, w) = true
    · have hk_ne := F.coSenderKey_ne_of_ne_zero d ha his
      unfold coMatchedSimHandler coFnRealHandler
      dsimp only [coCollapse]
      simp only [Bool.false_eq_true, ↓reduceIte, huf, Bool.not_false, his, and_self, htbl]
      cases hl0 : coLookup s.roCache (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey, w)) <;>
        cases hl1 : coLookup s.roCache
          (F.smul (d, ofBits (F.coKeysOfExp d a).secretKey,
            F.wordSub d w (F.coKeysOfExp d a).publicKey))
      · rw [F.coSimJointHandler_ot_none_none huf his hl0 hl1]
        simp only [coKeysOfExp_publicKey, ofBits_coKeysOfExp_secretKey] at hl0 hl1 ⊢
        simp only [coFnLazyStep, hl0, pmf_norm]
        conv_lhs =>
          arg 1
          rw [← BitString.uniformList_map_listXor msgLen m0]
        rw [PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun p0 hp0 => ?_
        rw [Function.update_of_ne hk_ne.symm, hl1, PMF.bind_map]
        exact uniformList_map_eq_bind_xor msgLen m1 _ _ fun p1 hp1 => by
          simp [coSimTable_set_pend01 hk_ne hl0 hl1
            (BitString.length_of_mem_support_uniformList hp0) hp1]
      · rw [F.coSimJointHandler_ot_none_some huf his hl0 hl1]
        simp only [coKeysOfExp_publicKey, ofBits_coKeysOfExp_secretKey] at hl0 hl1 ⊢
        simp only [coFnLazyStep, hl0, hbf, Bool.false_eq_true, ↓reduceIte,
          List.take_of_length_le hm1Len.le, pmf_norm]
        exact uniformList_map_eq_bind_xor msgLen m0 _ _ fun p0 hp0 => by
          have ht := coSimTable_set_pend false hl0 hp0 (m0 := m0) (m1 := m1) (q := true)
          simp only [Bool.false_eq_true, ↓reduceIte] at ht
          simp [hl1, Function.update_of_ne hk_ne.symm, pmf_norm, ht]
      · rw [F.coSimJointHandler_ot_some_none huf his hl0 hl1]
        simp only [coKeysOfExp_publicKey, ofBits_coKeysOfExp_secretKey] at hl0 hl1 ⊢
        simp only [coFnLazyStep, hl0, hl1, hbf, Bool.false_eq_true, ↓reduceIte,
          List.take_of_length_le hm0Len.le, pmf_norm]
        exact uniformList_map_eq_bind_xor msgLen m1 _ _ fun p1 hp1 => by
          have ht := coSimTable_set_pend true hl1 hp1 (m0 := m0) (m1 := m1) (q := true)
          simp only [↓reduceIte] at ht
          simp [pmf_norm, ht]
      · simp only [coKeysOfExp_publicKey, ofBits_coKeysOfExp_secretKey] at hl0 hl1 ⊢
        simp [coFnLazyStep, hl0, hl1, pmf_norm, coSimTable_of_none]
    · have hisf : F.isElem (d, w) = false := Bool.eq_false_iff.mpr his
      simp [coMatchedSimHandler, coFnRealHandler, coCollapse, huf, hisf, htbl,
        coSimTable_of_none, F.coSimJointHandler_ot_invalid huf hisf, pmf_norm]

private theorem runWith_coMatchedSim_eq_coFnReal {msgLen : ℕ} {d : F.Desc}
    {a : ZMod (F.order d)} (ha : a ≠ 0) {m0 m1 : List Bool}
    (hm0Len : m0.length = msgLen) (hm1Len : m1.length = msgLen)
    (prog : FunctionOracleComp Bool Bool) :
    (ProbOracleComp.runWith (F.coMatchedSimHandler msgLen d (F.coKeysOfExp d a) m0 m1)
        prog (⟨[], false, none, none, false⟩, false)).map Prod.fst =
      (ProbOracleComp.runWith (F.coFnRealHandler msgLen d a m0 m1) prog
        (fun _ => none, false)).map Prod.fst := by
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ (coCollapse msgLen m0 m1) COSimInv
    (fun q _ hst _ _ hmem => F.coMatchedSimHandler_inv_preserve q hst hmem) ?_ prog _ coSimInv_init
  rintro ⟨_ | _, w⟩ st hst
  · exact F.coMatchedSimHandler_step_ot ha hm0Len hm1Len w st hst
  · rw [coFnRealHandler, ite_eq_left (by simp)]
    exact F.coMatchedSimHandler_step_ro hm0Len hm1Len w st hst

/-- Bad-event game succeeding when `a = 0` or `coSimJointHandler` reaches a `coBad` state. -/
@[expose] noncomputable def coSimBadOrZeroGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (gen n d)).bind fun msgs =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        if a = 0 then PMF.pure true
        else
          (ProbOracleComp.runWith
            (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2)
            (R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d))))
            (⟨[], false, none, none, false⟩, false)).map fun ⟨_, s, _⟩ => coBadBool s

/-- Distinguishing advantage between `coRealUniformGame` and `coSimJointUniformGame` is bounded by
the success probability of `coSimBadOrZeroGame`. -/
theorem advantage_coRealUniform_coSimJointUniform_le (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    Game.advantage (F.coRealUniformGame setup msgLen gen R n)
      (F.coSimJointUniformGame setup msgLen gen R n) ≤
      Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) := by
  unfold coRealUniformGame coSimJointUniformGame coSimBadOrZeroGame
  refine Game.advantage_bind_le_succProbability_bind (setup n) _ _ _ fun d => ?_
  have hpt : ∀ msgs ∈ (ProbComp.eval (gen n d)).support,
      ∀ a ∈ (PMF.uniformOfFintype (ZMod (F.order d))).support,
        let prog := R n (encProd F.encDesc encBits (d, F.encode d (a • F.generator d)))
        let joint := ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d a) msgs.1 msgs.2) prog
          (⟨[], false, none, none, false⟩, false)
        let rGame := (ProbOracleComp.runWith
          (F.coFnRealHandler (msgLen n) d a msgs.1 msgs.2) prog (fun _ => none, false)).map Prod.fst
        let bGame := if a = 0 then PMF.pure true else joint.map fun ⟨_, s, _⟩ => coBadBool s
        rGame true ≤ (joint.map Prod.fst) true + bGame true ∧
          (joint.map Prod.fst) true ≤ rGame true + bGame true := by
    intro msgs hmsgs a _ prog joint rGame bGame
    have ⟨hm0, hm1⟩ := hgenLen n d msgs hmsgs
    by_cases ha : a = 0
    · subst ha
      simp only [bGame, ↓reduceIte, PMF.pure_apply]
      exact ⟨(PMF.coe_le_one _ true).trans (by simp), (PMF.coe_le_one _ true).trans (by simp)⟩
    · have hclose := (F.closeTo_coSimJoint_coMatchedSim (msgLen n) d a msgs.1 msgs.2 prog).map
        Prod.fst
      rw [F.runWith_coMatchedSim_eq_coFnReal ha hm0 hm1,
        ← map_coBadBool_eq_toOuterMeasure joint (fun x => x.2.1)] at hclose
      simpa only [bGame, ha, ↓reduceIte, PMF.toOuterMeasure_apply_singleton] using
        And.intro (hclose.symm {true}) (hclose {true})
  exact ⟨PMF.bind_apply_le_add_on_support _ true fun msgs hm =>
      PMF.bind_apply_le_add_on_support _ true fun a ha => (hpt msgs hm a ha).1,
    PMF.bind_apply_le_add_on_support _ true fun msgs hm =>
      PMF.bind_apply_le_add_on_support _ true fun a ha => (hpt msgs hm a ha).2⟩

end

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
