/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Blind-Password and Global Offline-Check Machinery for `PAKE-to-aPAKE` Impossibilities

This module factors the common watched-password identical-until-bad simulation, stateless `C = {0}`
`fapake` reduction, and parametric global-setup offline-check bounds shared across the three
`PAKE-to-aPAKE` impossibility theorems:

* `PAKEtoAPAKE.ImpossibilityGRO` (non-programmable bitstring `UC.gRO`),
* `PAKEtoAPAKE.ImpossibilityGORO` (observable non-programmable `ObservableRO.obsResource`), and
* `PAKEtoAPAKE.StolenVerifier` (local stolen-verifier client-to-server impersonation).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.globalOfflineCheckEnv`: parametric `4`-call global
  environment separating salted-hash `PAKE-to-aPAKE` from `fapakeUniform` under any global random
  oracle setup `G`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_bind_eq_one_of_mem`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_le_blind_with_watched`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_watched_length_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.bind_uniformList_blind_le`: watched-password
  identical-until-bad and union-bound lemmas.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.globalOfflineCheckEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_pakeToApakeGlobal_offlineCheck`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_fapake_global_offlineCheck_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.gAdvantage_of_offlineCheck_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_gRealizes_of_offlineCheck_ge`: parametric real-world
  acceptance (`= 1`), ideal-world upper bound (`≤ pS(κ)/2^κ + outBound`), quantitative advantage
  lower bound, and asymptotic non-realization helper instantiated by both `ImpossibilityGRO` and
  `ImpossibilityGORO`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability ForMathlib.List
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-! ### 1. Shared watched-password identical-until-bad helpers -/

/-- If `blindStep` preserves `pw ∈ ws` and `contB` outputs `true` with probability `1` whenever
`pw ∈ ws`, then running any `prog` from a state already satisfying `pw ∈ ws` outputs `true` with
probability `1`. -/
theorem runWith_bind_eq_one_of_mem {ι : Type} {Spec : ι → Type} {σB α : Type}
    (pw : List Bool)
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (hmono : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws → pw ∈ ws')
    (contB : α × (σB × List (List Bool)) → PMF Bool)
    (hcont_one : ∀ a sB ws, pw ∈ ws → contB (a, (sB, ws)) true = 1)
    (prog : ProbOracleComp Spec α) (sB : σB) (ws : List (List Bool)) (hpw : pw ∈ ws) :
    ((ProbOracleComp.runWith blindStep prog (sB, ws)).bind contB) true = 1 := by
  rw [PMF.bind_apply]
  have hEq : ∀ x : α × (σB × List (List Bool)),
      ProbOracleComp.runWith blindStep prog (sB, ws) x * contB x true =
        ProbOracleComp.runWith blindStep prog (sB, ws) x := by
    rintro ⟨a, sB', ws'⟩
    by_cases hx : ProbOracleComp.runWith blindStep prog (sB, ws) (a, (sB', ws')) = 0
    · simp [hx]
    · rw [hcont_one a sB' ws' (ProbOracleComp.runWith_invariant blindStep (fun st => pw ∈ st.2)
        (fun q ⟨s₁, w₁⟩ hw r ⟨s₂, w₂⟩ hm => hmono q s₁ w₁ r s₂ w₂ hm hw) prog (sB, ws) hpw
        a (sB', ws') ((PMF.mem_support_iff _ _).mpr hx)), mul_one]
  simp_rw [hEq]
  exact PMF.tsum_coe _

/-- Composable identical-until-bad bound with a monotone watched-password list
`ws : List (List Bool)`: whenever `realStep` and `blindStep` agree on every step except queries
that deterministically place `pw` into `ws`, and `contB` outputs `true` with probability `1` once
`pw ∈ ws`, the probability that `cont` outputs `true` after `realStep` is bounded by `contB` after
`blindStep`. -/
theorem runWith_le_blind_with_watched {ι : Type} {Spec : ι → Type} {σR σB α : Type}
    (pw : List Bool)
    (realStep : (q : ι) → σR → PMF (Spec q × σR))
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (Rel : σR → σB → Prop)
    (hmono : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws → pw ∈ ws')
    (hstep : ∀ q sR sB ws, Rel sR sB → pw ∉ ws →
      (∀ r sB' ws', (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws') ∨
      ∃ f : σR → σB × List (List Bool),
        (∀ r sR', (r, sR') ∈ (realStep q sR).support → Rel sR' (f sR').1) ∧
        blindStep q (sB, ws) = PMF.map (fun x => (x.1, f x.2)) (realStep q sR))
    (prog : ProbOracleComp Spec α)
    (cont : α × σR → PMF Bool)
    (contB : α × (σB × List (List Bool)) → PMF Bool)
    (hcont : ∀ a sR sB ws, Rel sR sB → pw ∉ ws → cont (a, sR) true ≤ contB (a, (sB, ws)) true)
    (hcont_one : ∀ a sB ws, pw ∈ ws → contB (a, (sB, ws)) true = 1) :
    ∀ sR sB ws, Rel sR sB →
      ((ProbOracleComp.runWith realStep prog sR).bind cont) true ≤
        ((ProbOracleComp.runWith blindStep prog (sB, ws)).bind contB) true := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro sR sB ws hrel
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    by_cases hpw : pw ∈ ws
    · rw [hcont_one a sB ws hpw]
      exact PMF.coe_le_one _ _
    · exact hcont a sR sB ws hrel hpw
  | sample_bind n k ih =>
    intro sR sB ws hrel
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_apply]
    exact tsum_le_tsum fun i => mul_le_mul_right (ih i sR sB ws hrel) _
  | query_bind q k ih =>
    intro sR sB ws hrel
    by_cases hpw : pw ∈ ws
    · rw [runWith_bind_eq_one_of_mem pw blindStep hmono contB hcont_one _ sB ws hpw]
      exact PMF.coe_le_one _ _
    · rcases hstep q sR sB ws hrel hpw with htrig | ⟨f, hfRel, hfEq⟩
      · suffices hRHS : ((ProbOracleComp.runWith blindStep
            (ProbOracleComp.query q >>= k) (sB, ws)).bind contB) true = 1 by
          rw [hRHS]
          exact PMF.coe_le_one _ _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
          PMF.bind_apply]
        have hEq : ∀ x : Spec q × (σB × List (List Bool)),
            blindStep q (sB, ws) x *
              ((ProbOracleComp.runWith blindStep (k x.1) x.2).bind contB) true =
              blindStep q (sB, ws) x := by
          rintro ⟨r, sB₁, ws₁⟩
          by_cases hx : blindStep q (sB, ws) (r, (sB₁, ws₁)) = 0
          · simp [hx]
          · rw [runWith_bind_eq_one_of_mem pw blindStep hmono contB hcont_one (k r) sB₁ ws₁
              (htrig r sB₁ ws₁ ((PMF.mem_support_iff _ _).mpr hx)), mul_one]
        simp_rw [hEq]
        exact PMF.tsum_coe _
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind, hfEq,
          PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
        refine tsum_le_tsum fun ⟨r, sR₁⟩ => ?_
        by_cases hx : realStep q sR (r, sR₁) = 0
        · simp [hx]
        · exact mul_le_mul_right
            (ih r sR₁ (f sR₁).1 (f sR₁).2 (hfRel r sR₁ ((PMF.mem_support_iff _ _).mpr hx))) _

/-- Running a `b`-query-bounded program against a blind step that adds at most `1` watched password
per query increases `ws.length` by at most `b`. -/
theorem runWith_watched_length_le {ι : Type} {Spec : ι → Type} {σB α : Type}
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (hlen : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → ws'.length ≤ ws.length + 1)
    {b : ℕ} (prog : ProbOracleComp Spec α) (hb : OracleComp.IsQueryBounded prog b)
    (sB : σB) (ws : List (List Bool)) {a : α} {sB' : σB} {ws' : List (List Bool)}
    (h : (a, (sB', ws')) ∈ (ProbOracleComp.runWith blindStep prog (sB, ws)).support) :
    ws'.length ≤ ws.length + b :=
  ProbOracleComp.IsCostBounded.measure_runWith_le
    (hb.of_le fun q => by cases q <;> simp) blindStep (fun st => st.2.length)
    (fun q ⟨s0, w0⟩ r ⟨s1, w1⟩ hm => hlen q s0 w0 r s1 w1 hm) h

/-- Shared blind-distribution tail bound: if a password-independent distribution `p` emits outcomes
`x` whose watched list `watched x` has length at most `B` and `check pw x true ≤ outBound` whenever
`pw ∉ watched x`, then sampling `pw ← uniformList κ` first and testing `pw ∈ watched x ∨ check pw x`
succeeds with probability at most `B / 2 ^ κ + outBound`. -/
theorem bind_uniformList_blind_le {α : Type} (κ B : ℕ) (outBound : ℝ≥0∞)
    (p : PMF α) (watched : α → List (List Bool)) (check : List Bool → α → PMF Bool)
    (hlen : ∀ x, x ∈ p.support → (watched x).length ≤ B)
    (hcheck : ∀ pw x, x ∈ p.support → pw ∉ watched x → check pw x true ≤ outBound) :
    ((BitString.uniformList κ).bind fun pw =>
      p.bind fun x => if pw ∈ watched x then PMF.pure true else check pw x) true ≤
      ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
  rw [PMF.bind_comm, PMF.bind_apply]
  calc
    (∑' x : α, p x *
        ((BitString.uniformList κ).bind fun pw =>
          if pw ∈ watched x then PMF.pure true else check pw x) true)
      ≤ ∑' x, p x * (((B : ℝ≥0∞) / 2 ^ κ) + outBound) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : p x = 0
        · simp [hx]
        · gcongr
          have hmem : x ∈ p.support := (PMF.mem_support_iff _ _).mpr hx
          rw [PMF.bind_apply]
          have hpt : ∀ pw : List Bool,
              BitString.uniformList κ pw *
                (if pw ∈ watched x then PMF.pure true else check pw x) true ≤
              BitString.uniformList κ pw * (if pw ∈ watched x then 1 else 0) +
                BitString.uniformList κ pw * outBound := fun pw => by
            by_cases hpw : pw ∈ watched x
            · simp only [hpw, ↓reduceIte, PMF.pure_apply, mul_one, le_self_add]
            · simp only [hpw, ↓reduceIte, mul_zero, zero_add]
              exact mul_le_mul_right (hcheck pw x hmem hpw) _
          calc
            (∑' pw, BitString.uniformList κ pw *
                (if pw ∈ watched x then PMF.pure true else check pw x) true)
              ≤ ∑' pw, (BitString.uniformList κ pw * (if pw ∈ watched x then 1 else 0) +
                  BitString.uniformList κ pw * outBound) := tsum_le_tsum hpt
            _ = (∑' pw, BitString.uniformList κ pw * (if pw ∈ watched x then 1 else 0)) +
                  (∑' pw, BitString.uniformList κ pw * outBound) := tsum_add
            _ ≤ ((watched x).length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ κ) + outBound := by
                refine add_le_add ?_ ?_
                · have hsum : (∑' pw, BitString.uniformList κ pw *
                        if pw ∈ watched x then (1 : ℝ≥0∞) else 0) =
                      (BitString.uniformList κ).toOuterMeasure
                        ((watched x).toFinset : Set (List Bool)) := by
                    rw [PMF.toOuterMeasure_apply]
                    exact tsum_congr fun pw => by by_cases h : pw ∈ watched x <;> simp [h]
                  rw [hsum]
                  exact (BitString.toOuterMeasure_uniformList_finset_le κ
                    (watched x).toFinset).trans
                    (by gcongr; exact_mod_cast List.toFinset_card_le (watched x))
                · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
                rw [mul_one_div]
                gcongr
                exact hlen x hmem
    _ = ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### 2. Machine and GlobalSetup lifting helpers -/

/-- Polymorphic right-port pass-through for `shareRight`. -/
private theorem shareRight_handle_inr_run {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (i : ιI) (s : M.State) :
    ((shareRight M).handle (.inr i)).run s =
      (fun v => (v, s)) <$> ProbOracleComp.query (spec := I) i :=
  (StateT.run_lift _ s).trans (bind_pure_comp _ _)

/-- `liftPartyWithG` preserves `ProbOracleComp.sample` draws. -/
private theorem liftPartyWithG_sample_bind {n : ℕ} {In Out NetQ NetR ιG α β : Type}
    {GSpec : ιG → Type} (p : ProbComp α)
    (cont : α → ProbOracleComp (partySpec n In Out ⊕ₒ GSpec) β) :
    liftPartyWithG (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (ProbOracleComp.sample p >>= cont) =
      ProbOracleComp.sample (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) p >>=
        fun i => liftPartyWithG (cont i) := by
  simp only [liftPartyWithG, OracleComp.interpret_bind, ProbOracleComp.interpret_sample]
  rw [← OracleComp.substitute_eq_interpret]
  rfl

/-- `liftPartyWithG` forwards right-hand `GSpec` queries unchanged. -/
private theorem liftPartyWithG_query_inr_bind {n : ℕ} {In Out NetQ NetR ιG β : Type}
    {GSpec : ιG → Type} (g : ιG) (cont : GSpec g → ProbOracleComp (partySpec n In Out ⊕ₒ GSpec) β) :
    liftPartyWithG (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (ProbOracleComp.query (spec := partySpec n In Out ⊕ₒ GSpec) (.inr g) >>= cont) =
      ProbOracleComp.query (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) (.inr g) >>=
        fun r => liftPartyWithG (cont r) := by
  simp only [liftPartyWithG, OracleComp.interpret_bind]
  rfl

/-! ### 3. Shared `C = {0}` stateless `fapake` reduction -/

/-- Blind single-step answer and optional password guess extracted from `fapake` under `C = {0}`
after registering user `⟨[]⟩` with an unknown password. -/
private def blindFapakeC0Step
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    RoutedNetR (APAKEOutput (List Bool)) APAKEBackR × Option (List Bool) :=
  match q with
  | .inl _ => (.inl none, none)
  | .inr .listFiles => (.inr (.fileList [(⟨[]⟩, true)]), none)
  | .inr .listSessions => (.inr (.sessionList []), none)
  | .inr (.readFile uid) =>
    (.inr (.fileStatus (if uid = ⟨[]⟩ then some true else none)), none)
  | .inr (.readSession _ _) => (.inr (.sessionView none), none)
  | .inr (.stealPwdFile uid) =>
    (.inr (.fileStatus (if uid = ⟨[]⟩ then some true else none)), none)
  | .inr (.offlineTestPwd uid pwGuess) =>
    (.inr (.testResult false), if uid = ⟨[]⟩ then some pwGuess else none)
  | .inr (.testPwd _ _ _) => (.inr (.testResult false), none)
  | .inr (.impersonate _ _) => (.inr (.testResult false), none)
  | .inr (.abort _ _) => (.inr (.keyDelivered none), none)
  | .inr (.newKey _ _ _) => (.inr (.keyDelivered none), none)

/-- Post-registration `fapake` state on `C = {0}` after honest client `1` registers `(⟨[]⟩, pw)`. -/
private def fapakeC0State (κ : ℕ) (pw : List Bool) : APAKEState (List Bool) :=
  { secParam := κ
    serverCorrupt := true
    clientCorrupt := false
    files := [(⟨[]⟩, { password := pw, compromised := true })]
    sessions := [] }

/-- Real single-step reply of `fapake` under `C = {0}` after registering `(⟨[]⟩, pw)`. -/
private def realFapakeC0Reply (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    RoutedNetR (APAKEOutput (List Bool)) APAKEBackR :=
  match q with
  | .inr (.offlineTestPwd uid pwGuess) =>
    .inr (.testResult (if uid = ⟨[]⟩ then decide (pwGuess = pw) else false))
  | _ => (blindFapakeC0Step q).1

/-- On `C = {0}` from `fapakeC0State κ pw`, every routed network/backdoor query to
`(fapakeUniform keyLen).toGlobalProtocol` leaves the state invariant and leaks `pw` solely through
`offlineTestPwd ⟨[]⟩ pwGuess`. -/
private theorem handle_routeCorrupt_fapake_C0_pure {ιG : Type} {GSpec : ιG → Type}
    (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    ((routeCorrupt ({0} : Finset (Fin 2))
        ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0})).handle
        (.inr q)).run (fapakeC0State κ pw) =
      pure (realFapakeC0Reply pw q, fapakeC0State κ pw) := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · dsimp only [routeCorrupt, routeNet, IdealFunctionality.toGlobalProtocol, fapakeUniform,
        fapake]
      rw [ite_eq_left (by decide), StateT.run_map]
      simp [StateT.run, fapakeOnInput, fapakeC0State, APAKEState.isCorrupt, realFapakeC0Reply,
        blindFapakeC0Step, ProbOracleComp.sample_pure]
    · dsimp only [routeCorrupt, routeNet]
      rw [ite_eq_right (by decide)]
      rfl
  · dsimp only [routeCorrupt, routeNet, IdealFunctionality.toGlobalProtocol, fapakeUniform, fapake]
    rw [StateT.run_map]
    cases bq with
    | listFiles | listSessions | readSession _ _ | testPwd _ _ _ | impersonate _ _
    | abort _ _ | newKey _ _ _ =>
      simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.fileViews,
        APAKEState.sessionViews, APAKEState.getView, APAKEState.getRecord, realFapakeC0Reply,
        blindFapakeC0Step, ProbOracleComp.sample_pure]
    | readFile uid | stealPwdFile uid =>
      by_cases h : uid = ⟨[]⟩
      · subst h
        simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, APAKEState.setFile,
          upsertAssoc, realFapakeC0Reply, blindFapakeC0Step, ProbOracleComp.sample_pure]
      · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne h, realFapakeC0Reply, blindFapakeC0Step, ProbOracleComp.sample_pure, h]
    | offlineTestPwd uid pwGuess =>
      by_cases h : uid = ⟨[]⟩
      · subst h
        by_cases hp : pwGuess = pw <;>
          simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, realFapakeC0Reply,
            ProbOracleComp.sample_pure, hp]
      · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne h, realFapakeC0Reply, ProbOracleComp.sample_pure, h]

/-! ### 4. Parametric global offline-check environment, real acceptance, and ideal upper bound -/

/-- Parametric `4`-call global environment separating salted-hash `PAKE-to-aPAKE` from
`fapakeUniform` under any global random-oracle setup `GSpec`: on `C = {0}`, draws `pw ← {0,1}^κ`,
registers `⟨[]⟩` on honest client `1`, reads `(salt, rw)` via `readPwdFile`, directly queries
`envHashQ (⟨[]⟩, salt, pw)` on `GSpec`, and outputs `decide (toBits _ v = rw)`. -/
@[expose] def globalOfflineCheckEnv {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool) :
    GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec :=
  fun κ _ => do
    let pw ← ProbOracleComp.sample (BitString.uniformBits κ)
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
      (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))
    let r ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
      (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))
    match r with
    | .inr (.inl (.pwdFile (some (salt, rw)))) =>
      let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
      let v ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
        (.inr (envHashQ hq))
      return decide (toBits hq v = rw)
    | _ => return false

/-- `globalOfflineCheckEnv` makes at most `4` calls per execution (independent of `κ`). -/
theorem globalOfflineCheckEnv_polyBounded {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool) :
    (globalOfflineCheckEnv envHashQ toBits).PolyBounded 4 := fun κ _ => by
  rw [Polynomial.eval_ofNat]
  refine ((Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded κ)).bind (m := 3)
    fun _ => ?_).mono (by omega)
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind (m := 2)
    fun _ => ?_).mono (by omega)
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind (m := 1)
    fun r => ?_).mono (by omega)
  rcases r with _ | (nr | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
  rcases nr with (_ | ⟨salt, rw⟩) | _ | _ | _ <;> try exact OracleComp.IsCostBounded.pure _ 1
  exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind (m := 0)
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Real-world step 1 (`storePwdFile`) for any `pakeToApakeCore`-based global hybrid protocol
composed with `fpakeBundle` and a global setup `G`. -/
private theorem pakeToApakeGlobal_step1_handle {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (partyHashQ : PAKEtoAPAKEHashQuery → ιG) (partyToBits : ∀ q, GSpec (partyHashQ q) → List Bool)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (hro1 : ∀ q, roCall 1 q =
      partyToBits q <$> ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ q)))
    (κ : ℕ) (pw : List Bool) (sG : (G κ).State) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
    let M := (shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).comp (G κ)
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
    let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
    let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
    Machine.closeEval ((M.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (mkM s0 sG)) =
      (BitString.uniformList (saltLen κ)).bind fun salt =>
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        (Machine.closeEval (((G κ).handle (partyHashQ hq)).run sG)).map fun x =>
          ((none : Option (APAKEOutput (List Bool))),
            mkM (s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq x.1, compromised := true })
              x.2) := by
  intro H P M s0 p0 mkM
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let SR := shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)
  let subM := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
  have hcore : ((H κ {0}).handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run s0 =
      (do
        let salt ← ProbOracleComp.sample (BitString.uniformBits (saltLen κ))
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        let v ← ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ hq))
        pure ((none : Option (APAKEOutput (List Bool))),
          s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v, compromised := true })) := by
    simp only [H, pakeToApakeCore, StateT.run, h10, ↓reduceIte, s0, PAKEtoAPAKEState.getFile,
      List.lookup_nil, hro1, bind_map_left]
  have hP1 : (P.handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run (s0, p0) =
      (do
        let salt ← ProbOracleComp.sample (spec := GSpec) (BitString.uniformBits (saltLen κ))
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        let v ← ProbOracleComp.query (spec := GSpec) (partyHashQ hq)
        pure ((none : Option (APAKEOutput (List Bool))),
          (s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v, compromised := true },
            p0))) := by
    change Equiv.prodAssoc _ _ _ <$> subM.runFrom
      (liftPartyWithG (((H κ {0}).handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run s0)) p0 = _
    erw [hcore, liftPartyWithG_sample_bind, Machine.runFrom_sample_bind, map_bind]
    refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun salt => ?_)
    erw [liftPartyWithG_query_inr_bind, Machine.runFrom_bind, Machine.runFrom_query,
      shareRight_handle_inr_run]
    uc_norm
  have hrc : (SR.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (s0, p0) =
      (P.handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run (s0, p0) := by
    dsimp only [SR, shareRight, routeCorrupt]
    rw [ite_eq_right h10]
  rw [Machine.closeEval_comp_handle SR (G κ) _ (s0, p0) sG, hrc, hP1]
  uc_norm
  rw [BitString.eval_uniformBits]
  refine congrArg ((BitString.uniformList (saltLen κ)).bind ·) (funext fun salt => ?_)
  dsimp only
  uc_norm

/-- Real-world step 2 (`readPwdFile`) for any `pakeToApakeCore`-based global hybrid protocol
composed with `fpakeBundle` and a global setup `G`. -/
private theorem pakeToApakeGlobal_step2_readPwdFile {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (κ : ℕ) (salt rw : List Bool) (sG : (G κ).State) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
    let M := (shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).comp (G κ)
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
    let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
    let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
    let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
    (M.handle (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))).run (mkM s1 sG) =
      pure (.inr (.inl (.pwdFile (some (salt, rw)))), mkM s1 sG) := by
  intro H P M s0 s1 p0 mkM
  have hcore : ((H κ {0}).handle (.inr (.readPwdFile ⟨[]⟩))).run s1 =
      pure (.pwdFile (some (salt, rw)), s1) := by
    simp [H, pakeToApakeCore, StateT.run, s1, s0, PAKEtoAPAKEState.setFile,
      PAKEtoAPAKEState.getFile, upsertAssoc]
  have hP2 : (P.handle (.inr (.inl (.readPwdFile ⟨[]⟩)))).run (s1, p0) =
      pure (.inl (.pwdFile (some (salt, rw))), (s1, p0)) := by
    change Equiv.prodAssoc _ _ _ <$> (shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec) κ {0}))).runFrom
        (liftPartyWithG ((Sum.inl <$> (H κ {0}).handle (.inr (.readPwdFile ⟨[]⟩))).run s1)) p0 = _
    erw [StateT.run_map, hcore, map_pure]
    rfl
  have hSR2 : ((shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).handle
      (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))).run (s1, p0) =
      pure (.inr (.inl (.pwdFile (some (salt, rw)))), (s1, p0)) := by
    dsimp only [shareRight, routeCorrupt, routeNet]
    erw [StateT.run_map, hP2]
    uc_norm
  change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom
    (((shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).handle _).run (s1, p0)) sG = _
  rw [hSR2]
  uc_norm

/-- Parametric real-world offline-check acceptance (`= PMF.pure true`): whenever the global setup
`G κ` starts at pure state `sG0` and querying `envHashQ q` immediately after party `1`'s
`partyHashQ q` returns the same bitstring with probability `1`, `globalOfflineCheckEnv` accepts the
real execution on `C = {0}` with probability `1`. -/
theorem eval_globalExec_pakeToApakeGlobal_offlineCheck {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (partyHashQ envHashQ : PAKEtoAPAKEHashQuery → ιG)
    (partyToBits : ∀ q, GSpec (partyHashQ q) → List Bool)
    (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (hro1 : ∀ q, roCall 1 q =
      partyToBits q <$> ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ q)))
    (κ : ℕ) (z : List Bool) (sG0 : (G κ).State)
    (hGinit : (G κ).init = pure sG0)
    (hGcons : ∀ q : PAKEtoAPAKEHashQuery,
      ((Machine.closeEval (((G κ).handle (partyHashQ q)).run sG0)).bind fun x =>
        (Machine.closeEval (((G κ).handle (envHashQ q)).run x.2)).map fun y =>
          decide (toBits q y.1 = partyToBits q x.1)) = PMF.pure true) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    (GlobalExec G (gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol)
      (gDummyAdversary 2 _ _ _) {0} (globalOfflineCheckEnv envHashQ toBits) κ z).eval =
      PMF.pure true := by
  intro H
  rw [gExec_dummyAdversary, ← Machine.run_comp]
  let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
  let SR := shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)
  let M := SR.comp (G κ)
  let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
  let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
  let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
  have hinit : M.init.eval = PMF.pure (mkM s0 sG0) := by
    simp [M, SR, P, H, mkM, s0, p0, Machine.comp, shareRight, routeCorrupt, gCompose,
      gHybridWrap, hybridWrapWith, pakeToApakeCore, fpakeBundle, fpake,
      IdealFunctionality.toGlobalProtocol, hGinit]
  rw [Machine.eval_run_of_init_pure M _ hinit]
  dsimp only [globalOfflineCheckEnv]
  uc_norm
  rw [BitString.eval_uniformBits]
  drop_uniform with pw
  rw [pakeToApakeGlobal_step1_handle G allowEnvCompromise saltLen keyLen kcLen partyHashQ
    partyToBits roCall hro1 κ pw sG0, PMF.bind_bind]
  drop_uniform with salt
  let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
  rw [PMF.bind_map]
  refine (congrArg ((Machine.closeEval (((G κ).handle (partyHashQ hq)).run sG0)).bind ·)
    (funext fun ⟨v1, sG1⟩ => ?_)).trans (hGcons hq)
  dsimp only [Function.comp_def]
  rw [pakeToApakeGlobal_step2_readPwdFile G allowEnvCompromise saltLen keyLen kcLen roCall κ
    salt (partyToBits hq v1) sG1]
  uc_norm
  dsimp only
  erw [Machine.closeEval_comp_handle SR (G κ) (.inr (envHashQ hq)) _ sG1, shareRight_handle_inr_run]
  uc_norm

/-- Single-step real oracle transition on `C = {0}` combining `realFapakeC0Reply pw` with `G`. -/
private noncomputable def fapakeC0RealStep {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) ⊕ ιG) (g : (G κ).State) :
    PMF ((netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) q × (G κ).State) :=
  match q with
  | .inl nq => PMF.pure (realFapakeC0Reply pw nq, g)
  | .inr gq => Machine.closeEval (((G κ).handle gq).run g)

private noncomputable def fapakeC0BlindStep {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (queryPw : ιG → Option (List Bool)) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) ⊕ ιG)
    (st : (G κ).State × List (List Bool)) :
    PMF ((netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) q ×
      ((G κ).State × List (List Bool))) :=
  match q with
  | .inl nq =>
    let (r, mw) := blindFapakeC0Step nq
    PMF.pure (r, (st.1, match mw with | some w => w :: st.2 | none => st.2))
  | .inr gq =>
    let ws' := match queryPw gq with | some w => w :: st.2 | none => st.2
    (Machine.closeEval (((G κ).handle gq).run st.1)).map fun x => (x.1, (x.2, ws'))

/-- Offline digest check performed by `globalOfflineCheckEnv` after the simulator reply. -/
private noncomputable def fapakeC0CheckStep {ιG : Type} {GSpec : ιG → Type} {σS : Type}
    (G : GlobalSetup GSpec) (envHashQ : PAKEtoAPAKEHashQuery → ιG)
    (toBits : ∀ q, GSpec (envHashQ q) → List Bool) (κ : ℕ) (pw : List Bool) :
    (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR × σS) × (G κ).State → PMF Bool
  | ((.inr (.inl (.pwdFile (some (salt, rw)))), _), sG) =>
    let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
    (Machine.closeEval (((G κ).handle (envHashQ hq)).run sG)).map fun y =>
      decide (toBits hq y.1 = rw)
  | _ => PMF.pure false

/-- Runs of `liftNetWithG prog` against `fapakeUniform` on `C = {0}` composed with any global
setup `G` evaluate via `ProbOracleComp.runWith` on `(realFapakeC0Reply pw, G.handle)`. -/
private theorem closeEval_fapake_C0_liftNetWithG {ιG α : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) α)
    (sG : (G κ).State) :
    let F := shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
    let stC0 : F.State := fapakeC0State κ pw
    let mkI (g : (G κ).State) : (F.comp (G κ)).State := (stC0, g)
    Machine.closeEval ((F.comp (G κ)).runFrom (liftNetWithG prog) (mkI sG)) =
      (ProbOracleComp.runWith (fapakeC0RealStep G κ pw) prog sG).map fun x =>
        (x.1, mkI x.2) := by
  intro F stC0 mkI
  rw [liftNetWithG, closeEval_runFrom_interpret_sumHandler]
  refine (ProbOracleComp.runWith_map_state (fapakeC0RealStep G κ pw) _ mkI (fun q g => ?_)
    prog sG).symm
  cases q with
  | inl nq =>
    dsimp only [fapakeC0RealStep]
    rw [Machine.runFrom_query, Machine.closeEval_comp_handle F (G κ) (.inl (.inr nq)) stC0 g,
      show (F.handle (.inl (.inr nq))).run stC0 = pure (realFapakeC0Reply pw nq, stC0) from
        handle_routeCorrupt_fapake_C0_pure keyLen κ pw nq]
    uc_norm
  | inr gq =>
    dsimp only [fapakeC0RealStep]
    rw [Machine.runFrom_query, Machine.closeEval_comp_handle F (G κ) (.inr gq) stC0 g]
    erw [shareRight_handle_inr_run]
    uc_norm

/-- Ideal-world execution unfolding of `globalOfflineCheckEnv` against
`(fapakeUniform keyLen).toGlobalProtocol` and any pure-init global setup `G`. -/
private theorem eval_globalExec_fapake_C0_offlineCheck {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    (κ : ℕ) (z : List Bool) (sG0 : (G κ).State) (hGinit : (G κ).init = pure sG0) :
    let qRead : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ := .inr (.inl (.readPwdFile ⟨[]⟩))
    (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval =
      (S κ {0}).init.eval.bind fun sS =>
        (BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
            (((S κ {0}).handle qRead).run sS) sG0).bind
            (fapakeC0CheckStep G envHashQ toBits κ pw) := by
  intro qRead
  let F := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
  let LA := gLiftAdversary (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool)) (S κ {0})
  let LAF := LA.comp F
  let M := LAF.comp (G κ)
  let stInit : F.State := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
  let mkM (sS : (S κ {0}).State) (sF : F.State) (g : (G κ).State) : M.State := ((sS, sF), g)
  rw [GlobalExec, Machine.eval_run_eq_bind_closeEval]
  have hMinit : M.init.eval = (S κ {0}).init.eval.map fun sS => mkM sS stInit sG0 := by
    simp [M, LAF, LA, F, mkM, stInit, Machine.comp, gLiftAdversary, shareRight,
      routeCorrupt, IdealFunctionality.toGlobalProtocol, fapakeUniform, fapake, hGinit, PMF.map]
  change M.init.eval.bind (fun st => PMF.map Prod.fst (Machine.closeEval
    (M.runFrom (globalOfflineCheckEnv envHashQ toBits κ z) st))) = _
  rw [hMinit, PMF.bind_map]
  refine congrArg ((S κ {0}).init.eval.bind ·) (funext fun sS => ?_)
  dsimp only [Function.comp_def, globalOfflineCheckEnv]
  uc_norm
  rw [BitString.eval_uniformBits]
  refine congrArg ((BitString.uniformList κ).bind ·) (funext fun pw => ?_)
  have hstep2 : (M.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (mkM sS stInit sG0) =
      pure ((none : Option (APAKEOutput (List Bool))), mkM sS (fapakeC0State κ pw) sG0) := by
    change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$> F.runFrom
      ((StateT.lift (ProbOracleComp.query (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw))))).run sS)
        stInit) sG0 = _
    uc_norm
  have hstep3 : Machine.closeEval
        ((M.handle (.inl (.inr qRead))).run (mkM sS (fapakeC0State κ pw) sG0)) =
      (ProbOracleComp.runWith (fapakeC0RealStep G κ pw) (((S κ {0}).handle qRead).run sS) sG0).map
        fun x => (x.1.1, mkM x.1.2 (fapakeC0State κ pw) x.2) := by
    rw [Machine.closeEval_comp_handle LAF (G κ) (.inl (.inr qRead)) (sS, fapakeC0State κ pw) sG0]
    have hLAF : (LAF.handle (.inl (.inr qRead))).run (sS, fapakeC0State κ pw) =
        (fun y => (y.1.1, (y.1.2, y.2))) <$>
          F.runFrom (liftNetWithG (((S κ {0}).handle qRead).run sS)) (fapakeC0State κ pw) := rfl
    rw [hLAF]
    uc_norm
    have hrun := closeEval_fapake_C0_liftNetWithG G keyLen κ pw
      (((S κ {0}).handle qRead).run sS) sG0
    dsimp only at hrun
    erw [Machine.runFrom_comp, Machine.closeEval_map] at hrun
    have hproj := congrArg (PMF.map fun y => (y.1.1, ((y.1.2, y.2.1), y.2.2))) hrun
    erw [PMF.map_comp, PMF.map_comp] at hproj
    exact hproj
  rw [hstep2]
  uc_norm
  rw [hstep3]
  uc_norm
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨r, sS'⟩, g⟩ => ?_)
  dsimp only [Function.comp_def]
  rcases r with _ | (nr | _) <;>
    try solve | simp [fapakeC0CheckStep, Machine.runFrom_pure, Machine.closeEval_pure]
  rcases nr with (_ | ⟨salt, rw⟩) | _ | _ | _ <;>
    try solve | simp [fapakeC0CheckStep, Machine.runFrom_pure, Machine.closeEval_pure]
  let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
  dsimp only [fapakeC0CheckStep]
  uc_norm
  have hstep4 : Machine.closeEval
        ((M.handle (.inr (envHashQ hq))).run (mkM sS' (fapakeC0State κ pw) g)) =
      (Machine.closeEval (((G κ).handle (envHashQ hq)).run g)).map fun x =>
        (x.1, mkM sS' (fapakeC0State κ pw) x.2) := by
    rw [Machine.closeEval_comp_handle LAF (G κ) (.inr (envHashQ hq)) (sS', fapakeC0State κ pw) g]
    have hLAF : (LAF.handle (.inr (envHashQ hq))).run (sS', fapakeC0State κ pw) =
        (fun v => (v, (sS', fapakeC0State κ pw))) <$> ProbOracleComp.query (envHashQ hq) := by
      change Equiv.prodAssoc _ _ _ <$> F.runFrom
        ((StateT.lift (ProbOracleComp.query (.inr (envHashQ hq)))).run sS')
          (fapakeC0State κ pw) = _
      uc_norm
    rw [hLAF]
    uc_norm
  rw [hstep4]
  uc_norm

/-- Parametric ideal-world offline-check upper bound: against `(fapakeUniform, G)` on `C = {0}`,
every `pS`-bounded simulator passes `globalOfflineCheckEnv` with probability at most
`pS.eval κ / 2 ^ κ + outBound` whenever `G` admits a password-tracking invariant whose fresh queries
match any fixed digest `rw` with probability at most `outBound`. -/
theorem eval_globalExec_fapake_global_offlineCheck_le {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (queryPw : ιG → Option (List Bool))
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool)
    (sG0 : (G κ).State) (hGinit : (G κ).init = pure sG0)
    (Inv : (G κ).State → List (List Bool) → Prop) (hInv0 : Inv sG0 [])
    (hInvStep : ∀ gq sG ws r sG', Inv sG ws →
      (r, sG') ∈ (Machine.closeEval (((G κ).handle gq).run sG)).support →
      Inv sG' (match queryPw gq with | some w => w :: ws | none => ws))
    (hInvMono : ∀ sG ws w, Inv sG ws → Inv sG (w :: ws))
    (outBound : ℝ≥0∞)
    (hInvFresh : ∀ sG ws pw salt rw, Inv sG ws → pw ∉ ws →
      let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
      ((Machine.closeEval (((G κ).handle (envHashQ hq)).run sG)).map fun x =>
        decide (toBits hq x.1 = rw)) true ≤ outBound) :
    (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval true ≤
      (((pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + outBound := by
  let qRead : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ := .inr (.inl (.readPwdFile ⟨[]⟩))
  rw [eval_globalExec_fapake_C0_offlineCheck G keyLen envHashQ toBits S κ z sG0 hGinit,
    PMF.bind_apply]
  refine (tsum_le_tsum
      (g := fun sS => (S κ {0}).init.eval sS * ((((pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + outBound))
      fun sS => mul_le_mul_right ?_ _).trans ?_
  · let runB := ProbOracleComp.runWith (fapakeC0BlindStep G queryPw κ)
      (((S κ {0}).handle qRead).run sS) (sG0, [])
    have hstepSupp : ∀ q g ws r g' ws',
        (r, (g', ws')) ∈ (fapakeC0BlindStep G queryPw κ q (g, ws)).support →
        ws'.length ≤ ws.length + 1 ∧ (∀ pw, pw ∈ ws → pw ∈ ws') ∧
        (Inv g ws → Inv g' ws') := by
      intro q g ws r g' ws' hm
      cases q with
      | inl nq =>
        dsimp only [fapakeC0BlindStep] at hm
        supp_cases hm
        cases (blindFapakeC0Step nq).2 with
        | none => exact ⟨Nat.le_succ _, fun _ h => h, id⟩
        | some w => exact ⟨le_rfl, fun _ h => List.mem_cons_of_mem w h, hInvMono g' ws w⟩
      | inr gq =>
        dsimp only [fapakeC0BlindStep] at hm
        supp_cases hm with ⟨⟨v, g2⟩, hm2, rfl, rfl, rfl⟩
        exact ⟨by cases queryPw gq <;> simp, fun _ h => by cases queryPw gq <;> simp [h],
          fun h0 => hInvStep gq g ws v g2 h0 hm2⟩
    have hpw_le : ∀ pw : List Bool,
        ((ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
          (((S κ {0}).handle qRead).run sS) sG0).bind
          (fapakeC0CheckStep G envHashQ toBits κ pw)) true ≤
        (runB.bind fun x =>
          if pw ∈ x.2.2 then PMF.pure true
          else fapakeC0CheckStep G envHashQ toBits κ pw (x.1, x.2.1)) true := fun pw =>
      runWith_le_blind_with_watched pw (fapakeC0RealStep G κ pw)
        (fapakeC0BlindStep G queryPw κ) Eq
        (fun q g ws r g' ws' hm hmem => (hstepSupp q g ws r g' ws' hm).2.1 pw hmem)
        (fun q g gB ws heq _ => by
          subst heq
          cases q with
          | inl nq =>
            by_cases hhit : nq = .inr (.offlineTestPwd ⟨[]⟩ pw)
            · subst hhit
              exact .inl fun r g' ws' hm => by
                dsimp only [fapakeC0BlindStep, blindFapakeC0Step] at hm
                supp_cases hm
                simp
            · refine .inr ⟨fun g' => (g', match (blindFapakeC0Step nq).2 with
                  | some w => w :: ws | none => ws), fun _ _ _ => rfl, ?_⟩
              have hrep : realFapakeC0Reply pw nq = (blindFapakeC0Step nq).1 := by
                rcases nq with _ | (_ | _ | _ | _ | _ | ⟨uid, pwGuess⟩ | _ | _ | _) <;> try rfl
                by_cases hu : uid = ⟨[]⟩
                · subst hu
                  simp [realFapakeC0Reply, blindFapakeC0Step, show pwGuess ≠ pw from fun h =>
                    hhit (by rw [h])]
                · simp [realFapakeC0Reply, blindFapakeC0Step, hu]
              simp [fapakeC0BlindStep, fapakeC0RealStep, hrep]
          | inr gq =>
            exact .inr ⟨fun g' => (g', match queryPw gq with | some w => w :: ws | none => ws),
              fun _ _ _ => rfl, rfl⟩)
        (((S κ {0}).handle qRead).run sS) (fapakeC0CheckStep G envHashQ toBits κ pw)
        (fun x => if pw ∈ x.2.2 then PMF.pure true
          else fapakeC0CheckStep G envHashQ toBits κ pw (x.1, x.2.1))
        (fun _ _ _ _ heq hnot => by subst heq; simp [hnot])
        (fun _ _ _ hmem => by simp [hmem]) sG0 sG0 [] rfl
    have hstep_le :
        ((BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
            (((S κ {0}).handle qRead).run sS) sG0).bind
            (fapakeC0CheckStep G envHashQ toBits κ pw)) true ≤
        ((BitString.uniformList κ).bind fun pw =>
          runB.bind fun x => if pw ∈ x.2.2 then PMF.pure true
            else fapakeC0CheckStep G envHashQ toBits κ pw (x.1, x.2.1)) true := by
      rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun pw => mul_le_mul_right (hpw_le pw) _
    refine hstep_le.trans (bind_uniformList_blind_le κ (pS.eval κ) outBound runB
      (fun x => x.2.2) (fun pw x => fapakeC0CheckStep G envHashQ toBits κ pw (x.1, x.2.1)) ?_ ?_)
    · intro ⟨a, g', ws'⟩ hm'
      simpa using runWith_watched_length_le (fapakeC0BlindStep G queryPw κ)
        (fun q g0 w0 r g1 w1 hs => (hstepSupp q g0 w0 r g1 w1 hs).1)
        (((S κ {0}).handle qRead).run sS) ((hS κ {0}).2 qRead sS) sG0 [] hm'
    · intro pw ⟨⟨r, sS'⟩, g', ws'⟩ hm' hpw
      have hInv := ProbOracleComp.runWith_invariant (fapakeC0BlindStep G queryPw κ)
        (fun st => Inv st.1 st.2)
        (fun q ⟨g0, w0⟩ h0 r ⟨g1, w1⟩ hs => (hstepSupp q g0 w0 r g1 w1 hs).2.2 h0)
        (((S κ {0}).handle qRead).run sS) (sG0, []) hInv0 (r, sS') (g', ws') hm'
      rcases r with _ | (nr | _) <;> try solve | simp [fapakeC0CheckStep]
      rcases nr with (_ | ⟨salt, rw⟩) | _ | _ | _ <;> try solve | simp [fapakeC0CheckStep]
      exact hInvFresh g' ws' pw salt rw hInv hpw
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Turns real-world acceptance `= PMF.pure true` and ideal-world upper bound
`≤ pS.eval κ / 2 ^ κ + c` (in `ℝ≥0∞`) for `globalOfflineCheckEnv` into the quantitative `ℝ≥0` lower
bound `1 ≤ gAdvantage + pS.eval κ / 2 ^ κ + c`. -/
theorem gAdvantage_of_offlineCheck_le {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec)
    (proto : GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR GSpec)
    (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    {pS : Polynomial ℕ} {κ : ℕ} {z : List Bool} {c : ℝ≥0}
    (hreal : (GlobalExec G proto (gDummyAdversary 2 _ _ _) {0}
      (globalOfflineCheckEnv envHashQ toBits) κ z).eval = PMF.pure true)
    (hideal : (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
      (globalOfflineCheckEnv envHashQ toBits) κ z).eval true ≤
      (((pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + (c : ℝ≥0∞)) :
    (1 : ℝ≥0) ≤
      gAdvantage G proto (fapakeUniform keyLen).toGlobalProtocol (gDummyAdversary 2 _ _ _) S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z +
      ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + c := by
  have hsucc : Game.succProbability (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
      (globalOfflineCheckEnv envHashQ toBits) κ z).eval ≤
      ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + c := by
    ennreal_to_nnreal [Game.succProbability] using hideal
  rw [gAdvantage, hreal, Game.advantage_pure_true_left, add_assoc]
  calc
    (1 : ℝ≥0) = Game.failProbability (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval +
      Game.succProbability (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval := by
      rw [add_comm, Game.succProbability_add_failProbability]
    _ ≤ _ := add_le_add_right hsucc _

/-- Turns an eventual `1 ≤ gAdvantage + pS(κ) / 2 ^ κ + 1 / 2 ^ bits κ` lower bound for the `4`-call
offline-check environment (with `1 ≤ bits κ` eventually) into `¬ GRealizes`. -/
theorem not_gRealizes_of_offlineCheck_ge {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec)
    (proto : GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR GSpec)
    (keyLen bits : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (hbits : ∀ᶠ κ in Filter.atTop, 1 ≤ bits κ)
    (hge : ∀ (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
        (pS : Polynomial ℕ), S.PolyBounded pS → ∀ κ,
        (1 : ℝ≥0) ≤
          gAdvantage G proto (fapakeUniform keyLen).toGlobalProtocol
            (gDummyAdversary 2 _ _ _) S {0} (globalOfflineCheckEnv envHashQ toBits) κ [] +
          ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ)) :
    ¬ GRealizes G proto (fapakeUniform keyLen) := by
  intro hreal
  obtain ⟨S, pS, hS, hsim⟩ := hreal _ _ (gDummyAdversary 2 _ _ _) 1
    (gDummyAdversary_polyBounded 2 _ _ _)
  obtain ⟨ν, hν, hadv⟩ := hsim 4
  have hpoly : Negligible (fun κ => ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
    have h2 : Negligible (fun κ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ κ) :=
      negligible_inv_two_pow_of_eventually_le (Filter.Eventually.of_forall fun _ => le_rfl)
    simpa only [mul_one_div] using (by negligible :
      Negligible (fun κ => ((pS.eval κ : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ)))
  refine not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) ?_ (hν.add hpoly)
  filter_upwards [hbits] with κ hκ
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (bits κ) :=
    (pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num) hκ)
  have hinv : (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  have ha := hadv {0} (globalOfflineCheckEnv envHashQ toBits)
    (globalOfflineCheckEnv_polyBounded _ _) κ []
  have hle : (1 : ℝ≥0) ≤ ν κ + ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 / 2 : ℝ≥0) :=
    (hge S pS hS κ).trans (by gcongr)
  exact (NNReal.eq (by norm_num) : (1 / 2 : ℝ≥0) = 1 - 1 / 2).trans_le (tsub_le_iff_right.mpr hle)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
