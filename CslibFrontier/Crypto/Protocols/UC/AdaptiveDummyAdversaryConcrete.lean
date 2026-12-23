/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exactness of adaptive dummy budgets and minimal dummy-simulation budget

Original library results complementing
`CslibFrontier/Crypto/Protocols/UC/AdaptiveDummyAdversary.lean` and
`CslibFrontier/Crypto/Protocols/UC/AdaptiveConcrete.lean` in this library's statistical, snapshot,
call-bounded, fixed-`n`-party adaptive UC port model (#6043, #11047).

## Model and scope

* Budgets are pointwise in `κ` and count external queries **and private random samples**
  (`OracleComp.IsQueryBounded`), as in `Machine.IsBounded` and `AdaptiveEnvWithin`.
* **Sharpness of exact budgets.** `adaptiveCompSimBound` and `adaptiveAbsorbBound` (defined in
  `AdaptiveConcrete.lean`) are attained for all `qD`, `qA`, `qZ` by concrete witnesses
  (`compAdaptiveSim_isBounded_sharp`, `absorbAdaptiveAdversary_isQueryBounded_sharp`).
* **Minimal dummy-simulation budget.** In `.adaptive` mode, the `3`-call environment
  `corruptProbeEnv i` separates `adaptiveDummyAdversary C₀` (for `i ∉ C₀ κ`) from every simulator
  making no call at `κ` with advantage exactly `1`, for every pair of protocols: simulating the
  adaptive dummy adversary needs one call per activation, and the dummy adversary itself shows that
  one call suffices for a protocol against itself. In `.static` mode the same probe has
  advantage `0`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.corruptProbeEnv`: `3`-call corruption probe.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveDummyAdversary_isBounded_iff`: exact budget `1` of the adaptive
  dummy adversary.
* `Cslib.Crypto.Protocols.UC.compAdaptiveSim_isBounded_sharp`,
  `Cslib.Crypto.Protocols.UC.absorbAdaptiveAdversary_isQueryBounded_sharp`: exactness of
  `adaptiveCompSimBound` and `adaptiveAbsorbBound` for all `qD`, `qA`, `qZ`.
* `Cslib.Crypto.Protocols.UC.corruptProbeEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_dummy_corruptProbe`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_corruptProbe_of_isBounded_zero`,
  `Cslib.Crypto.Protocols.UC.adaptiveAdvantage_corruptProbe_of_isBounded_zero`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_adaptiveDummy_of_isBounded_zero`: exact
  advantage `1` / `0` of the corruption probe, its `3`-call budget, and the minimal
  dummy-simulation budget.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3 (Claim 11, p. 28:43,
  dummy-adversary completeness) and Section 7.1.1 (p. 28:71, adaptive corruptions).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ : Type}

/-! ### Zero-call programs -/

private theorem exists_eq_pure_of_isQueryBounded_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p : OracleComp spec α} (h : p.IsQueryBounded 0) : ∃ a, p = pure a := by
  cases h with
  | pure a _ => exact ⟨a, rfl⟩

/-! ### Minimal dummy-simulation call budget -/

/-- The adaptive dummy adversary has exact per-activation budget `1` whenever its network port
has a query: it makes no call at initialization and exactly one call per activation. -/
theorem adaptiveDummyAdversary_isBounded_iff [Nonempty (AdaptiveNetQ n In NetQ)]
    (C₀ : ℕ → Finset (Fin n)) (κ t : ℕ) :
    ((adaptiveDummyAdversary (In := In) (Out := Out) (View := View) C₀ NetQ NetR).machine
      κ).IsBounded t ↔
      1 ≤ t := by
  refine ⟨fun h => ?_, fun ht => (Machine.isBounded_id _).mono ht⟩
  obtain ⟨q⟩ := ‹Nonempty (AdaptiveNetQ n In NetQ)›
  have hq : OracleComp.IsQueryBounded
      ((fun a => (a, PUnit.unit)) <$> ProbOracleComp.query (spec := netSpec
        (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) q) t := h.2 q PUnit.unit
  exact (OracleComp.IsCostBounded.liftBind_iff.mp
    ((OracleComp.isCostBounded_map_iff _ _ _).mp hq)).1

/-! ### Exactness of the tight budgets -/

/-- `k` sequential copies of the call `q`, discarding the replies. -/
private def callChain {ι : Type} {spec : OracleSpec ι} (q : ι) : ℕ → OracleComp spec Unit
  | 0 => pure ()
  | k + 1 => OracleComp.query q >>= fun _ => callChain q k

private theorem isQueryBounded_callChain {ι : Type} {spec : OracleSpec ι} (q : ι) (k : ℕ) :
    OracleComp.IsQueryBounded (callChain (spec := spec) q k) k := by
  induction k with
  | zero => exact .pure () 0
  | succ k ih =>
    rw [callChain]
    exact ((OracleComp.IsCostBounded.query q).bind fun _ => ih).mono (by omega)

/-- A budget for `k` calls followed by `f` covers the `k` calls and leaves `t - k` calls for
`f ()`, provided the call `q` has a reply `a`. -/
private theorem le_of_isQueryBounded_callChain_bind {ι : Type} {spec : OracleSpec ι} {β : Type}
    {q : ι} (a : spec q) {k t : ℕ} {f : Unit → OracleComp spec β}
    (h : OracleComp.IsQueryBounded (callChain q k >>= f) t) :
    k ≤ t ∧ OracleComp.IsQueryBounded (f ()) (t - k) := by
  induction k generalizing t with
  | zero =>
    simp only [callChain, pure_bind] at h
    exact ⟨Nat.zero_le _, by simpa using h⟩
  | succ k ih =>
    rw [callChain, bind_assoc] at h
    obtain ⟨h1, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    obtain ⟨hk, hf⟩ := ih (h2 a)
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_sub, Nat.add_comm 1 k] at hf

/-- Stateless witness machine: initialization makes `k` private samples, and every activation makes
`k` copies of the call `c` and then returns `r q`. -/
private def chainMachine {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} (c : ℕ ⊕ ιI) (k : ℕ)
    (r : (q : ιE) → E q) : Machine I E where
  State := Unit
  init := callChain (spec := unifSpec) 0 k
  handle q s := callChain (spec := probOracleSpec I) c k >>= fun _ => pure (r q, s)

private theorem chainMachine_isBounded {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (c : ℕ ⊕ ιI) (k : ℕ) (r : (q : ιE) → E q) : (chainMachine (I := I) c k r).IsBounded k :=
  ⟨isQueryBounded_callChain _ _, fun _ _ =>
    ((isQueryBounded_callChain _ _).bind fun _ => .pure _ 0).mono (by omega)⟩

/-- Running `k` exported calls `q` against a machine whose activation on `q` makes `m` copies of a
call `c` (with a reply `a`) and returns a fixed reply costs at least `k * m` calls. -/
private theorem le_of_isQueryBounded_runFrom_callChain {ιI ιE : Type} {I : ιI → Type}
    {E : ιE → Type} {β : Type} (M : Machine I E) {q : ιE} {c : ℕ ⊕ ιI}
    (a : probOracleSpec I c) {m : ℕ} {r : E q}
    (hM : ∀ s, (M.handle q).run s = callChain c m >>= fun _ => pure (r, s))
    (g : Unit → ProbOracleComp E β) (s : M.State) {k t : ℕ}
    (h : OracleComp.IsQueryBounded (M.runFrom (callChain (Sum.inr q) k >>= g) s) t) :
    k * m ≤ t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hq : M.runFrom (OracleComp.query (spec := probOracleSpec E) (Sum.inr q)) s =
        (M.handle q).run s :=
      Machine.runFrom_query _ _ _
    rw [callChain, bind_assoc, Machine.runFrom_bind, hq, hM, bind_assoc] at h
    simp only [pure_bind] at h
    obtain ⟨hm, hrest⟩ := le_of_isQueryBounded_callChain_bind a h
    have := ih hrest
    rw [Nat.succ_mul]
    omega

/-- Witness simulator: initialization and every activation make exactly `qD` private samples. -/
private def sampleSim (qD : ℕ) : AdaptiveAdversary 1 Unit Unit Unit Unit Unit
    (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Unit) where
  initial _ := ∅
  machine _ := chainMachine (Sum.inl 0) qD fun _ => AdaptiveNetR.net ()

/-- Witness adversary: initialization makes `qA` private samples and every activation makes
exactly `qA` calls to the simulator port. -/
private def callAdv (qA : ℕ) : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit Unit where
  initial _ := ∅
  machine _ := chainMachine (Sum.inr (AdaptiveNetQ.net ())) qA fun _ => ()

/-- Exactness of `adaptiveCompSimBound`: there are a simulator of budget `qD` and an adversary of
budget `qA` whose composition `compAdaptiveSim` has per-activation budget `t` exactly when
`adaptiveCompSimBound qD qA ≤ t`, so `compAdaptiveSim_isBounded` cannot be improved. -/
theorem compAdaptiveSim_isBounded_sharp (qD qA : ℕ) :
    ∃ (S_D : AdaptiveAdversary 1 Unit Unit Unit Unit Unit (AdaptiveNetQ 1 Unit Unit)
        (AdaptiveNetR Unit Unit Unit))
      (A : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit Unit),
      (∀ κ, (S_D.machine κ).IsBounded qD) ∧ (∀ κ, (A.machine κ).IsBounded qA) ∧
        ∀ κ t, ((compAdaptiveSim S_D A).machine κ).IsBounded t ↔
          adaptiveCompSimBound qD qA ≤ t := by
  refine ⟨sampleSim qD, callAdv qA, fun _ => chainMachine_isBounded _ _ _,
    fun _ => chainMachine_isBounded _ _ _, fun κ t => ⟨fun h => ?_, fun ht =>
      (compAdaptiveSim_isBounded (chainMachine_isBounded _ _ _)
        (chainMachine_isBounded _ _ _)).mono ht⟩⟩
  obtain ⟨hinit, hstep⟩ := h
  have hI : OracleComp.IsQueryBounded (callChain (spec := unifSpec) 0 qD >>= fun sP =>
      callChain (spec := unifSpec) 0 qA >>= fun sA => pure (sA, sP)) t := hinit
  obtain ⟨hD, hI'⟩ := le_of_isQueryBounded_callChain_bind (spec := unifSpec) (q := 0)
    (0 : Fin 1) hI
  obtain ⟨hA, -⟩ := le_of_isQueryBounded_callChain_bind (spec := unifSpec) (q := 0)
    (0 : Fin 1) hI'
  have hS : OracleComp.IsQueryBounded (((sampleSim qD).machine κ).runFrom
      (callChain (Sum.inr (AdaptiveNetQ.net ())) qA >>= fun _ => pure ((), ())) ()) t :=
    (OracleComp.isCostBounded_map_iff _ _ _).mp (hstep () ((), ()))
  have hmul := le_of_isQueryBounded_runFrom_callChain _ (0 : Fin 1) (fun _ => rfl) _ _ hS
  simp only [adaptiveCompSimBound, max_le_iff]
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos qD with rfl | hpos
  · simpa using hA
  · rw [max_eq_left hpos]
    exact hmul

private theorem sample_callChain {ιE : Type} {E : ιE → Type} (k : ℕ) :
    ProbOracleComp.sample (spec := E) (callChain (spec := unifSpec) 0 k) =
      callChain (spec := probOracleSpec E) (Sum.inl 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [callChain, callChain, ProbOracleComp.sample_bind, ih]
    rfl

private theorem liftRightProgram_callChain_inl {ιL ιR : Type} {L : ιL → Type} {R : ιR → Type}
    (k : ℕ) :
    Machine.liftRightProgram L (callChain (spec := probOracleSpec R) (Sum.inl 0) k) =
      callChain (spec := probOracleSpec (L ⊕ₒ R)) (Sum.inl 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [callChain, callChain, Machine.liftRightProgram_bind, ih]
    rfl

/-- Witness adversary for absorption: initialization and every activation make exactly `qA`
private samples. -/
private def sampleAdv (qA : ℕ) : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit Unit where
  initial _ := ∅
  machine _ := chainMachine (Sum.inl 0) qA fun _ => ()

/-- Witness environment for absorption: `qZ` `.status` queries when `qA = 0`, and `qZ` adversary
queries otherwise. -/
private def absorbProbeEnv (qZ qA : ℕ) : AdaptiveEnvironment 1 Unit Unit Unit Unit := fun _ _ =>
  if qA = 0 then
    callChain (spec := probOracleSpec _) (Sum.inr (Sum.inl AdaptivePartyQ.status)) qZ >>= fun _ =>
      pure true
  else
    callChain (spec := probOracleSpec _) (Sum.inr (Sum.inr ())) qZ >>= fun _ => pure true

private theorem absorbProbeEnv_isQueryBounded (qZ qA κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (absorbProbeEnv qZ qA κ z) qZ := by
  dsimp only [absorbProbeEnv]
  split_ifs
  · exact ((isQueryBounded_callChain _ _).bind fun _ => .pure _ 0).mono (by omega)
  · exact ((isQueryBounded_callChain _ _).bind fun _ => .pure _ 0).mono (by omega)

/-- `k` `.status` queries run against the lifted `sampleAdv qA` cost at least `k` calls. -/
private theorem le_of_isQueryBounded_runFrom_status {qA κ : ℕ} {β : Type}
    (g : Unit → ProbOracleComp (adaptiveExecSpec 1 Unit Unit Unit Unit) β)
    (s : (liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit)
      ((sampleAdv qA).machine κ)).State) {k t : ℕ}
    (h : OracleComp.IsQueryBounded ((liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit)
      ((sampleAdv qA).machine κ)).runFrom
        (callChain (Sum.inr (Sum.inl AdaptivePartyQ.status)) k >>= g) s) t) :
    k ≤ t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    let L := liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit) ((sampleAdv qA).machine κ)
    have hq : L.runFrom (OracleComp.query (spec := probOracleSpec _)
        (Sum.inr (Sum.inl AdaptivePartyQ.status))) s =
          (L.handle (Sum.inl AdaptivePartyQ.status)).run s :=
      Machine.runFrom_query _ _ _
    have hh : (L.handle (Sum.inl AdaptivePartyQ.status)).run s =
        OracleComp.query (spec := probOracleSpec (adaptivePartySpec 1 Unit Unit ⊕ₒ
          netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Unit)))
          (Sum.inr (Sum.inl AdaptivePartyQ.status)) >>= fun a => pure (a, s) := rfl
    rw [callChain, bind_assoc, Machine.runFrom_bind, hq, hh, bind_assoc] at h
    simp only [pure_bind] at h
    obtain ⟨h1, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have := ih (h2 (∅ : Finset (Fin 1)))
    omega

/-- Exactness of `adaptiveAbsorbBound`: there are an adversary of budget `qA` and an environment
making at most `qZ` calls whose absorbed environment `absorbAdaptiveAdversary` makes at most `t`
calls exactly when `adaptiveAbsorbBound qZ qA ≤ t`, so `absorbAdaptiveAdversary_isQueryBounded`
cannot be improved. -/
theorem absorbAdaptiveAdversary_isQueryBounded_sharp (qZ qA : ℕ) :
    ∃ (A : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit Unit)
      (Z : AdaptiveEnvironment 1 Unit Unit Unit Unit),
      (∀ κ, (A.machine κ).IsBounded qA) ∧ (∀ κ z, OracleComp.IsQueryBounded (Z κ z) qZ) ∧
        ∀ κ z t, OracleComp.IsQueryBounded (absorbAdaptiveAdversary A Z κ z) t ↔
          adaptiveAbsorbBound qZ qA ≤ t := by
  refine ⟨sampleAdv qA, absorbProbeEnv qZ qA, fun _ => chainMachine_isBounded _ _ _,
    absorbProbeEnv_isQueryBounded qZ qA, fun κ z t => ⟨fun h => ?_, fun ht =>
      (absorbAdaptiveAdversary_isQueryBounded (chainMachine_isBounded _ _ _)
        (absorbProbeEnv_isQueryBounded qZ qA κ z)).mono ht⟩⟩
  have h' : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (callChain (spec := unifSpec) 0 qA) >>= fun s =>
        Prod.fst <$> (liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit)
          ((sampleAdv qA).machine κ)).runFrom (absorbProbeEnv qZ qA κ z) s) t := h
  rw [sample_callChain] at h'
  obtain ⟨hA, hZ⟩ := le_of_isQueryBounded_callChain_bind (q := Sum.inl 0) (0 : Fin 1) h'
  have hZ' := (OracleComp.isCostBounded_map_iff _ _ _).mp hZ
  simp only [adaptiveAbsorbBound]
  by_cases hqA : qA = 0
  · subst hqA
    have habs : absorbProbeEnv qZ 0 κ z =
        callChain (spec := probOracleSpec _) (Sum.inr (Sum.inl AdaptivePartyQ.status)) qZ >>=
          fun _ => pure true := ite_eq_left rfl
    rw [habs] at hZ'
    have := le_of_isQueryBounded_runFrom_status _ _ hZ'
    simp only [zero_le, max_eq_right, Nat.mul_one, zero_add]
    omega
  · have habs : absorbProbeEnv qZ qA κ z =
        callChain (spec := probOracleSpec _) (Sum.inr (Sum.inr ())) qZ >>= fun _ => pure true :=
      ite_eq_right hqA
    rw [habs] at hZ'
    have hL : ∀ s, ((liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit)
        ((sampleAdv qA).machine κ)).handle (Sum.inr ())).run s =
          callChain (Sum.inl 0) qA >>= fun _ => pure ((), s) := fun s => by
      change Machine.liftRightProgram _ (callChain (Sum.inl 0) qA >>= fun _ => pure ((), s)) = _
      rw [Machine.liftRightProgram_bind, liftRightProgram_callChain_inl]
      rfl
    have := le_of_isQueryBounded_runFrom_callChain _ (0 : Fin 1) hL _ _ hZ'
    rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr hqA)]
    omega

/-! ### The corruption probe -/

/-- `3`-call adaptive environment probing whether the adversary corrupts party `i`: it reads the
corruption set via `.status`, asks the adversary to `.corrupt i`, reads `.status` again, and accepts
iff `i` was absent before and present afterwards. -/
@[expose] def corruptProbeEnv (i : Fin n) (NetQ NetR View : Type) :
    AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) :=
  fun _ _ => do
    let s₁ : Finset (Fin n) ← ProbOracleComp.query (Sum.inl AdaptivePartyQ.status)
    let _ ← ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt (In := In) (NetQ := NetQ) i))
    let s₂ : Finset (Fin n) ← ProbOracleComp.query (Sum.inl AdaptivePartyQ.status)
    pure (decide (i ∉ s₁) && decide (i ∈ s₂))

private theorem closeEval_runFrom_corruptProbe (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (z : List Bool) (s : AdaptiveRouterState (P.machine κ).State View n) :
    Machine.closeEval (Prod.fst <$> (adaptiveRouter mode P κ C).runFrom
      (corruptProbeEnv i NetQ NetR View κ z) s) =
      PMF.pure (mode = .adaptive ∧ i ∉ s.corrupted : Bool) := by
  dsimp only [corruptProbeEnv]
  have hst : ∀ s : AdaptiveRouterState (P.machine κ).State View n,
      ((adaptiveRouter mode P κ C).handle (.inl .status)).run s = pure (s.corrupted, s) :=
    fun _ => rfl
  uc_norm [hst]
  cases mode with
  | static =>
    have hco : ((adaptiveRouter .static P κ C).handle (.inr (.corrupt i))).run s =
        pure (if i ∈ s.corrupted then AdaptiveNetR.corrupt (some (P.corruptionReport κ i s))
          else .corrupt none, s) := by
      change (if i ∈ s.corrupted then
        pure (AdaptiveNetR.corrupt (some (P.corruptionReport κ i s)), s)
        else pure (.corrupt none, s)) = _
      split_ifs <;> rfl
    uc_norm [hco, hst]
    simp
  | adaptive =>
    let s' : AdaptiveRouterState (P.machine κ).State View n := if i ∈ s.corrupted then s else
      { inner := P.onCorrupt κ i s.inner, corrupted := insert i s.corrupted, trace := s.trace }
    have hco : ((adaptiveRouter .adaptive P κ C).handle (.inr (.corrupt i))).run s =
        pure (AdaptiveNetR.corrupt (some (P.corruptionReport κ i s')), s') := rfl
    uc_norm [hco, hst]
    by_cases hi : i ∈ s.corrupted <;> simp [s', hi]

/-- Against the adaptive dummy adversary, `corruptProbeEnv i` accepts with probability `1` in
`.adaptive` mode when `i ∉ C₀ κ`, and with probability `0` otherwise, for every protocol `P`. -/
theorem eval_adaptiveExec_dummy_corruptProbe (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (C₀ : ℕ → Finset (Fin n)) (i : Fin n) (κ : ℕ)
    (z : List Bool) :
    (adaptiveExec mode P (adaptiveDummyAdversary C₀ NetQ NetR)
        (corruptProbeEnv i NetQ NetR View) κ z).eval =
      PMF.pure (mode = .adaptive ∧ i ∉ C₀ κ : Bool) := by
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  rw [show (adaptiveRouter mode P κ (C₀ κ)).init.eval = _ from ProbComp.eval_bind _ _]
  uc_norm [ProbComp.eval_pure, ← Machine.closeEval_map, closeEval_runFrom_corruptProbe]
  exact (congrArg (P.machine κ).init.eval.bind
    (funext fun _ => congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl))).trans
    (PMF.bind_const _ (PMF.pure (mode = .adaptive ∧ i ∉ C₀ κ : Bool)))

/-- A simulator making no call at `κ` (neither at initialization nor in any activation) never
reaches the router, so `corruptProbeEnv i` sees the same corruption set twice and rejects with
probability `1`, for every protocol `Q` and mode. -/
theorem eval_adaptiveExec_corruptProbe_of_isBounded_zero (mode : CorruptionMode)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁))
    (i : Fin n) {κ : ℕ} (hS : (S.machine κ).IsBounded 0) (z : List Bool) :
    (adaptiveExec mode Q S (corruptProbeEnv i NetQ₁ NetR₁ View₁) κ z).eval = PMF.pure false := by
  obtain ⟨sA, hA⟩ := exists_eq_pure_of_isQueryBounded_zero hS.1
  obtain ⟨⟨r, sA'⟩, hq⟩ := exists_eq_pure_of_isQueryBounded_zero (hS.2 (.corrupt i) sA)
  let R := adaptiveRouter mode Q κ (S.initial κ)
  let L := liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (S.machine κ)
  have hst : ∀ (a : (S.machine κ).State) (s : (adaptiveRouter mode Q κ (S.initial κ)).State),
      (((liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (S.machine κ)).comp
        (adaptiveRouter mode Q κ (S.initial κ))).handle (.inl .status)).run (a, s) =
        pure (s.corrupted, (a, s)) := fun a s => by
    simp only [Machine.comp, liftAdaptiveAdversary, Machine.liftRight, StateT.run]
    uc_norm
  have hco : ∀ s : (adaptiveRouter mode Q κ (S.initial κ)).State,
      (((liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (S.machine κ)).comp
        (adaptiveRouter mode Q κ (S.initial κ))).handle (.inr (.corrupt i))).run (sA, s) =
        pure (r, (sA', s)) := fun s => by
    change Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode Q κ (S.initial κ)).runFrom
      (Machine.liftRightProgram _ (((S.machine κ).handle (.corrupt i)).run sA)) s = _
    rw [hq]
    uc_norm
  have hinit : (L.comp R).init = (fun sP => (sA, sP)) <$> R.init := by
    change (do let sP ← R.init; let a ← (S.machine κ).init; pure (a, sP)) = _
    simp only [hA, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rw [adaptiveExec, adaptiveExecMachine]
  simp only [Machine.run, Machine.link]
  change Machine.closeEval _ = _
  rw [hinit]
  uc_norm
  drop_uniform with sP
  uc_norm! [corruptProbeEnv, hst, hco]
  simp

/-- `corruptProbeEnv i` makes three calls on every path. -/
theorem corruptProbeEnv_isQueryBounded (i : Fin n) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptProbeEnv (In := In) (Out := Out) i NetQ NetR View κ z) 3 :=
  (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- Exact advantage of `corruptProbeEnv i` between the adaptive dummy adversary on `P` and any
simulator making no call at `κ` on any `Q`: `1` in `.adaptive` mode when `i ∉ C₀ κ`, and `0`
otherwise (in particular `0` in `.static` mode, where `.corrupt i` cannot extend the corruption
set). -/
theorem adaptiveAdvantage_corruptProbe_of_isBounded_zero (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂) (C₀ : ℕ → Finset (Fin n))
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁))
    (i : Fin n) {κ : ℕ} (hS : (S.machine κ).IsBounded 0) (z : List Bool) :
    adaptiveAdvantage mode P Q (adaptiveDummyAdversary C₀ NetQ₁ NetR₁) S
        (corruptProbeEnv i NetQ₁ NetR₁ View₁) κ z =
      if mode = .adaptive ∧ i ∉ C₀ κ then 1 else 0 := by
  rw [adaptiveAdvantage, eval_adaptiveExec_dummy_corruptProbe,
    eval_adaptiveExec_corruptProbe_of_isBounded_zero mode Q S i hS z]
  rcases mode with _ | _ <;> by_cases hi : i ∈ C₀ κ <;> simp [hi, Game.succProbability]

/-- Simulating the adaptive dummy adversary needs one call per activation: if `i ∉ C₀ κ`, every
simulator `S` making no call at `κ` is separated from `adaptiveDummyAdversary C₀` on `P` with
advantage `1` by the `3`-call environment `corruptProbeEnv i`, for every protocol `Q`, so no error
`ε κ 3 < 1` is achievable under `AdaptiveEnvWithin`. -/
theorem not_indistinguishableWithin_adaptiveDummy_of_isBounded_zero
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂} {C₀ : ℕ → Finset (Fin n)}
    {S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁)}
    {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ} {i : Fin n} (hi : i ∉ C₀ κ) (hS : (S.machine κ).IsBounded 0)
    (hε : ε κ 3 < 1) :
    ¬ Game.IndistinguishableWithin
      (adaptiveWorld .adaptive P (adaptiveDummyAdversary C₀ NetQ₁ NetR₁))
      (adaptiveWorld .adaptive Q S) AdaptiveEnvWithin ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ 3 ⟨corruptProbeEnv i NetQ₁ NetR₁ View₁, []⟩
    (corruptProbeEnv_isQueryBounded i κ []) ?_
  change ε κ 3 < adaptiveAdvantage .adaptive P Q _ S _ κ []
  simpa [adaptiveAdvantage_corruptProbe_of_isBounded_zero .adaptive P Q C₀ S i hS, hi] using hε

end Cslib.Crypto.Protocols.UC
