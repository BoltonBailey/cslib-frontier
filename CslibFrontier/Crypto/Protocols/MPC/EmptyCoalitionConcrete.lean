/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete security, output correctness, and separations for the empty MPC coalition

This module develops finite-resource concrete-security bounds, `CloseTo` output-correctness lifts,
and sharp separation witnesses for the empty coalition (`∅`) of `ProtocolFamily`:

1. **Concrete `Game.IndistinguishableWithin` lifts:** `Environment.forgetViews` transports concrete
   `Game.IndistinguishableWithin` and `ProtocolFamily.SemiHonestWithin` bounds from any coalition
   `I` to `∅` over arbitrary `{ResourceEmpty ResourceI}` and `{WithinEmpty WithinI}` without
   requiring `S.IsPPT E` or an efficiency certificate for `Environment.forgetViews`.
2. **Output-correctness characterization:** at coalition `∅`, `Protocol.realJoint` and `idealJoint`
   are deterministic lifts of the output distributions (`realJoint_empty_eq_map_outputs`,
   `idealJoint_empty_eq_map_outputs`), so `δ`-closeness between real protocol outputs and
   functionality outputs yields concrete `CloseTo` and `SemiHonestWithin` security against `∅`
   (`closeTo_emptyGame_of_output_closeTo`, `semiHonestWithin_empty_of_output_closeTo`).
3. **Sharp separation witnesses:**
   * `wrongOutputFamily` and `wrongOutputEnv` witness an empty-coalition correctness failure
     against every `SimulatorFamily` with exact advantage `1`
     (`advantage_wrongOutputFamily_empty_eq_one`).
   * `leakyCorrectFamily k` achieves exact `0`-error `SemiHonestWithin` at `∅` for every
     `Resource`, `Within`, and `Encoding` (`leakyCorrectFamily_empty_semiHonestWithin_zero`), yet
     leaks party `0`'s secret `Fin (k + 1)` input to party `1`, giving `leakyCorrectEnv k`
     universal advantage `k / (k + 1)` against every simulator (`advantage_leakyCorrectEnv_eq`)
     and `leakyFixedEnv k` exact advantage `1` against the constant simulator `leakyZeroSim k`
     (`advantage_leakyFixedEnv_zeroSim_eq_one`).

## Scope and gaps

* Preserves `MPC.Asymptotic` untouched (`ProtocolFamily.idealJoint_empty_eq_map_outputs` lives in
  `MPC.EmptyCoalition`). Like `EmptyCoalition`, the lifts
  from coalition `I` to `∅` transport `Environment.forgetViews` predicates without attaching a
  machine-level PPT certificate to `Environment.forgetViews`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.wrongOutputFamily`, `Cslib.Crypto.Protocols.MPC.wrongOutputEnv`:
  `2`-party protocol family returning wrong outputs (`false` vs `true`) detected at coalition `∅`.
* `Cslib.Crypto.Protocols.MPC.leakyCorrectFamily`, `Cslib.Crypto.Protocols.MPC.leakyCorrectEnv`,
  `Cslib.Crypto.Protocols.MPC.leakyFixedEnv`, `Cslib.Crypto.Protocols.MPC.leakyZeroSim`:
  output-correct `2`-party protocol family (`0`-error secure at `∅`) leaking party `0`'s private
  `Fin (k + 1)` value to coalition `{1}`.

## Main results

* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.indistinguishableWithin_empty_of_forgetViews`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.semiHonestWithin_empty_of_forgetViews`: concrete `∅`
  transfers from `Environment.forgetViews` over arbitrary resource classes.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.realJoint_empty_eq_map_outputs`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.closeTo_emptyGame_of_output_closeTo`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.semiHonestWithin_empty_of_output_closeTo`:
  empty-coalition security from concrete output closeness.
* `Cslib.Crypto.Protocols.MPC.advantage_wrongOutputFamily_empty_eq_one`: exact `1`
  empty-coalition distinguishing advantage for `wrongOutputFamily`.
* `Cslib.Crypto.Protocols.MPC.leakyCorrectFamily_empty_semiHonestWithin_zero`,
  `Cslib.Crypto.Protocols.MPC.realGame_leakyCorrectEnv_eq_pure_true`,
  `Cslib.Crypto.Protocols.MPC.idealGame_leakyCorrectEnv_succProbability`,
  `Cslib.Crypto.Protocols.MPC.advantage_leakyCorrectEnv_eq`,
  `Cslib.Crypto.Protocols.MPC.advantage_leakyFixedEnv_zeroSim_eq_one`:
  `0`-error empty-coalition security alongside `k / (k + 1)` universal and `1` fixed-simulator
  distinguishing advantages at `{1}`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

section ConcreteLifts

variable {m : ℕ}

namespace ProtocolFamily

/-- **Concrete `Game.IndistinguishableWithin` transfer from coalition `I` to `∅`:** over arbitrary
resource predicates `WithinEmpty` and `WithinI`, whenever `WithinEmpty n r Z` implies
`WithinI n (mapRes n r) (Z.forgetViews I)`, concrete `I`-coalition security yields concrete
`∅`-coalition security with `SimulatorFamily.empty P`. -/
theorem indistinguishableWithin_empty_of_forgetViews {ResourceEmpty ResourceI : Type*}
    {P : ProtocolFamily m} {W : WorldFamily P} {f : FunctionalityFamily P}
    {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {S : SimulatorFamily P I}
    {WithinEmpty : ℕ → ResourceEmpty → Environment P setup ∅ → Prop}
    {WithinI : ℕ → ResourceI → Environment P setup I → Prop}
    {εI : ℕ → ResourceI → ℝ≥0} (mapRes : ℕ → ResourceEmpty → ResourceI)
    (hforget : ∀ n r Z, WithinEmpty n r Z → WithinI n (mapRes n r) (Z.forgetViews I))
    (hI : Game.IndistinguishableWithin (P.realGame W setup I) (P.idealGame f setup I S)
      WithinI εI) :
    Game.IndistinguishableWithin (P.realGame W setup ∅)
      (P.idealGame f setup ∅ (SimulatorFamily.empty P)) WithinEmpty
      (fun n r => εI n (mapRes n r)) :=
  fun n r Z hZ => by
    rw [← realGame_forgetViews (I := I), ← idealGame_forgetViews (I := I)]
    exact hI n (mapRes n r) (Z.forgetViews I) (hforget n r Z hZ)

/-- Concrete `SemiHonestWithin` against `∅` for any encoding `E`, induced from `I`-coalition
indistinguishability without requiring `S.IsPPT E` or `IsPPT` of `Environment.forgetViews`. -/
theorem semiHonestWithin_empty_of_forgetViews {ResourceEmpty ResourceI : Type*}
    {P : ProtocolFamily m} {W : WorldFamily P} {f : FunctionalityFamily P}
    {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {S : SimulatorFamily P I} (E : P.Encoding)
    {WithinEmpty : ℕ → ResourceEmpty → Environment P setup ∅ → Prop}
    {WithinI : ℕ → ResourceI → Environment P setup I → Prop}
    {εI : ℕ → ResourceI → ℝ≥0} (mapRes : ℕ → ResourceEmpty → ResourceI)
    (hforget : ∀ n r Z, WithinEmpty n r Z → WithinI n (mapRes n r) (Z.forgetViews I))
    (hI : Game.IndistinguishableWithin (P.realGame W setup I) (P.idealGame f setup I S)
      WithinI εI) :
    P.SemiHonestWithin W f setup ∅ E WithinEmpty (fun n r => εI n (mapRes n r)) :=
  ⟨SimulatorFamily.empty P, SimulatorFamily.isPPT_empty E,
    indistinguishableWithin_empty_of_forgetViews mapRes hforget hI⟩

/-! ### Empty-coalition output correctness equivalence -/

/-- At `∅`, `proto.realJoint W ∅ x` is determined by its output marginal. -/
theorem realJoint_empty_eq_map_outputs {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (x : (i : Fin m) → In i) :
    proto.realJoint W ∅ x =
      ((proto.realJoint W ∅ x).map Prod.snd).map (fun out => (fun i => isEmptyElim i, out)) := by
  rw [PMF.map_comp]
  have hfn :
      ((fun out : (i : Fin m) → Out i =>
          (fun i : (∅ : Finset (Fin m)) => (isEmptyElim i : PartyView In Coins sc i), out)) ∘
        Prod.snd) = id :=
    funext fun r => Prod.ext (funext fun i => isEmptyElim i) rfl
  rw [hfn, PMF.map_id]

/-- Output closeness (`CloseTo` between protocol and functionality outputs) implies `CloseTo`
between the real and ideal empty-coalition games for every environment
`Z : Environment P setup ∅`. -/
theorem closeTo_emptyGame_of_output_closeTo {P : ProtocolFamily m} {W : WorldFamily P}
    {f : FunctionalityFamily P} {setup : ℕ → PMF P.Desc} {n : ℕ} {δ : ℝ≥0∞}
    (h : ∀ d x, CloseTo (((P.protocol n d).realJoint (W n d) ∅ x).map Prod.snd)
      (ProbComp.eval (f n d x)) δ)
    (Z : Environment P setup ∅) :
    CloseTo (P.realGame W setup ∅ Z n) (P.idealGame f setup ∅ (SimulatorFamily.empty P) Z n) δ := by
  simp only [realGame, idealGame]
  peel_binds d
  simp only [d_mem, ↓reduceDIte]
  peel_binds c
  rw [realJoint_empty_eq_map_outputs (P.protocol n d),
    idealJoint_empty_eq_map_outputs (f n d)]
  exact CloseTo.bind_left
    ((h d c.inputs).map (fun out =>
      (fun i : (∅ : Finset (Fin m)) =>
        (isEmptyElim i : PartyView (P.In n d) (P.Coins n d) (P.sc n d) i), out)))
    fun r => ProbComp.eval (Z.guess n d c.state r)

/-- **Concrete `SemiHonestWithin` from output closeness:** if at each `(n, d, x)` the protocol's
output distribution is within statistical distance `ε n` of the functionality output, then `P` in
`W` is `SemiHonestWithin W f setup ∅ E Within (fun n _ => ε n)` for every `{Resource}` and
`{Within}`. -/
theorem semiHonestWithin_empty_of_output_closeTo {Resource : Type*} {P : ProtocolFamily m}
    (W : WorldFamily P) (f : FunctionalityFamily P)
    (setup : ℕ → PMF P.Desc) (E : P.Encoding)
    (Within : ℕ → Resource → Environment P setup ∅ → Prop) (ε : ℕ → ℝ≥0)
    (h : ∀ n d x, CloseTo (((P.protocol n d).realJoint (W n d) ∅ x).map Prod.snd)
      (ProbComp.eval (f n d x)) (ε n : ℝ≥0∞)) :
    P.SemiHonestWithin W f setup ∅ E Within (fun n _ => ε n) :=
  ⟨SimulatorFamily.empty P, SimulatorFamily.isPPT_empty E, fun n _ Z _ =>
    Game.closeTo_iff_advantage_le.mp
      (closeTo_emptyGame_of_output_closeTo (W := W) (f := f) (setup := setup) (h n) Z)⟩

end ProtocolFamily

end ConcreteLifts

/-! ### Concrete empty-coalition failure and non-lifting separations -/

section Separations

/-- Canonical `2`-party protocol family whose parties always output `false`. -/
@[expose] def wrongOutputFamily : ProtocolFamily 2 where
  Desc := Unit
  spec _ _ := noOracleSpec
  sc _ _ := []
  In _ _ _ := Bool
  Coins _ _ _ := Unit
  Out _ _ _ := Bool
  protocol _ _ :=
    { sampleCoins _ := pure ()
      steps := .done fun _ _ => false }

/-- Ideal functionality for `wrongOutputFamily`: always outputs `true`. -/
@[expose] def wrongOutputFunc : FunctionalityFamily wrongOutputFamily :=
  fun _ _ => Functionality.ofDeterministic fun _ _ => true

/-- Deterministic `∅`-environment checking party `0`'s output on `wrongOutputFamily`. -/
@[expose] def wrongOutputEnv (setup : ℕ → PMF Unit) : Environment wrongOutputFamily setup ∅ where
  choose _ _ _ := pure ⟨fun _ => false, []⟩
  guess _ _ _ r := pure (r.2 0)

/-- Against every `SimulatorFamily` for `∅`, `wrongOutputEnv` distinguishes real from ideal
execution with exact advantage `1`. -/
theorem advantage_wrongOutputFamily_empty_eq_one (setup : ℕ → PMF Unit)
    (S : SimulatorFamily wrongOutputFamily ∅) (n : ℕ) :
    Game.advantage
        (wrongOutputFamily.realGame (fun _ _ => noOracleWorld) setup ∅ (wrongOutputEnv setup) n)
        (wrongOutputFamily.idealGame wrongOutputFunc setup ∅ S (wrongOutputEnv setup) n) = 1 := by
  have hreal :
      wrongOutputFamily.realGame (fun _ _ => noOracleWorld) setup ∅ (wrongOutputEnv setup) n =
        PMF.pure false := by
    simp only [ProtocolFamily.realGame, wrongOutputEnv]
    refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
    split_ifs with h
    · cases d
      simp [wrongOutputFamily, Protocol.realJoint, Protocol.evalWith_eq,
        Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt]
    · exact absurd hd h
  have hideal :
      wrongOutputFamily.idealGame wrongOutputFunc setup ∅ S (wrongOutputEnv setup) n =
        PMF.pure true := by
    simp only [ProtocolFamily.idealGame, wrongOutputEnv]
    refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
    split_ifs with h
    · rw [ProbComp.eval_pure, PMF.pure_bind, ProtocolFamily.idealJoint_empty_eq_map_outputs]
      dsimp only [wrongOutputFamily, wrongOutputFunc, Functionality.ofDeterministic]
      simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    · exact absurd hd h
  rw [hreal, hideal]
  exact Game.advantage_pure_of_ne (by decide)

/-- `2`-party protocol family over `Fin (k + 1)` that computes `![x 0, 0]` faithfully (hence is
`0`-error secure against `∅`) while sending `x 0` in the clear to party `1`. -/
@[expose] def leakyCorrectFamily (k : ℕ) : ProtocolFamily 2 where
  Desc := Unit
  spec _ _ := noOracleSpec
  sc _ _ := [.message 0 1 (Fin (k + 1))]
  In _ _ _ := Fin (k + 1)
  Coins _ _ _ := Unit
  Out _ _ _ := Fin (k + 1)
  protocol _ _ :=
    { sampleCoins _ := pure ()
      steps := .message (sender := 0) (receiver := 1) (fun st => st.1)
        (.done fun i ⟨⟨x, _⟩, _⟩ => if i = 0 then x else 0) }

/-- Ideal functionality for `leakyCorrectFamily k`: returns `x 0` to party `0` and `0` to
party `1`. -/
@[expose] def leakyCorrectFunc (k : ℕ) : FunctionalityFamily (leakyCorrectFamily k) :=
  fun _ _ => Functionality.ofDeterministic fun x i =>
    if i = 0 then x 0 else (0 : Fin (k + 1))

/-- **Empty-coalition `0`-error security of `leakyCorrectFamily k`:** for every `k`, `setup`, `E`,
and `{Within}`, `leakyCorrectFamily k` is `0`-error `SemiHonestWithin` at `∅`. -/
theorem leakyCorrectFamily_empty_semiHonestWithin_zero {Resource : Type*} (k : ℕ)
    (setup : ℕ → PMF Unit) (E : (leakyCorrectFamily k).Encoding)
    (Within : ℕ → Resource → Environment (leakyCorrectFamily k) setup ∅ → Prop) :
    (leakyCorrectFamily k).SemiHonestWithin (fun _ _ => noOracleWorld) (leakyCorrectFunc k)
      setup ∅ E Within (fun _ _ => 0) := by
  refine ProtocolFamily.semiHonestWithin_empty_of_output_closeTo (fun _ _ => noOracleWorld)
    (leakyCorrectFunc k) setup E Within (fun _ => 0) fun _ d x => ?_
  cases d
  dsimp only [leakyCorrectFamily, leakyCorrectFunc] at x ⊢
  rw [Protocol.realJoint, Protocol.evalWith_eq]
  simp only [Steps.evalWith_message, Steps.evalWith_done,
    Protocol.outputOfView, Steps.outputAt, Functionality.ofDeterministic,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
  have hconst : (fun i : Fin 2 => if i = 0 then x i else 0) =
      (fun i : Fin 2 => if i = 0 then x 0 else 0) :=
    funext fun i => by split_ifs with hi <;> simp [hi]
  simp only [hconst, PMF.bind_const]
  exact CloseTo.refl _

/-- `{1}`-coalition environment sampling a uniform `b : Fin (k + 1)` for party `0` and checking
whether party `1`'s received message equals party `0`'s output. -/
@[expose] noncomputable def leakyCorrectEnv (k : ℕ) (setup : ℕ → PMF Unit) :
    Environment (leakyCorrectFamily k) setup {1} where
  choose _ _ _ := do
    let b ← $ᵗ Fin (k + 1)
    return ⟨![b, 0], []⟩
  guess _ _ _ r :=
    let recv : Fin (k + 1) := (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
    let out0 : Fin (k + 1) := r.2 0
    pure (decide (recv = out0))

/-- In the real execution of `leakyCorrectFamily k`, `leakyCorrectEnv k` accepts with probability
`1`. -/
theorem realGame_leakyCorrectEnv_eq_pure_true (k : ℕ) (setup : ℕ → PMF Unit) (n : ℕ) :
    (leakyCorrectFamily k).realGame (fun _ _ => noOracleWorld) setup {1}
        (leakyCorrectEnv k setup) n =
      PMF.pure true := by
  refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  split_ifs with h
  · simp [leakyCorrectFamily, leakyCorrectEnv, Protocol.realJoint, Protocol.evalWith_eq,
      Steps.evalWith_message, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt]
  · exact absurd hd h

private noncomputable def leakyZeroInputSim {k : ℕ}
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    ProbComp ((i : ({1} : Finset (Fin 2))) →
      PartyView ((leakyCorrectFamily k).In n ()) ((leakyCorrectFamily k).Coins n ())
        ((leakyCorrectFamily k).sc n ()) i) :=
  S n () (fun _ => show (leakyCorrectFamily k).In n () _ from (0 : Fin (k + 1)))
    (fun _ => show (leakyCorrectFamily k).Out n () _ from (0 : Fin (k + 1)))

private theorem idealGame_leakyCorrectEnv_eq (k : ℕ) (setup : ℕ → PMF Unit)
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    (leakyCorrectFamily k).idealGame (leakyCorrectFunc k) setup {1} S
        (leakyCorrectEnv k setup) n =
      (ProbComp.eval (leakyZeroInputSim S n)).bind fun v =>
        (PMF.uniformOfFintype (Fin (k + 1))).map fun b =>
          decide ((v ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl = b) := by
  have hSim : ∀ b : Fin (k + 1),
      S n () (({1} : Finset (Fin 2)).restrict ![b, (0 : Fin (k + 1))])
        (({1} : Finset (Fin 2)).restrict fun i : Fin 2 =>
          if i = 0 then ![b, (0 : Fin (k + 1))] 0 else (0 : Fin (k + 1))) =
        leakyZeroInputSim S n := by
    intro b
    refine congrArg₂ (S n ()) ?_ ?_ <;>
      (funext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl)
  simp only [ProtocolFamily.idealGame, leakyCorrectEnv]
  refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  split_ifs with h
  · cases d
    rw [ProbComp.eval_bind, ProbComp.eval_uniform]
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (by pmf_swap)
    have hev := eval_idealJoint (leakyCorrectFunc k n ()) {1} (S n ()) ![b, 0]
    rw [hev]
    simp only [leakyCorrectFunc, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind,
      Matrix.cons_val_zero, PMF.bind_map, Function.comp_def, ↓reduceIte]
    exact congrArg (fun p => (ProbComp.eval p).bind _) (hSim b)
  · exact absurd hd h

/-- Against **every** simulator `S`, `leakyCorrectEnv k` accepts in the ideal game with exact
probability `(k + 1)⁻¹`. -/
theorem idealGame_leakyCorrectEnv_succProbability (k : ℕ) (setup : ℕ → PMF Unit)
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    Game.succProbability
        ((leakyCorrectFamily k).idealGame (leakyCorrectFunc k) setup {1} S
          (leakyCorrectEnv k setup) n) =
      ((k : ℝ≥0) + 1)⁻¹ := by
  have heval :
      ((leakyCorrectFamily k).idealGame (leakyCorrectFunc k) setup {1} S
          (leakyCorrectEnv k setup) n) true =
        ((k : ℝ≥0∞) + 1)⁻¹ := by
    rw [idealGame_leakyCorrectEnv_eq, PMF.bind_apply]
    have hrow : ∀ v : (i : ({1} : Finset (Fin 2))) →
        PartyView ((leakyCorrectFamily k).In n ()) ((leakyCorrectFamily k).Coins n ())
          ((leakyCorrectFamily k).sc n ()) i,
        ((PMF.uniformOfFintype (Fin (k + 1))).map fun b : Fin (k + 1) =>
          decide ((v ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl = b)) true =
          ((k : ℝ≥0∞) + 1)⁻¹ := by
      intro v
      let g : Fin (k + 1) := (v ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
      rw [PMF.map_apply, tsum_eq_single g (fun b hb => by simp [g, hb.symm])]
      simp [g, PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp_rw [hrow]
    rw [ENNReal.tsum_mul_right, (ProbComp.eval (leakyZeroInputSim S n)).tsum_coe, one_mul]
  ennreal_to_nnreal [Game.succProbability] using heval

/-- Universal `{1}`-coalition distinguishing advantage `k / (k + 1)` on `leakyCorrectFamily k`
against every simulator `S` (`1 / 2` for `k = 1`, approaching `1` as `k` grows). -/
theorem advantage_leakyCorrectEnv_eq (k : ℕ) (setup : ℕ → PMF Unit)
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    Game.advantage
        ((leakyCorrectFamily k).realGame (fun _ _ => noOracleWorld) setup {1}
          (leakyCorrectEnv k setup) n)
        ((leakyCorrectFamily k).idealGame (leakyCorrectFunc k) setup {1} S
          (leakyCorrectEnv k setup) n) =
      (k : ℝ≥0) / ((k : ℝ≥0) + 1) := by
  rw [realGame_leakyCorrectEnv_eq_pure_true, Game.advantage_pure_true_left,
    Game.failProbability_eq, idealGame_leakyCorrectEnv_succProbability]
  have hpos : (0 : ℝ≥0) < (k : ℝ≥0) + 1 := by positivity
  rw [eq_div_iff hpos.ne', tsub_mul, one_mul, inv_mul_cancel₀ hpos.ne', add_tsub_cancel_right]

/-- Fixed non-zero input environment (`x 0 = 1`) for `leakyCorrectFamily k` (`1 ≤ k`). -/
@[expose] def leakyFixedEnv (k : ℕ) (setup : ℕ → PMF Unit) :
    Environment (leakyCorrectFamily k) setup {1} where
  choose _ _ _ := pure ⟨![⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, 0], []⟩
  guess _ _ _ r :=
    let recv : Fin (k + 1) := (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
    pure (decide (recv = ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))

/-- Constant zero-view simulator for `leakyCorrectFamily k`. -/
@[expose] def leakyZeroSim (k : ℕ) : SimulatorFamily (leakyCorrectFamily k) {1} :=
  fun _ _ _ _ => pure fun _ => ⟨(0 : Fin (k + 1)), (), (fun _ => (0 : Fin (k + 1)), ())⟩

/-- Against `leakyZeroSim k` (`1 ≤ k`), `leakyFixedEnv k` distinguishes real from ideal with exact
advantage `1`. -/
theorem advantage_leakyFixedEnv_zeroSim_eq_one {k : ℕ} (hk : 1 ≤ k) (setup : ℕ → PMF Unit)
    (n : ℕ) :
    Game.advantage
        ((leakyCorrectFamily k).realGame (fun _ _ => noOracleWorld) setup {1}
          (leakyFixedEnv k setup) n)
        ((leakyCorrectFamily k).idealGame (leakyCorrectFunc k) setup {1} (leakyZeroSim k)
          (leakyFixedEnv k setup) n) = 1 := by
  have h1 : (0 : Fin (k + 1)) ≠ ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)] at hv
  have hreal :
      (leakyCorrectFamily k).realGame (fun _ _ => noOracleWorld) setup {1}
          (leakyFixedEnv k setup) n =
        PMF.pure true := by
    refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
    split_ifs with h
    · simp [Protocol.realJoint, Protocol.evalWith_eq, leakyCorrectFamily, leakyFixedEnv,
        Steps.evalWith_message, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt]
    · exact absurd hd h
  have hideal :
      (leakyCorrectFamily k).idealGame (leakyCorrectFunc k) setup {1} (leakyZeroSim k)
          (leakyFixedEnv k setup) n =
        PMF.pure false := by
    refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
    split_ifs with h
    · rw [leakyFixedEnv, ProbComp.eval_pure, PMF.pure_bind, eval_idealJoint]
      simp [leakyCorrectFunc, leakyZeroSim, Functionality.ofDeterministic, h1]
    · exact absurd hd h
  rw [hreal, hideal]
  exact Game.advantage_pure_of_ne (by decide)

end Separations

end Cslib.Crypto.Protocols.MPC
