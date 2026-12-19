/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree.FiniteCfg
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Languages.Probabilistic.Dyadic
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo

/-!
# Dyadic exactness and statistical closeness of fair-coin modular simulation

Relates the fair-coin modular-sampling simulator `runRandSim` to the exact `unifFin`-based
semantics `evalRand`:

* When every `unifFin` query is dyadic (`IsDyadicDraw`), `runRandSim` at `prec = 0` matches
  `evalRand` identically (`eval_runRandSim_zero_eq_evalRand`).
* For any `R`-query randomized Word-RAM program, `runRandSim` at precision `prec` is within total
  variation distance `R / 2 ^ prec` of `evalRand` (`closeTo_evalRand_runRandSim`).

## Main definitions

* `Cslib.Probability.IsDyadicDraw`, `Cslib.WordRAM.RandDyadicBounds`: dyadic-query predicate and
  per-program execution bound for exact `prec = 0` simulation.

## Main results

* `Cslib.WordRAM.eval_runRandSim_eq_interpret`: exact interpretation law for `runRandSim`.
* `Cslib.WordRAM.eval_runRandSim_zero_eq_evalRand`: exact agreement with `evalRand` when
  `prec = 0` and every `unifFin` query is dyadic.
* `Cslib.WordRAM.closeTo_evalRand_runRandSim`: all-event statistical closeness within
  `R / 2 ^ prec`.
* `Cslib.WordRAM.runRand_isQueryBounded_steps`: a `T`-step run makes at most `T` `rand` calls.
-/

public section

namespace Cslib.WordRAM

open Cslib.GenericRAM Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF Randomized

variable {B : Basis} {r : ℕ}

private theorem runRand_eq_iterate_stepRand (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r) :
    runRand w p T cfg = OracleComp.iterate T (stepRand w p) cfg := by
  induction T generalizing cfg with
  | zero => simp [runRand_zero]
  | succ T ih =>
    rw [runRand_succ, OracleComp.iterate_succ_bind]
    exact congrArg (stepRand w p cfg >>= ·) (funext ih)

private theorem isDyadicDraw_iff_two_pow_size (n : ℕ) :
    IsDyadicDraw n ↔ 2 ^ n.size = n + 1 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨n.size, h.symm⟩⟩
  rcases k with _ | k
  · have : n = 0 := by omega
    subst this
    rfl
  · have hbits : n.size = k + 1 := by
      refine Nat.le_antisymm (Nat.size_le.mpr (by omega)) ?_
      by_contra hlt
      have := (Nat.lt_size_self n).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : n.size ≤ k))
      rw [Nat.pow_succ] at hk
      omega
    rw [hbits, hk]

/-- Every `unifFin` query encountered along `T` steps of `runRand` has a power-of-two range. -/
@[expose] def RandDyadicBounds (w : ℕ) (p : Program B r) (s : State r) (T : ℕ) : Prop :=
  OracleComp.QueriesSatisfy IsDyadicDraw (runRand w p T (.running s))

/-- Any query-constant bound equal to a dyadic range satisfies `RandDyadicBounds`. -/
theorem RandDyadicBounds.of_queriesSatisfy_eq {w T u : ℕ} {p : Program B r} {s : State r}
    (hu : IsDyadicDraw u) (hq : OracleComp.QueriesSatisfy (· = u) (runRand w p T (.running s))) :
    RandDyadicBounds w p s T :=
  hq.mono fun _ hn => hn ▸ hu

private noncomputable def approxFin (prec n : ℕ) : ProbComp (Fin (n + 1)) :=
  (fun k => ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩) <$>
    ProbComp.sampleModNat (n.size + prec) (n + 1)

private theorem eval_approxFin_zero_eq_unifFin {n : ℕ} (hn : IsDyadicDraw n) :
    ProbComp.eval (approxFin 0 n) = ProbComp.eval (ProbComp.unifFin n) := by
  have hpow : 2 ^ n.size = n + 1 := (isDyadicDraw_iff_two_pow_size n).mp hn
  simp only [approxFin, Nat.add_zero, ProbComp.eval_map, ProbComp.eval_sampleModNat,
    ProbComp.eval_unifFin]
  rw [← PMF.uniformOfFintype_map_equiv (finCongr hpow), PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin (2 ^ n.size)))) (funext fun x => ?_)
  have hlt : x.val < n + 1 := by simpa [hpow] using x.isLt
  ext
  simp [Nat.mod_eq_of_lt hlt]

private theorem map_symm_finEquiv_natCast (prec n : ℕ) :
    ((ProbComp.eval (ProbComp.sampleModNat (n.size + prec) (n + 1))).map
        (Nat.cast : ℕ → ZMod (n + 1))).map (ZMod.finEquiv (n + 1)).symm.toEquiv =
      ProbComp.eval (approxFin prec n) := by
  rw [approxFin, ProbComp.eval_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun k => ?_)
  apply (ZMod.finEquiv (n + 1)).injective
  rw [Function.comp_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    RingEquiv.apply_symm_apply]
  apply ZMod.val_injective
  simp only [ZMod.val_natCast]
  rfl

private theorem dist_approxFin_unifFin_le (prec n : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin (n + 1))) (ProbComp.eval (approxFin prec n))
      ((1 : ℝ≥0∞) / 2 ^ prec) := by
  have hclose := (closeTo_uniform_sampleModNat (n.size + prec) (n + 1)).map
    (ZMod.finEquiv (n + 1)).symm.toEquiv
  rw [PMF.uniformOfFintype_map_equiv, map_symm_finEquiv_natCast] at hclose
  refine hclose.mono ?_
  have hnn : (((n + 1 : ℕ) : ℝ≥0) / 2 ^ (n.size + prec)) ≤ (1 : ℝ≥0) / 2 ^ prec := by
    rw [pow_add, ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr ?_) (by positivity)
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_size_self n)
  simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using
    ENNReal.coe_le_coe.mpr hnn

private theorem stepRandSim_eq_interpret_stepRand (w prec : ℕ) (p : Program B r)
    (cfg : FiniteRandCfg B r) :
    FiniteRandCfg.denote <$> stepRandSim w prec p cfg =
      OracleComp.interpret (fun n => approxFin prec n) (stepRand w p cfg.denote) := by
  cases cfg with
  | faulted | halted _ _ => simp [stepRandSim, stepRand_faulted, stepRand_halted]
  | running fs =>
    rcases hr : randAt p fs.pc with _ | ⟨dst, src⟩
    · have hne : ∀ dst src, p[fs.pc]? ≠ some (.rand dst src) := fun dst src hpc => by
        simp [randAt, hpc] at hr
      simp only [stepRandSim, hr, FiniteRandCfg.denote]
      rw [stepRand_eq_ofOutcome_of_ne_rand (s := finiteToWordState fs) hne,
        OracleComp.interpret_pure, map_pure, denote_detStepFinite]
      rfl
    · have hpc := randAt_eq_some_iff.mp hr
      have hreg : (finiteToWordState fs).data.regs src = fs.regs src := rfl
      by_cases hfit : Fits w (fs.regs src)
      · rw [FiniteRandCfg.denote, stepRand_rand_of_fits hpc (hreg ▸ hfit)]
        simp only [stepRandSim, hr, hfit, ↓reduceIte, map_eq_pure_bind, ProbComp.sampleModNat,
          bind_assoc, pure_bind, OracleComp.interpret_bind, OracleComp.interpret_pure,
          ProbComp.unifFin, OracleComp.interpret_query, approxFin]
        refine congrArg (ProbComp.sampleBinaryNat ((fs.regs src).size + prec) >>= ·)
          (funext fun x => ?_)
        simp only [Nat.mod_mod]
        rfl
      · rw [FiniteRandCfg.denote, stepRand_rand_of_not_fits hpc (hreg ▸ hfit)]
        simp [stepRandSim, hr, hfit]

private theorem runRandSim_eq_interpret_runRand (w prec T : ℕ) (p : Program B r)
    (cfg : FiniteRandCfg B r) :
    FiniteRandCfg.denote <$> runRandSim w prec p T cfg =
      OracleComp.interpret (fun n => approxFin prec n) (runRand w p T cfg.denote) := by
  rw [runRandSim, runRand_eq_iterate_stepRand]
  induction T generalizing cfg with
  | zero => simp
  | succ T ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, OracleComp.interpret_bind,
      map_bind, ← stepRandSim_eq_interpret_stepRand w prec p cfg, bind_map_left]
    exact congrArg (stepRandSim w prec p cfg >>= ·) (funext ih)

/-- Exact output distribution of `runRandSim` after denoting finite configurations: each
`unifFin n` draw in `runRand` is interpreted via modular fair-coin sampling
`sampleModNat (n.size + prec) (n + 1)`. -/
theorem eval_runRandSim_eq_interpret (w prec T : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) :
    (ProbComp.eval (runRandSim w prec p T cfg)).map FiniteRandCfg.denote =
      ProbComp.eval (OracleComp.interpret
        (fun n => (fun k => ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩) <$>
          ProbComp.sampleModNat (n.size + prec) (n + 1))
        (runRand w p T cfg.denote)) := by
  rw [← ProbComp.eval_map, runRandSim_eq_interpret_runRand]
  rfl

/-- **Exact dyadic fair-coin simulation.** When every `unifFin` query made by `runRand` has a
power-of-two range `n + 1 = 2 ^ k`, `runRandSim` at precision `prec = 0` matches `evalRand`
identically after denoting finite configurations. -/
theorem eval_runRandSim_zero_eq_evalRand {w T : ℕ} {p : Program B r} {cfg : FiniteRandCfg B r}
    {s : State r} (hden : cfg.denote = .running s) (hd : RandDyadicBounds w p s T) :
    (ProbComp.eval (runRandSim w 0 p T cfg)).map FiniteRandCfg.denote = evalRand w p T s := by
  have hd' : OracleComp.QueriesSatisfy IsDyadicDraw (runRand w p T cfg.denote) := hden ▸ hd
  rw [← ProbComp.eval_map, runRandSim_eq_interpret_runRand, ProbComp.eval_interpret,
    OracleComp.QueriesSatisfy.interpret_congr hd'
      (fun n hn => eval_approxFin_zero_eq_unifFin hn),
    ← ProbComp.eval_interpret, ProbComp.interpret_unifFin, hden, evalRand]

/-- **General all-event statistical closeness for `unifFin` simulation.** Replacing each
`unifFin n` instruction by fair-coin modular sampling `sampleModNat (n.size + prec) (n + 1)` gives
output distribution within `(R : ℝ≥0∞) / 2 ^ prec` of `evalRand w p T s` whenever at most `R` `rand`
calls are made on any path. -/
theorem closeTo_evalRand_runRandSim {w prec T R : ℕ} {p : Program B r} {cfg : FiniteRandCfg B r}
    {s : State r} (hden : cfg.denote = .running s) (hcalls : RandCallsBounded w p s T R) :
    CloseTo (evalRand w p T s)
      ((ProbComp.eval (runRandSim w prec p T cfg)).map FiniteRandCfg.denote)
      ((R : ℝ≥0∞) / 2 ^ prec) := by
  have hcalls' : OracleComp.IsCostBounded (fun _ => 1) (runRand w p T cfg.denote) R := hden ▸ hcalls
  have h1 := OracleComp.closeTo_run_interpret_simulation_readOnly (cost := fun _ => 1)
    (oracle := fun n (_ : Unit) => (·, ()) <$> PMF.uniformOfFintype (Fin (n + 1)))
    (oracle' := fun _ n => ProbComp.eval (approxFin prec n))
    (relate := fun _ => PMF.pure ()) (ε := (1 : ℝ≥0∞) / 2 ^ prec)
    (step := fun n _ => by
      have hm := (dist_approxFin_unifFin_le prec n).map (fun x : Fin (n + 1) => (x, ()))
      have heq : (((·, ()) <$> PMF.uniformOfFintype (Fin (n + 1))).bind fun x =>
          (PMF.pure ()).map (x.1, ·)) =
          PMF.map (fun x : Fin (n + 1) => (x, ())) (PMF.uniformOfFintype (Fin (n + 1))) := by
        ext ⟨a, b⟩
        simp [PMF.bind_apply, PMF.map_apply]
      rw [heq]
      simpa only [PMF.pure_bind, Nat.cast_one, one_mul] using hm)
    (runRand w p T cfg.denote) hcalls' ()
  have hL : ((OracleComp.interpret (m := StateT Unit PMF)
      (fun n (_ : Unit) => (·, ()) <$> PMF.uniformOfFintype (Fin (n + 1)))
      (runRand w p T cfg.denote)).run ()).map Prod.fst = evalRand w p T s := by
    rw [OracleComp.run_interpret_stateless, hden, evalRand, ProbComp.eval,
      OracleComp.evalWith_eq_interpret]
    change PMF.map Prod.fst (PMF.map (·, ()) _) = _
    rw [PMF.map_comp]
    exact (PMF.map_id _).trans
      (congrArg (OracleComp.interpret · _) (funext fun _ => by simp [ProbComp.unifOracle]))
  have hR : ((PMF.pure ()).bind fun (_ : Unit) =>
      OracleComp.interpret (fun n => ProbComp.eval (approxFin prec n))
        (runRand w p T cfg.denote)) =
      (ProbComp.eval (runRandSim w prec p T cfg)).map FiniteRandCfg.denote := by
    rw [PMF.pure_bind, ← ProbComp.eval_map, runRandSim_eq_interpret_runRand,
      ProbComp.eval, OracleComp.evalWith_eq_interpret, OracleComp.interpret_interpret]
    exact congrArg (OracleComp.interpret · _) (funext fun _ => by
      simp [ProbComp.eval, OracleComp.evalWith_eq_interpret])
  rw [hL, hR] at h1
  simpa only [mul_one_div] using h1

private theorem stepRand_isQueryBounded_one (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    (stepRand w p cfg).IsQueryBounded 1 := by
  rcases cfg with s | ⟨v, d⟩ | _
  · by_cases hr : ∃ dst src, p[s.pc]? = some (.rand dst src)
    · obtain ⟨dst, src, hpc⟩ := hr
      by_cases hfit : Fits w (s.data.regs src)
      · rw [stepRand_rand_of_fits hpc hfit]
        simpa only [Nat.add_zero] using (ProbComp.isQueryBounded_unifFin _).bind fun _ => .pure _ 0
      · exact stepRand_rand_of_not_fits hpc hfit ▸ .pure _ 1
    · exact stepRand_eq_ofOutcome_of_ne_rand (fun _ _ h => hr ⟨_, _, h⟩) ▸ .pure _ 1
  · exact .pure _ 1
  · exact .pure _ 1

/-- Every `T`-step run makes at most `T` `rand` calls. -/
theorem runRand_isQueryBounded_steps (w T : ℕ) (p : Program B r) (s : State r) :
    RandCallsBounded w p s T T := by
  rw [RandCallsBounded, runRand_eq_iterate_stepRand]
  simpa only [Nat.mul_one] using
    OracleComp.IsCostBounded.iterate (stepRand_isQueryBounded_one w p) T (.running s)

end Cslib.WordRAM
