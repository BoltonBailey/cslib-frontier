/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVSignature
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Tight EUF-CMA to SIS Reduction for Idealized GPV Salted Signatures

This module proves the tight EUF-CMA-to-SIS reduction
(`Cslib.Crypto.GPVSignature.gpv_ideal_euf_cma_to_sis`) for
`Cslib.Crypto.GPVSignature.gpvSigSchemeIdeal` (defined in
`CslibFrontier.Crypto.Computational.GPVSignature`).
Notice that `gpvSigSchemeIdeal`'s `SignCoins` draws a clamped `2 ^ (w * n)` preimage table via
`PMF.pi` per signing call, so this remains a distributional `PMF` / `OracleComp` reduction step
(not directly PPT-realizable), and the non-trivial SIS regime requires `2 * bound < 2 ^ w`
(when `2 ^ w ≤ 2 * bound` and `m > 0`, `Pi.single 0 (2 ^ w : ℤ)` is a trivial solution).
Machine-level PPT realization, word-level `ROMSignature.EUFCMA` under `SIS`, and source-checked
`CslibFrontierResults/` registration remain tracked under `#6861`, `#1213`, and `#640`.

## Tight reduction without `(q_h + 1)` loss

Given any `(q_s, q_h)`-call-bounded `ROMSignature.Forger` and any trapdoor-free short preimage
distribution `D` on `Fin m → ℤ` (supported on `[-bound, bound]^m`), `gpvSisSolver` answers every
fresh hash query `H(m, r)` by drawing `e ← D` and programming `H(m, r) := eᵀ A`, and answers
signing queries on `m` by drawing `r ← Unif`, `e ← D`, programming `H(m, r) := eᵀ A`, and
returning `(r, e)`. When the forger outputs a valid forgery `(m*, (r*, e*))` with `m*` never signed,
a deferred-resampling state simulation (`OracleComp.run_interpret_simulation`) shows
the stored preimage `e'` for `(m*, r*)` is drawn independently from `gpvCondPre D A u*`, so
`e* - e'` is a valid `SIS.IsSolution Aᵀ (2 * bound)` unless `e' = e*` (probability `≤ p_max`,
or `(2 ^ (w * n))⁻¹` if `(m*, r*)` was never queried, giving `max p_max (2 ^ (w * n))⁻¹`).

## Main definitions

* `Cslib.Crypto.GPVSignature.gpvJointDist`, `Cslib.Crypto.GPVSignature.gpvSyndromeDist`,
  `Cslib.Crypto.GPVSignature.gpvCondPre`: trapdoor-free syndrome and conditional preimage
  distributions.
* `Cslib.Crypto.GPVSignature.GPVSisCache`, `Cslib.Crypto.GPVSignature.gpvSisHandler`,
  `Cslib.Crypto.GPVSignature.gpvSisExtract`, `Cslib.Crypto.GPVSignature.gpvSisSolver`,
  `Cslib.Crypto.GPVSignature.gpvSisProb`: explicit trapdoor-free `PMF` SIS solver, cache/handler
  API, and uniform-matrix success probability.

## Main results

* `Cslib.Crypto.GPVSignature.gpv_ideal_euf_cma_to_sis`: idealized noncomputable `PMF` / `OracleComp`
  EUF-CMA → SIS reduction (yielding `SIS.IsSolution A_sis (2 * bound) z`, whose Euclidean norm
  bound follows from `Cslib.Crypto.SIS.IsSolution.isEll2Solution`).

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVSignature

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.DualRegev
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Trapdoor-free syndrome and conditional preimage decomposition -/

/-- Joint distribution `(eᵀ A, e)` for `e ← D`. -/
@[expose] noncomputable def gpvJointDist {n m w : ℕ} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) :=
  D.map fun e => (gpvSyndromeOf A e, e)

/-- Marginal syndrome distribution `eᵀ A` for `e ← D`. -/
@[expose] noncomputable def gpvSyndromeDist {n m w : ℕ} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : PMF (Fin n → ZMod (2 ^ w)) :=
  (gpvJointDist D A).map Prod.fst

/-- Conditional preimage distribution of `e ← D` given `eᵀ A = u`. -/
@[expose] noncomputable def gpvCondPre {n m w : ℕ} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (u : Fin n → ZMod (2 ^ w)) : PMF (Fin m → ℤ) :=
  PMF.conditionalSnd (gpvJointDist D A) u

private theorem gpvMem_support_condPre {n m w : ℕ} {D : PMF (Fin m → ℤ)}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {u : Fin n → ZMod (2 ^ w)}
    (hu : u ∈ (gpvSyndromeDist D A).support) {e : Fin m → ℤ}
    (he : e ∈ (gpvCondPre D A u).support) :
    gpvSyndromeOf A e = u ∧ e ∈ D.support := by
  have hmem := (PMF.mem_support_conditionalSnd_iff (gpvJointDist D A) u hu e).mp he
  supp_cases hmem [gpvJointDist] with ⟨e', he', hsyn, rfl⟩
  exact ⟨hsyn, he'⟩

/-! ### Explicit trapdoor-free SIS solver -/

/-- Explicit preimage-programmed random-oracle cache mapping `(msg, r)` to `(u, e?)`, where
signing queries store `none` and hash queries store `some e`. -/
abbrev GPVSisCache (n m w lam : ℕ) (M : Type) :=
  List ((M × GPVSalt lam) × ((Fin n → ZMod (2 ^ w)) × Option (Fin m → ℤ)))

/-- Stateful random-oracle handler for `gpvSisSolver`: answers signing queries using fresh `e ← D`
with no stored preimage (`none`, prepending/shadowing any prior entry at `(msg, r)` on salt
collision), and lazily answers hash queries with `gpvSyndromeOf A e` while caching `some e`. -/
@[expose] noncomputable def gpvSisHandler {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (D : PMF (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (q : M ⊕ (M × GPVSalt lam)) →
      StateT (GPVSisCache n m w lam M) PMF
        (ROMSignature.ForgerSpec M (M × GPVSalt lam) (GPVSig m lam) (Fin n → ZMod (2 ^ w)) q)
  | .inl msg => fun cache =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      D.map fun e =>
        ((r, e), ((msg, r), (gpvSyndromeOf A e, none)) :: cache)
  | .inr x => fun cache =>
    match cache.lookup x with
    | some (u, _) => PMF.pure (u, cache)
    | none => D.map fun e =>
      (gpvSyndromeOf A e, (x, (gpvSyndromeOf A e, some e)) :: cache)

/-- Extract candidate SIS solution `e* - e'` when `cache.lookup (msg, salt)` records a hashed
preimage `some e'`, returning `0` otherwise. -/
@[expose] def gpvSisExtract {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (cache : GPVSisCache n m w lam M) (msig : M × GPVSig m lam) : Fin m → ℤ :=
  let (msg, salt, eStar) := msig
  match cache.lookup (msg, salt) with
  | some (_, some e') => eStar - e'
  | _ => 0

/-- Explicit trapdoor-free SIS solver from any `ROMSignature.Forger` and short sampler `D`:
given `A_sis ∈ ℤ_{2^w}^{n × m}`, runs `forger` on public key `A_sisᵀ` with `gpvSisHandler` and
extracts `e* - e'` via `gpvSisExtract`. -/
@[expose] noncomputable def gpvSisSolver {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (D : PMF (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (A_sis : Matrix (Fin n) (Fin m) (ZMod (2 ^ w))) : PMF (Fin m → ℤ) :=
  forger.coins.bind fun coins =>
    ((OracleComp.interpret (gpvSisHandler D A_sisᵀ)
      (forger.forge A_sisᵀ coins)).run []).map fun (msig, cache) =>
        gpvSisExtract cache msig

/-- Success probability that `gpvSisSolver` solves `SIS.IsSolution A_sis (2 * bound) z` (note the
`2 * bound` SIS norm bound) under uniform `A_sis ∈ ℤ_{2^w}^{n × m}`. -/
@[expose] noncomputable def gpvSisProb {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (bound : ℕ) (D : PMF (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w))) : ℝ≥0 :=
  Game.succProbability do
    let A_sis ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod (2 ^ w)))
    let z ← gpvSisSolver D forger A_sis
    return decide (SIS.IsSolution A_sis (2 * bound) z)

/-- Success probability of `gpvSisSolver` on transposed trapdoor-generated matrices `Aᵀ`. -/
private noncomputable def gpvSisProbUnder {n m w lam : ℕ} {Trapdoor M : Type} [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (bound : ℕ) (D : PMF (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w))) : ℝ≥0 :=
  Game.succProbability do
    let keys ← ProbComp.eval T.trapGen
    let z ← gpvSisSolver D forger keys.1ᵀ
    return decide (SIS.IsSolution keys.1ᵀ (2 * bound) z)

/-! ### Game-hopping security proof (Hops 0 → 4) -/

section GameHops

variable {n m w lam bound : ℕ} {Trapdoor M : Type} [DecidableEq M]

private abbrev GPVDigest (n w : ℕ) := Fin n → ZMod (2 ^ w)
private abbrev GPVQuery (M : Type) (lam : ℕ) := M × GPVSalt lam
private abbrev GPVBasicState (n w lam : ℕ) (M : Type) :=
  List (GPVQuery M lam × GPVDigest n w) × List M
private abbrev GPVTaggedState (n w lam : ℕ) (M : Type) :=
  List (GPVQuery M lam × (GPVDigest n w × Bool)) × List M

/-- Final verification continuation of `ROMSignature.eufCmaGame` for `gpvSigSchemeIdeal`. -/
private noncomputable def gpvVerifyPost (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (bound : ℕ) :
    (M × GPVSig m lam) × GPVBasicState n w lam M → PMF Bool
  | ((msg, sig), (cache, signed)) =>
    ((ROMSignature.oracle (GPVDigest n w) (msg, sig.1)).run cache).map fun x =>
      decide (gpvSyndromeOf A sig.2 = x.1 ∧ ∀ i, (sig.2 i).natAbs ≤ bound) &&
        !signed.contains msg

/-- Shared Hop 1–3 handler: signs with uniform salt `r`, syndrome `u ← synDist`, and preimage
`e ← preDist u`, and answers hash queries lazily via `memoize (fun _ => synDist)`. -/
private noncomputable def gpvHopHandler (synDist : PMF (GPVDigest n w))
    (preDist : GPVDigest n w → PMF (Fin m → ℤ)) :
    (q : M ⊕ GPVQuery M lam) →
      StateT (GPVBasicState n w lam M) PMF
        (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
  | .inl msg => fun (cache, signed) =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      synDist.bind fun u =>
        (preDist u).map fun e =>
          ((r, e), (((msg, r), u) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    (memoize (fun _ => synDist) x cache).map fun ans => (ans.1, (ans.2, signed))

/-- Hop 3' tagged handler: records `false` on signing overwrites and `true` on hash queries. -/
private noncomputable def gpvHandler3Tagged (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (q : M ⊕ GPVQuery M lam) →
      StateT (GPVTaggedState n w lam M) PMF
        (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
  | .inl msg => fun (cache, signed) =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      (gpvSyndromeDist D A).bind fun u =>
        (gpvCondPre D A u).map fun e =>
          ((r, e), (((msg, r), (u, false)) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    match cache.lookup x with
    | some (u, _) => PMF.pure (u, (cache, signed))
    | none => (gpvSyndromeDist D A).map fun u =>
      (u, ((x, (u, true)) :: cache, signed))

private noncomputable def gpvSignFinish {n m w lam : ℕ} {M : Type} (bound : ℕ)
    (msg : M) (coins : GPVSalt lam × (GPVDigest n w → GPVBoundedVec m bound))
    (u : GPVDigest n w) (signed : List M) : GPVSig m lam × List M :=
  ((coins.1, (coins.2 u).val), msg :: signed)

private theorem gpvHandler_eq_lazyProgram (T : GPVTrapdoor n m w Trapdoor) (tr : Trapdoor) :
    ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr =
      RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (GPVDigest n w))
        (fun _ : M => true) (fun _ h => nomatch h)
        (fun msg => (gpvSigSchemeIdeal T M lam bound).signCoins tr msg)
        (fun msg coins => (msg, coins.1)) (gpvSignFinish bound) := by
  funext q st
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [ROMSignature.handler, gpvSigSchemeIdeal, RandomOracle.lazyProgramHandler, dite_true,
      gpvSignFinish, ROMSignature.oracle, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  · simp only [ROMSignature.handler, RandomOracle.lazyProgramHandler, ROMSignature.oracle,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map]
    rfl

private theorem gpvOverwrite_eq_handler1 (T : GPVTrapdoor n m w Trapdoor) (tr : Trapdoor) :
    RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (GPVDigest n w))
      (fun _ : M => true) (fun _ h => nomatch h)
      (fun msg => (gpvSigSchemeIdeal T M lam bound).signCoins tr msg)
      (fun msg coins => (msg, coins.1)) (gpvSignFinish bound) =
    gpvHopHandler (PMF.uniformOfFintype (GPVDigest n w))
      (fun u => (ProbComp.eval (T.samplePre tr u)).map fun e => (gpvClampVec bound e).val) := by
  funext q st
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [RandomOracle.overwriteProgramHandler, dite_true, gpvSigSchemeIdeal, gpvHopHandler,
      gpvSignFinish, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
    have hpi := congrArg (PMF.map fun e : GPVBoundedVec m bound =>
        ((r, e.val), ((msg, r), u) :: cache, msg :: signed))
      (PMF.pi_map_eval (fun u' => (ProbComp.eval (T.samplePre tr u')).map (gpvClampVec bound)) u)
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hpi
  · simp only [RandomOracle.overwriteProgramHandler, gpvHopHandler]

private theorem gpvHop01_closeTo (T : GPVTrapdoor n m w Trapdoor) (tr : Trapdoor)
    {prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)}
    {q_s q_h : ℕ}
    (hqS : OracleComp.IsCostBounded ROMSignature.signingCost prog q_s)
    (hqH : OracleComp.IsCostBounded ROMSignature.hashCost prog q_h) :
    CloseTo
      ((OracleComp.interpret (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr) prog).run
        ([], []))
      ((OracleComp.interpret (gpvHopHandler (PMF.uniformOfFintype (GPVDigest n w))
        (fun u => (ProbComp.eval (T.samplePre tr u)).map fun e => (gpvClampVec bound e).val))
          prog).run ([], []))
      ((q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹) := by
  rw [gpvHandler_eq_lazyProgram, ← gpvOverwrite_eq_handler1 T tr]
  have hminEnt : ∀ msg : M, true = true → ∀ q : GPVQuery M lam,
      (((gpvSigSchemeIdeal T M lam bound).signCoins tr msg).map fun coins => (msg, coins.1)) q ≤
        ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
    intro msg _ q
    have hcomp :
        ((gpvSigSchemeIdeal T M lam bound).signCoins tr msg).map (fun c => (msg, c.1)) =
          (((gpvSigSchemeIdeal T M lam bound).signCoins tr msg).map Prod.fst).map (msg, ·) :=
      (PMF.map_comp _ _ _).symm
    rw [hcomp]
    simp only [gpvSigSchemeIdeal, PMF.map_fst_bind_pair]
    refine RandomOracle.map_comp_apply_le_of_injective (g := id)
      (fun _ _ h => (Prod.mk.inj h).2) (fun r => ?_) q
    simp only [PMF.map_id, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, le_rfl]
  have hqS' : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog q_s :=
    hqS.of_le fun q => by cases q <;> simp [ROMSignature.signingCost]
  have hqH' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog q_h :=
    hqH.of_le fun q => by cases q <;> simp [ROMSignature.hashCost]
  ro_reprogram using [hminEnt, hqS', hqH']

private theorem gpvHop12_closeTo (D : PMF (Fin m → ℤ))
    (preDist : GPVDigest n w → PMF (Fin m → ℤ))
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {ε_syn : ℝ≥0∞}
    (hsyn : CloseTo (PMF.uniformOfFintype (GPVDigest n w)) (gpvSyndromeDist D A) ε_syn)
    {prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)}
    {Q : ℕ} (hQ : OracleComp.IsQueryBounded prog Q) :
    CloseTo
      ((OracleComp.interpret (gpvHopHandler (PMF.uniformOfFintype (GPVDigest n w))
        preDist) prog).run ([], []))
      ((OracleComp.interpret (gpvHopHandler (gpvSyndromeDist D A) preDist) prog).run ([], []))
      ((Q : ℝ≥0∞) * ε_syn) := by
  rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine hQ.closeTo_runWith (fun q st => ?_) ([], [])
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [Nat.cast_one, one_mul, gpvHopHandler]
    exact CloseTo.bind_right _ fun r _ => hsyn.bind_left _
  · simp only [Nat.cast_one, one_mul, gpvHopHandler]
    cases hlook : cache.lookup x with
    | some u =>
      simp only [memoize_of_some _ _ _ _ hlook]
      exact (CloseTo.refl _).mono bot_le
    | none =>
      simp only [memoize_of_none _ _ _ hlook]
      exact (hsyn.bind_left _).map _

private theorem gpvHop23_closeTo (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {tr : Trapdoor} {ε_pre : ℝ≥0∞}
    (hpre : ∀ u ∈ (gpvSyndromeDist D A).support,
      CloseTo (ProbComp.eval (T.samplePre tr u)) (gpvCondPre D A u) ε_pre)
    {prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)}
    {q_s : ℕ} (hqS : OracleComp.IsCostBounded ROMSignature.signingCost prog q_s) :
    CloseTo
      ((OracleComp.interpret (gpvHopHandler (gpvSyndromeDist D A)
        (fun u => (ProbComp.eval (T.samplePre tr u)).map fun e => (gpvClampVec bound e).val))
          prog).run ([], []))
      ((OracleComp.interpret (gpvHopHandler (gpvSyndromeDist D A) (gpvCondPre D A)) prog).run
        ([], []))
      ((q_s : ℝ≥0∞) * ε_pre) := by
  rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine hqS.closeTo_runWith (fun q st => ?_) ([], [])
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [ROMSignature.signingCost, Nat.cast_one, one_mul, gpvHopHandler]
    peel_binds r u
    have hclamp :
        (gpvCondPre D A u).map (fun e => (gpvClampVec bound e).val) = gpvCondPre D A u :=
      (PMF.map_congr_on_support (gpvCondPre D A u) _ id fun e he =>
        gpvClampVec_val_eq_self (hD e (gpvMem_support_condPre u_mem he).2)).trans (PMF.map_id _)
    exact (hclamp ▸ (hpre u u_mem).map fun e => (gpvClampVec bound e).val).map _
  · simp [ROMSignature.signingCost, gpvHopHandler]

private def gpvStripTag {n w : ℕ} : GPVDigest n w × Bool → GPVDigest n w
  | (u, _) => u

private def gpvStripTags (st : GPVTaggedState n w lam M) : GPVBasicState n w lam M :=
  let (cache, signed) := st
  (cache.map fun e => (e.1, gpvStripTag e.2), signed)

private theorem gpvHandler3Tagged_map_strip (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)) :
    ((OracleComp.interpret (gpvHandler3Tagged D A) prog).run ([], [])).map
        (fun (a, st) => (a, gpvStripTags st)) =
      (OracleComp.interpret (gpvHopHandler (gpvSyndromeDist D A) (gpvCondPre D A)) prog).run
        ([], []) := by
  refine OracleComp.run_interpret_map_state (gpvHandler3Tagged D A)
    (gpvHopHandler (gpvSyndromeDist D A) (gpvCondPre D A)) gpvStripTags (fun q st => ?_) prog
    ([], [])
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [gpvHandler3Tagged, gpvHopHandler, gpvStripTags, gpvStripTag, PMF.map_bind,
      PMF.map_comp, Function.comp_def, List.map_cons]
  · cases hlook : cache.lookup x <;>
      simp [gpvHandler3Tagged, gpvHopHandler, gpvStripTags, gpvStripTag, memoize,
        List.lookup_map_snd, hlook, pmf_norm, PMF.map, Function.comp_def]

private def GPVTaggedInv (D : PMF (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (st : GPVTaggedState n w lam M) : Prop :=
  ∀ x u b, (x, (u, b)) ∈ st.1 → (b = false → x.1 ∈ st.2) ∧ u ∈ (gpvSyndromeDist D A).support

private theorem gpvTaggedInv_preserve (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (q : M ⊕ GPVQuery M lam) (st : GPVTaggedState n w lam M) (hst : GPVTaggedInv D A st)
    (a : ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
    (st' : GPVTaggedState n w lam M)
    (hmem : (a, st') ∈ (gpvHandler3Tagged D A q st).support) :
    GPVTaggedInv D A st' := by
  rcases q, st with ⟨msg | x, cache, signed⟩
  · supp_cases hmem [gpvHandler3Tagged] with ⟨r, u, hu, e, -, -, rfl⟩
    intro x' u' b' hmem'
    rcases List.mem_cons.mp hmem' with hhd | htl
    · obtain ⟨rfl, hpair⟩ := Prod.mk.inj hhd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨fun _ => List.mem_cons_self, hu⟩
    · exact ⟨fun hb => List.mem_cons_of_mem _ ((hst x' u' b' htl).1 hb), (hst x' u' b' htl).2⟩
  · simp only [gpvHandler3Tagged] at hmem
    cases hlook : cache.lookup x with
    | some v =>
      rw [hlook] at hmem
      have heq : (a, st') = (v.1, (cache, signed)) := by
        simpa [PMF.mem_support_pure_iff] using hmem
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact hst
    | none =>
      rw [hlook] at hmem
      supp_cases hmem with ⟨u, hu, rfl, rfl⟩
      intro x' u' b' hmem'
      rcases List.mem_cons.mp hmem' with hhd | htl
      · obtain ⟨rfl, hpair⟩ := Prod.mk.inj hhd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨fun h => Bool.noConfusion h, hu⟩
      · exact hst x' u' b' htl

private noncomputable def gpvExpandCache (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    List (GPVQuery M lam × (GPVDigest n w × Bool)) → PMF (GPVSisCache n m w lam M)
  | [] => PMF.pure []
  | (x, (u, false)) :: tl => (gpvExpandCache D A tl).map fun c' => (x, (u, none)) :: c'
  | (x, (u, true)) :: tl =>
    (gpvCondPre D A u).bind fun e =>
      (gpvExpandCache D A tl).map fun c' => (x, (u, some e)) :: c'

private theorem gpvExpandCache_lookup_eq_fst (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool)))
    {c' : GPVSisCache n m w lam M} (hc' : c' ∈ (gpvExpandCache D A cache).support)
    (x : GPVQuery M lam) :
    (c'.lookup x).map Prod.fst = (cache.lookup x).map Prod.fst := by
  induction cache generalizing c' with
  | nil =>
    have hnil : c' = [] := by simpa [gpvExpandCache] using hc'
    subst hnil
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u, b⟩
    cases b
    · supp_cases hc' [gpvExpandCache] with ⟨tl', htl', rfl⟩
      simp only [List.lookup_cons]
      cases (x == k) <;> [exact ih htl'; rfl]
    · supp_cases hc' [gpvExpandCache] with ⟨e, -, tl', htl', rfl⟩
      simp only [List.lookup_cons]
      cases (x == k) <;> [exact ih htl'; rfl]

private theorem gpvExpandCache_lookup_of_true (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (x : GPVQuery M lam)
    (u : GPVDigest n w) (hlook : cache.lookup x = some (u, true)) :
    (gpvExpandCache D A cache).map (fun c' => c'.lookup x) =
      (gpvCondPre D A u).map fun e => some (u, some e) := by
  induction cache with
  | nil => simp at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀, b₀⟩
    simp only [List.lookup_cons] at hlook
    cases hkx : (x == k)
    · rw [hkx] at hlook
      cases b₀ with
      | false =>
        simp only [gpvExpandCache, PMF.map_comp, Function.comp_def, List.lookup_cons, hkx]
        exact ih hlook
      | true =>
        simp only [gpvExpandCache, PMF.map_bind, PMF.map_comp, Function.comp_def, List.lookup_cons,
          hkx, ih hlook, PMF.bind_const]
    · rw [hkx] at hlook
      obtain ⟨hu, rfl⟩ := Prod.mk.inj (Option.some.inj hlook)
      subst hu
      simp only [gpvExpandCache, PMF.map_bind, PMF.map_comp, Function.comp_def, List.lookup_cons,
        hkx]
      rw [PMF.map]
      exact PMF.bind_congr_on_support _ _ _ fun e _ =>
        PMF.map_const (gpvExpandCache D A tl) (some (u₀, some e))

private theorem gpvJointDist_condPre_map {α : Type} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (f : GPVDigest n w × (Fin m → ℤ) → α) :
    ((gpvSyndromeDist D A).bind fun u => (gpvCondPre D A u).bind fun e => PMF.pure (f (u, e))) =
      D.bind (PMF.pure ∘ fun e => f (gpvSyndromeOf A e, e)) := by
  have h : (gpvSyndromeDist D A).bind (fun u => (gpvCondPre D A u).map (u, ·)) =
      gpvJointDist D A := PMF.bind_conditionalSnd (gpvJointDist D A)
  have hmap := congrArg (fun p : PMF (GPVDigest n w × (Fin m → ℤ)) => p.map f) h
  simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    hmap.trans (by simp [gpvJointDist, PMF.map, Function.comp_def])

private theorem gpvHandler3Tagged_step_sis_sign (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (msg : M)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M) :
    (gpvHandler3Tagged D A (.inl msg) (cache, signed)).bind
        (fun (a, st') => (gpvExpandCache D A st'.1).map (a, ·)) =
      (gpvExpandCache D A cache).bind (gpvSisHandler D A (.inl msg)) := by
  simp only [gpvHandler3Tagged, gpvSisHandler, gpvExpandCache, pmf_norm]
  pmf_hoist (gpvExpandCache D A cache)
  refine PMF.bind_congr_on_support _ _ _ fun c' _ =>
    PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  exact gpvJointDist_condPre_map D A fun pe =>
    ((r, pe.2), ((msg, r), (pe.1, none)) :: c')

private theorem gpvHandler3Tagged_step_sis_hash (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (x : GPVQuery M lam)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M) :
    (gpvHandler3Tagged D A (.inr x) (cache, signed)).bind
        (fun (a, st') => (gpvExpandCache D A st'.1).map (a, ·)) =
      (gpvExpandCache D A cache).bind (gpvSisHandler D A (.inr x)) := by
  cases hlook : cache.lookup x with
  | some v =>
    simp only [gpvHandler3Tagged, hlook, PMF.pure_bind, PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc' := gpvExpandCache_lookup_eq_fst D A cache hc' x
    rw [hlook] at hlc'
    cases hopt : c'.lookup x with
    | none => simp [hopt] at hlc'
    | some w' =>
      simp only [hopt, Option.map_some, Option.some.injEq] at hlc'
      simp [gpvSisHandler, hopt, hlc']
  | none =>
    simp only [gpvHandler3Tagged, hlook, gpvExpandCache, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    pmf_hoist (gpvExpandCache D A cache)
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc' := gpvExpandCache_lookup_eq_fst D A cache hc' x
    rw [hlook] at hlc'
    have hnone : c'.lookup x = none := Option.map_eq_none_iff.mp hlc'
    simp only [gpvSisHandler, hnone]
    exact gpvJointDist_condPre_map D A fun pe =>
      (pe.1, (x, (pe.1, some pe.2)) :: c')

private theorem gpvHandler3Tagged_simulates_sis (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)) :
    ((OracleComp.interpret (gpvHandler3Tagged D A) prog).run ([], [])).bind
        (fun (a, st') => (gpvExpandCache D A st'.1).map (a, ·)) =
      (OracleComp.interpret (gpvSisHandler D A) prog).run [] := by
  have hsim := OracleComp.run_interpret_simulation
    (gpvHandler3Tagged D A) (gpvSisHandler D A)
    (fun st : GPVTaggedState n w lam M => gpvExpandCache D A st.1)
    (fun q st => by
      rcases q, st with ⟨msg | x, cache, signed⟩
      · exact gpvHandler3Tagged_step_sis_sign D A msg cache signed
      · exact gpvHandler3Tagged_step_sis_hash D A x cache signed)
    prog ([], [])
  simpa [gpvExpandCache] using hsim

private theorem gpvHop34_pointwise_none (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (msg : M) (r : GPVSalt lam) (eStar : Fin m → ℤ)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M)
    (hlook : cache.lookup (msg, r) = none) :
    gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true ≤
      ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  have hlook' : (gpvStripTags (cache, signed)).1.lookup (msg, r) = none := by
    simp [gpvStripTags, gpvStripTag, List.lookup_map_snd, hlook]
  rw [gpvVerifyPost, ROMSignature.run_oracle_of_lookup_eq_none hlook']
  have hcard : ((2 : ℝ≥0∞) ^ (w * n))⁻¹ = (Fintype.card (GPVDigest n w) : ℝ≥0∞)⁻¹ := by
    simp [GPVDigest, ← pow_mul]
  rw [hcard]
  simpa only [gpvStripTags, PMF.map_bind, PMF.pure_map] using
    PMF.uniformOfFintype_bind_pure_apply_true_le (E := fun u : GPVDigest n w =>
      decide (gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound) &&
        !signed.contains msg) fun u₁ hu₁ u₂ hu₂ => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu₁ hu₂
          obtain ⟨⟨hu₁, -⟩, -⟩ := hu₁
          obtain ⟨⟨hu₂, -⟩, -⟩ := hu₂
          exact hu₁.symm.trans hu₂

private theorem gpvHop34_valid_sol_sum_le (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u ∈ (gpvSyndromeDist D A).support, ∀ e, gpvCondPre D A u e ≤ p_max)
    {u : GPVDigest n w} (hu_supp : u ∈ (gpvSyndromeDist D A).support) {eStar : Fin m → ℤ}
    (hvalid : gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound) :
    1 ≤ ((gpvCondPre D A u).map fun e' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (eStar - e'))) true + p_max := by
  have hsol : ∀ e' ∈ (gpvCondPre D A u).support, e' ≠ eStar →
      SIS.IsSolution Aᵀ (2 * bound) (eStar - e') := by
    intro e' he' hne
    obtain ⟨hsyn', hD'⟩ := gpvMem_support_condPre hu_supp he'
    refine ⟨sub_ne_zero.mpr hne.symm, fun i => ?_, ?_⟩
    · have h1 := hvalid.2 i
      have h2 := hD e' hD' i
      dsimp only [Pi.sub_apply]
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Int.natAbs_sub_le (eStar i) (e' i)).trans (by omega)
    · unfold InKernelLattice
      have hcast : (Int.cast ∘ (eStar - e') : Fin m → ZMod (2 ^ w)) =
          castVector w eStar - castVector w e' := funext fun i => by simp [castVector]
      rw [hcast, Matrix.mulVec_sub, ← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose,
        Matrix.transpose_transpose]
      change gpvSyndromeOf A eStar - gpvSyndromeOf A e' = 0
      rw [hvalid.1, hsyn', sub_self]
  have hsplit := PMF.map_true_le_add (gpvCondPre D A u) (E := Function.const _ true)
    (A := fun e' => decide (SIS.IsSolution Aᵀ (2 * bound) (eStar - e')))
    (B := fun e' => decide (e' = eStar)) fun e' he' _ => by
      by_cases h : e' = eStar <;> simp [h, hsol e' he']
  rw [PMF.map_const, PMF.pure_apply_self, PMF.map_decide_eq_apply_true] at hsplit
  exact hsplit.trans (add_le_add le_rfl (hpmax u hu_supp eStar))

private theorem gpvHop34_pointwise_some (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u ∈ (gpvSyndromeDist D A).support, ∀ e, gpvCondPre D A u e ≤ p_max)
    (msg : M) (r : GPVSalt lam) (eStar : Fin m → ℤ)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M)
    (hinv : GPVTaggedInv D A (cache, signed)) (hfresh : signed.contains msg = false)
    (u : GPVDigest n w) (b : Bool) (hlook : cache.lookup (msg, r) = some (u, b)) :
    gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true ≤
      ((gpvExpandCache D A cache).map fun cache' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract cache' (msg, (r, eStar))))) true +
      p_max := by
  have hnotmem : msg ∉ signed := by simpa [List.contains_eq_mem] using hfresh
  have hmem_cache : ((msg, r), (u, b)) ∈ cache := List.mem_of_lookup_eq_some hlook
  cases b with
  | false => exact absurd ((hinv (msg, r) u false hmem_cache).1 rfl) hnotmem
  | true =>
  have hu_supp : u ∈ (gpvSyndromeDist D A).support := (hinv (msg, r) u true hmem_cache).2
  have hlook' : (gpvStripTags (cache, signed)).1.lookup (msg, r) = some u := by
    simp [gpvStripTags, gpvStripTag, List.lookup_map_snd, hlook]
  have hverify : gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true =
      if gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound then 1 else 0 := by
    rw [gpvVerifyPost, ROMSignature.run_oracle_of_lookup_eq_some hlook']
    by_cases hvalid : gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound <;>
      simp [gpvStripTags, hvalid, hnotmem]
  rw [hverify]
  split_ifs with hvalid
  · have hmap : ((gpvExpandCache D A cache).map fun cache' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract cache' (msg, (r, eStar))))) =
      (gpvCondPre D A u).map fun e' => decide (SIS.IsSolution Aᵀ (2 * bound) (eStar - e')) := by
      change (gpvExpandCache D A cache).map
        ((fun opt : Option (GPVDigest n w × Option (Fin m → ℤ)) =>
          decide (SIS.IsSolution Aᵀ (2 * bound)
            (match opt with | some (_, some e') => eStar - e' | _ => 0))) ∘
          (fun c' => c'.lookup (msg, r))) = _
      rw [← PMF.map_comp, gpvExpandCache_lookup_of_true D A cache (msg, r) u hlook, PMF.map_comp]
      rfl
    rw [hmap]
    exact gpvHop34_valid_sol_sum_le D hD A hpmax hu_supp hvalid
  · exact bot_le

private theorem gpvHop34_pointwise_le (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u ∈ (gpvSyndromeDist D A).support, ∀ e, gpvCondPre D A u e ≤ p_max)
    (msig : M × GPVSig m lam) (st : GPVTaggedState n w lam M) (hinv : GPVTaggedInv D A st) :
    gpvVerifyPost A bound (msig, gpvStripTags st) true ≤
      ((gpvExpandCache D A st.1).map fun cache' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract cache' msig))) true +
      max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  rcases msig with ⟨msg, r, eStar⟩
  rcases st with ⟨cache, signed⟩
  cases hfresh : signed.contains msg with
  | true =>
    have hmem : msg ∈ signed := List.contains_iff_mem.mp hfresh
    have hzero :
        gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true = 0 := by
      simp [gpvVerifyPost, gpvStripTags, hmem]
    rw [hzero]
    exact bot_le
  | false =>
    cases hlook : cache.lookup (msg, r) with
    | none =>
      exact (gpvHop34_pointwise_none A msg r eStar cache signed hlook).trans
        ((le_max_right _ _).trans le_add_self)
    | some v =>
      exact (gpvHop34_pointwise_some D hD A hpmax msg r eStar cache signed hinv hfresh v.1 v.2
        hlook).trans (add_le_add le_rfl (le_max_left _ _))

private theorem gpvHop34_succ_le (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u ∈ (gpvSyndromeDist D A).support, ∀ e, gpvCondPre D A u e ≤ p_max)
    (prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)) :
    (((OracleComp.interpret (gpvHopHandler (gpvSyndromeDist D A) (gpvCondPre D A)) prog).run
        ([], [])).bind (gpvVerifyPost A bound)) true ≤
      (((OracleComp.interpret (gpvSisHandler D A) prog).run []).map fun (sig, cache) =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract cache sig))) true +
      max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  rw [← gpvHandler3Tagged_map_strip D A prog, PMF.bind_map,
    ← gpvHandler3Tagged_simulates_sis D A prog, PMF.map_bind]
  exact PMF.bind_apply_le_add_const_on_support _ true fun ⟨msig, st⟩ hmem => by
    have hinv : GPVTaggedInv D A st :=
      OracleComp.run_interpret_invariant (gpvHandler3Tagged D A) (GPVTaggedInv D A)
        (gpvTaggedInv_preserve D A) prog ([], []) (fun _ _ _ h => absurd h List.not_mem_nil)
        msig st hmem
    simpa [PMF.map_comp, Function.comp_def] using
      gpvHop34_pointwise_le D hD A hpmax msig st hinv

private theorem gpvPerKey_succ_le (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (GPVQuery M lam) (GPVDigest n w))
    {q_s q_h : ℕ} (hcall : forger.CallBounded q_s q_h)
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {tr : Trapdoor}
    {ε_pre ε_syn p_max : ℝ≥0∞}
    (hpre : ∀ u ∈ (gpvSyndromeDist D A).support,
      CloseTo (ProbComp.eval (T.samplePre tr u)) (gpvCondPre D A u) ε_pre)
    (hsyn : CloseTo (PMF.uniformOfFintype (GPVDigest n w)) (gpvSyndromeDist D A) ε_syn)
    (hpmax : ∀ u ∈ (gpvSyndromeDist D A).support, ∀ e, gpvCondPre D A u e ≤ p_max)
    (c : forger.Coins) :
    (((OracleComp.interpret (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr)
        (forger.forge A c)).run ([], [])).bind (gpvVerifyPost A bound)) true ≤
      (((OracleComp.interpret (gpvSisHandler D A) (forger.forge A c)).run []).map
        fun (sig, cache) => decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract cache sig)))
          true +
      ((q_s : ℝ≥0∞) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn +
        (q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ +
        max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹) := by
  have hrun : CloseTo
      ((OracleComp.interpret (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr)
        (forger.forge A c)).run ([], []))
      ((OracleComp.interpret (gpvHopHandler (gpvSyndromeDist D A) (gpvCondPre D A))
        (forger.forge A c)).run ([], []))
      ((q_s : ℝ≥0∞) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn +
        (q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹) := by
    game_trans using
      [gpvHop01_closeTo T tr (hcall A c).1 (hcall A c).2,
       gpvHop12_closeTo D
         (fun u => (ProbComp.eval (T.samplePre tr u)).map fun e => (gpvClampVec bound e).val)
         hsyn (hcall.isQueryBounded A c),
       gpvHop23_closeTo T D hD hpre (hcall A c).1]
  have h03 := (hrun.bind_left (gpvVerifyPost A bound)) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h03
  exact (h03.trans (add_le_add (gpvHop34_succ_le D hD A hpmax (forger.forge A c)) le_rfl)).trans_eq
    (by ac_rfl)

end GameHops

/-! ### Main EUF-CMA → SIS reduction theorems -/

/-- Concrete EUF-CMA reduction under `T.trapGen`: any `(q_s, q_h)`-call-bounded ROM forger against
`gpvSigSchemeIdeal T M lam bound` yields an explicit trapdoor-free SIS solver
`gpvSisSolver D forger` whose success probability on `Aᵀ` (`A ← T.trapGen`) is within
`q_s * ε_pre + (q_s + q_h) * ε_syn + q_s * (q_s + q_h) / 2 ^ lam + max p_max (2 ^ (w * n))⁻¹`
of the forger's EUF-CMA success probability. -/
private theorem gpv_euf_cma_to_sis_under_trapGen {n m w lam bound q_s q_h : ℕ}
    {Trapdoor M : Type} [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h)
    {ε_pre ε_syn p_max : ℝ≥0}
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u ∈ (gpvSyndromeDist D keys.1).support,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support, ∀ e, gpvCondPre D keys.1 u e ≤ p_max) :
    (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound) forger) true ≤
      (gpvSisProbUnder T bound D forger : ℝ≥0∞) +
        (q_s : ℝ≥0∞) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn +
        ((q_s * (q_s + q_h) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ lam)⁻¹ +
        max (p_max : ℝ≥0∞) ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  simp only [gpvSisProbUnder, Game.coe_succProbability_ennreal, ROMSignature.eufCmaGame,
    gpvSisSolver, Matrix.transpose_transpose, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, add_assoc]
  rw [show (gpvSigSchemeIdeal T M lam bound).keyGen = ProbComp.eval T.trapGen from rfl]
  refine PMF.bind_apply_le_add_const_on_support _ true fun keys hkeys => ?_
  refine PMF.bind_apply_le_add_const_on_support _ true fun c _ => ?_
  have hL :
      (((OracleComp.interpret (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) keys.2)
          (forger.forge keys.1 c)).run ([], [])).bind fun ⟨⟨msg, sig⟩, cache, signed⟩ =>
        ((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
          ((gpvSigSchemeIdeal T M lam bound).verify keys.1 msg sig)).run cache).bind
            fun verified =>
          PMF.pure (verified.1 && !signed.contains msg)) =
      ((OracleComp.interpret (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) keys.2)
          (forger.forge keys.1 c)).run ([], [])).bind (gpvVerifyPost keys.1 bound) :=
    PMF.bind_congr_on_support _ _ _ fun ⟨⟨msg, sig⟩, cache, signed⟩ _ => by
      simp [gpvVerifyPost, gpvSigSchemeIdeal, PMF.map, Function.comp_def]
  rw [hL]
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, add_assoc] using
    gpvPerKey_succ_le T D hD forger hcall (hpre keys hkeys) (hsyn keys hkeys) (hpmax keys hkeys) c

/-- Idealized noncomputable `PMF` / `OracleComp` EUF-CMA reduction against uniform SIS matrices
`A_sis ∈ ℤ_{2^w}^{n × m}` (customary attribution to [GentryPeikertVaikuntanathan2008]; machine-level
PPT realization and word-level security remain open under `#6861`, `#1213`, and `#640`): adding
statistical distance `ε_keyGen` between `T.trapGen.fst` and uniform yields a concrete EUF-CMA
bound in terms of `gpvSisProb` (every winning `z` satisfies `SIS.IsSolution A_sis (2 * bound) z`,
and its Euclidean norm bound `≤ 2 * (√m * bound)` follows from
`Cslib.Crypto.SIS.IsSolution.isEll2Solution`; the non-trivial SIS regime requires
`2 * bound < 2 ^ w`). Does not require `T.SamplesShortPreimages bound` (it holds even for
untrimmed or statistically short trapdoors, unlike `gpvSigSchemeIdeal_correct`).
Note that trapdoors with a small bad-key tail `δ` wrapped into a fallback scheme `T_wrapped` absorb
`δ` into `ε_keyGen` for `T_wrapped` while preserving worst-case
`keys ∈ (ProbComp.eval T_wrapped.trapGen).support` bounds on `hpre`, `hsyn`, and `hpmax` (whereas
bridging an unwrapped `T_raw` to `T_wrapped` incurs an extra `δ` on the EUF-CMA side, `2δ` total).
Also note the additive `max p_max ((2 : ℝ≥0) ^ (w * n))⁻¹` bound targets negligible `p_max`
(as opposed to the tighter `(1 - p_max)` factor for constant `p_max`). -/
theorem gpv_ideal_euf_cma_to_sis {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type}
    [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h)
    {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u ∈ (gpvSyndromeDist D keys.1).support,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support, ∀ e, gpvCondPre D keys.1 u e ≤ p_max) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound) forger) ≤
      gpvSisProb bound D forger + ε_keyGen +
        (q_s : ℝ≥0) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
        ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam +
        max p_max ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  have hkey_le : (gpvSisProbUnder T bound D forger : ℝ≥0∞) ≤
      (gpvSisProb bound D forger : ℝ≥0∞) + ε_keyGen := by
    unfold gpvSisProbUnder gpvSisProb
    rw [Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
    let test (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : PMF Bool :=
      (gpvSisSolver D forger Aᵀ).bind fun z => PMF.pure (decide (SIS.IsSolution Aᵀ (2 * bound) z))
    have htr : (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map
        Matrix.transpose = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod (2 ^ w))) :=
      PMF.uniformOfFintype_map_equiv
        ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
    have hR : ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind test) true =
        ((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod (2 ^ w)))).bind fun A_sis =>
          (gpvSisSolver D forger A_sis).bind fun z =>
            PMF.pure (decide (SIS.IsSolution A_sis (2 * bound) z))) true := by
      rw [← htr, PMF.bind_map]
      rfl
    simpa only [PMF.toOuterMeasure_apply_singleton, test, PMF.bind_map, Function.comp_def, hR,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using (hkey.bind_left test) {true}
  rw [← ENNReal.coe_le_coe]
  simp only [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_max, div_eq_mul_inv,
    ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ^ lam ≠ 0),
    ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ^ (w * n) ≠ 0), ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  exact (gpv_euf_cma_to_sis_under_trapGen T D hD forger hcall hpre hsyn hpmax).trans
    (by gcongr)

end Cslib.Crypto.GPVSignature
