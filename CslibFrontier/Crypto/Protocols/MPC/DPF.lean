/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Protocols.MPC.DPF.Tree
public import CslibFrontier.Crypto.Protocols.MPC.DPF.Word
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Two-party distributed point functions and GGM-tree steps

Intermediate formalization of two-party additive distributed point functions (DPFs), the
induced two-server `Cslib.Crypto.Protocols.PIR.Scheme` bridge, and asymptotic uniform
strict-PPT key-indistinguishability steps (`#5293`), with Boyle–Gilboa–Ishai (EUROCRYPT 2015 /
CCS 2016) and [Chor, Goldreich, Kushilevitz and Sudan][ChorGoldreichKushilevitzSudan1998] as
background context:

* `CslibFrontier.Crypto.Protocols.MPC.DPF.Tree`: `pointFn`, `TwoPartyDPF`,
  `TwoPartyDPF.toPIRScheme`, `tableDPF`, BGI GGM-tree `treeDPF` correctness, `dpfHopEquiv`, and
  wire encodings (`prgOutEquiv`, `wordPRG`, `encodeDPFCW`, `encodeDPFTreeKey`, `convBit0`).
* `CslibFrontier.Crypto.Protocols.MPC.DPF.Word`: word-level programs (`dpfGenPairWord`,
  `dpfEvalWord`, `treeDPFKeyWord`, `treeDPFPirZMod2KeyWord`, `treeDPFWordReduction`,
  `treeDPFSampledKeyWord`), strict-PPT certificates, and typed equivalences.
* This module: concrete `n`-hop hybrid PRG privacy (`treeDPFReduction`, `treeDPF_privacy_le`,
  `treeDPF_privacy_eq`) and
  asymptotic uniform strict-PPT key/PIR privacy steps (`treeDPF_word_gap`,
  `treeDPF_sampled_word_advantage_eq`, `treeDPF_word_indistinguishable`,
  `treeDPF_pir_word_indistinguishable`, `treeDPF_word_indistinguishable_of_sampler`).

## Scope

Intermediate building block (`#5293`), not a source-indexed formalization of full BGI or CGKS
theorems; no `CslibFrontierResults/` entries are claimed. Information-theoretic `tableDPF_*`
bounds (`CslibFrontier.Crypto.Protocols.MPC.DPF.Tree`) and the approximate hybrid bound
`treeDPF_privacy_le` hold for arbitrary finite additive groups `Out` and unrestricted `PMF`
distinguishers, with `treeDPF_privacy_le` adding the statistical distance between
`(PMF.uniformOfFintype (BitString κ)).map convert` and `PMF.uniformOfFintype Out`. The exact
identity `treeDPF_privacy_eq` additionally requires
`hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out`, which is
satisfiable if and only if `Fintype.card Out ∣ 2 ^ κ` (by
`Cslib.Probability.PMF.exists_map_uniformOfFintype_eq_iff` and `Cslib.BitString.card`) and
is vacuous whenever `¬ Fintype.card Out ∣ 2 ^ κ` (for example, `Out = ZMod 7`). Asymptotic
strict-PPT steps cover deterministic polytime target families (`treeDPF_word_indistinguishable`)
and strict-PPT sampled targets with auxiliary output
(`treeDPF_word_indistinguishable_of_sampler`) for `Out = BitString κ`, and deterministic polytime
target families `α` with fixed payload `β = 1` at shifted seed length `κ + 1` for two-server
`ZMod 2` PIR queries (`treeDPF_pir_word_indistinguishable`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.treeDPFSimKey`, `Cslib.Crypto.Protocols.MPC.treeDPFReduction`

## Main results

* `Cslib.Crypto.Protocols.MPC.treeDPF_privacy_le`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_privacy_eq`
* `Cslib.Crypto.Protocols.MPC.treeDPF_word_gap`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_sampled_word_advantage_eq`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_pir_word_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_indistinguishable_of_sampler`

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], J. ACM 45(6), 1998 (background context).
* E. Boyle, N. Gilboa, and Y. Ishai, *Function Secret Sharing*, EUROCRYPT 2015, and
  *Function Secret Sharing: Improvements and Extensions*, ACM CCS 2016 (background context).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-- Input-independent simulator key sampling a uniform root seed, uniform per-level correction
words, and a uniform final output correction word. -/
noncomputable def treeDPFSimKey (κ n : ℕ) (Out : Type) [Fintype Out] [Nonempty Out] :
    ProbComp (DPFTreeKey κ n Out) := do
  let initSeed ← ProbComp.uniform (BitString κ)
  let cws ← ProbComp.uniform (Fin n → DPFCW κ)
  let cwOut ← ProbComp.uniform Out
  pure { initSeed, cws, cwOut }

private theorem eval_treeDPFSimKey (κ n : ℕ) (Out : Type) [Fintype Out] [Nonempty Out] :
    ProbComp.eval (treeDPFSimKey κ n Out) = PMF.uniformOfFintype (DPFTreeKey κ n Out) := by
  simp only [treeDPFSimKey, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (dpfTreeKeyEquivProd κ n Out).symm

section TreePrivacyHelpers

variable {κ : ℕ} {Out : Type} [AddCommGroup Out]
variable (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
variable (convert : BitString κ → Out)

private def dpfGenTailParty {n : ℕ} (b : Bool) (stB stOther : DPFNode κ) (α : Fin n → Bool)
    (β : Out) : (Fin n → DPFCW κ) × Out :=
  if b then dpfGenTail prg convert stOther stB α β else dpfGenTail prg convert stB stOther α β

private theorem dpfGenTailParty_succ {n : ℕ} (b : Bool) (stB stOther : DPFNode κ)
    (α : Fin (n + 1) → Bool) (β : Out) :
    dpfGenTailParty prg convert b stB stOther α β =
      let cw := dpfCWFromOut prg stB.seed (prg stOther.seed) (α 0)
      let (cws, cwOut) := dpfGenTailParty prg convert b
        (dpfStep prg stB cw (α 0)) (dpfStep prg stOther cw (α 0)) (Fin.tail α) β
      (Fin.cons cw cws, cwOut) := by
  cases b
  · rfl
  · dsimp only [dpfGenTailParty, dpfGenTail, ↓reduceIte]
    rw [dpfGenCW_comm prg stOther.seed stB.seed (α 0)]
    rfl

private def dpfCWOutEquiv (b : Bool) (stB : DPFNode κ) (β : Out) : Out ≃ Out :=
  match b, stB.ctrl with
  | false, false => (Equiv.addLeft (β - convert stB.seed)).trans (Equiv.neg Out)
  | false, true => Equiv.addLeft (β - convert stB.seed)
  | true, false => (Equiv.subLeft β).trans (Equiv.addRight (convert stB.seed))
  | true, true =>
      ((Equiv.subLeft β).trans (Equiv.addRight (convert stB.seed))).trans (Equiv.neg Out)

private theorem dpfGenTailParty_zero_snd (b : Bool) (stB : DPFNode κ) (β : Out)
    (sOther : BitString κ) :
    (dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩
      (Fin.elim0 : Fin 0 → Bool) β).snd =
      dpfCWOutEquiv convert b stB β (convert sOther) := by
  rcases stB with ⟨_, ctrlB⟩
  cases b <;> cases ctrlB <;> rfl

private noncomputable def hybridTailDist :
    {n : ℕ} → ℕ → Bool → DPFNode κ → (Fin n → Bool) → Out → PMF ((Fin n → DPFCW κ) × Out)
  | _, 0, b, stB, α, β =>
    (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
      dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β
  | 0, _ + 1, b, stB, α, β =>
    (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
      dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β
  | _ + 1, j + 1, b, stB, α, β =>
    (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
      (hybridTailDist j b (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β).map fun tail =>
        (Fin.cons cw₀ tail.fst, tail.snd)

private noncomputable def hybridKeyDist {n : ℕ} (j : ℕ) (b : Bool) (α : Fin n → Bool)
    (β : Out) : PMF (DPFTreeKey κ n Out) :=
  (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
    (hybridTailDist prg convert j b ⟨sB, b⟩ α β).map fun tail =>
      ({ initSeed := sB, cws := tail.fst, cwOut := tail.snd } : DPFTreeKey κ n Out)

private theorem hybridTailDist_zero_eq_real {n : ℕ} (b : Bool) (α : Fin n → Bool) (β : Out) :
    hybridKeyDist prg convert 0 b α β = ProbComp.eval (treeDPFKeyProg prg convert b α β) := by
  rw [hybridKeyDist, eval_treeDPFKeyProg]
  simp only [hybridTailDist, PMF.map_comp, treeDPF, treeDPFGenOfSeeds, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  cases b
  · rfl
  · exact PMF.bind_comm _ _ _

private theorem dist_hybridTailDist_self_le [Fintype Out] [Nonempty Out] :
    ∀ {n : ℕ} (b : Bool) (stB : DPFNode κ) (α : Fin n → Bool) (β : Out),
      dist (hybridTailDist prg convert n b stB α β)
        (PMF.uniformOfFintype ((Fin n → DPFCW κ) × Out)) ≤
        dist ((PMF.uniformOfFintype (BitString κ)).map convert) (PMF.uniformOfFintype Out)
  | 0, b, stB, α, β => by
    let e : Out ≃ (Fin 0 → DPFCW κ) × Out :=
      (dpfCWOutEquiv convert b stB β).trans (Equiv.uniqueProd Out (Fin 0 → DPFCW κ)).symm
    have hlhs : hybridTailDist prg convert 0 b stB α β =
        ((PMF.uniformOfFintype (BitString κ)).map convert).map e := by
      rw [Subsingleton.elim α Fin.elim0, hybridTailDist, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun s => Prod.ext (Subsingleton.elim _ _) ?_)
      exact dpfGenTailParty_zero_snd prg convert b stB β s
    rw [hlhs, ← PMF.uniformOfFintype_map_equiv e]
    exact Probability.PMF.dist_map_le _ _ e
  | m + 1, b, stB, α, β => by
    have hunif : PMF.uniformOfFintype ((Fin (m + 1) → DPFCW κ) × Out) =
        (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
          (PMF.uniformOfFintype ((Fin m → DPFCW κ) × Out)).map fun tail =>
            (Fin.cons cw₀ tail.fst, tail.snd) := by
      symm
      relabel_uniform ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (m + 1) => DPFCW κ)) (Equiv.refl _)))
    rw [hybridTailDist, hunif]
    refine Probability.PMF.dist_bind_right_le_of_le _ _ _ fun cw₀ _ => ?_
    exact (Probability.PMF.dist_map_le _ _ _).trans
      (dist_hybridTailDist_self_le b (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β)

private theorem dist_hybridKeyDist_n_sim_le {n : ℕ} [Fintype Out] [Nonempty Out]
    (b : Bool) (α : Fin n → Bool) (β : Out) :
    dist (hybridKeyDist prg convert n b α β) (ProbComp.eval (treeDPFSimKey κ n Out)) ≤
      dist ((PMF.uniformOfFintype (BitString κ)).map convert) (PMF.uniformOfFintype Out) := by
  have hsim : ProbComp.eval (treeDPFSimKey κ n Out) =
      (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        (PMF.uniformOfFintype ((Fin n → DPFCW κ) × Out)).map fun tail =>
          ({ initSeed := sB, cws := tail.fst, cwOut := tail.snd } : DPFTreeKey κ n Out) := by
    rw [eval_treeDPFSimKey]
    symm
    relabel_uniform (dpfTreeKeyEquivProd κ n Out).symm
  rw [hybridKeyDist, hsim]
  refine Probability.PMF.dist_bind_right_le_of_le _ _ _ fun sB _ => ?_
  exact (Probability.PMF.dist_map_le _ _ _).trans
    (dist_hybridTailDist_self_le prg convert b ⟨sB, b⟩ α β)

private theorem hybridTailDist_n_eq_sim {n : ℕ} [Fintype Out] [Nonempty Out]
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out) :
    hybridKeyDist prg convert n b α β = ProbComp.eval (treeDPFSimKey κ n Out) := by
  have hle := dist_hybridKeyDist_n_sim_le prg convert b α β
  rw [hconv, dist_self] at hle
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

private theorem eval_stepAdv_real_and_ideal (b : Bool) :
    ∀ {n : ℕ} (ω : Fin n) (stB : DPFNode κ) (α : Fin n → Bool) (β : Out)
      (D : ((Fin n → DPFCW κ) × Out) → PMF Bool),
      prg.realExperiment (treeDPFStepAdv b prg convert ω stB α β D) =
        (hybridTailDist prg convert ω.val b stB α β).bind D ∧
      PRG.Generator.idealExperiment (treeDPFStepAdv b prg convert ω stB α β D) =
        (hybridTailDist prg convert (ω.val + 1) b stB α β).bind D
  | 0, ω, _, _, _, _ => Fin.elim0 ω
  | _ + 1, ω, stB, α, β, D => by
    rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
    · constructor
      · simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map,
          treeDPFStepAdv, Fin.cases_zero, Fin.val_zero, hybridTailDist]
        peel_binds sOther
        dsimp only [Function.comp_def]
        rw [dpfGenTailParty_succ]
        rfl
      · simp only [PRG.Generator.idealExperiment, treeDPFStepAdv, Fin.cases_zero, Fin.val_zero,
          hybridTailDist]
        relabel_uniform (dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm with p
        obtain ⟨hcw, hnode⟩ := dpfHopEquiv_symm_spec prg stB (α 0) p.1 p.2
        rw [hcw, hnode]
        rfl
    · have ih (cw₀ : DPFCW κ) := eval_stepAdv_real_and_ideal b ω'
        (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β
        (fun tail => D (Fin.cons cw₀ tail.fst, tail.snd))
      constructor <;>
      · simp only [PRG.Generator.realExperiment, PRG.Generator.idealExperiment, treeDPFStepAdv,
          Fin.cases_succ, Fin.val_succ, hybridTailDist]
        peel_binds cw₀
        rw [PMF.bind_map]
        first | exact (ih cw₀).1 | exact (ih cw₀).2

end TreePrivacyHelpers

/-- Hybrid PRG reduction adversary for BGI's depth-`n` GGM-tree DPF when `NeZero n`: samples
a random root seed `sB` and uniform level index `ω : Fin n`, runs `treeDPFStepAdv` on the PRG
challenge `prgOut`, and evaluates distinguisher `D` on the resulting key. -/
noncomputable def treeDPFReduction {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    (b : Bool)
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    PRG.Adversary ((BitString κ × Bool) × (BitString κ × Bool)) :=
  fun prgOut =>
    (PMF.uniformOfFintype (Fin n)).bind fun ω =>
      (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        treeDPFStepAdv b prg convert ω ⟨sB, b⟩ α β
          (fun tail => D { initSeed := sB, cws := tail.fst, cwOut := tail.snd }) prgOut

private theorem treeDPF_privacy_hybrid_gap {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (b : Bool) (α : Fin n → Bool) (β : Out) (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.succProbability ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D) : ℝ) -
        Game.succProbability ((hybridKeyDist prg convert n b α β).bind D) =
      n * ((Game.succProbability (prg.realExperiment (treeDPFReduction b prg convert α β D)) : ℝ) -
        Game.succProbability
          (PRG.Generator.idealExperiment (treeDPFReduction b prg convert α β D))) := by
  let games : ℕ → Game := fun j => (hybridKeyDist prg convert j b α β).bind D
  have havg := Game.succProbability_hybrid_average games n n le_rfl
  have hred (μ : PMF _) (idx : Fin n → ℕ)
      (hstep : ∀ ω sB,
        μ.bind (treeDPFStepAdv b prg convert ω ⟨sB, b⟩ α β
          (fun tail => D { initSeed := sB, cws := tail.1, cwOut := tail.2 })) =
        (hybridTailDist prg convert (idx ω) b ⟨sB, b⟩ α β).bind
          (fun tail => D { initSeed := sB, cws := tail.1, cwOut := tail.2 })) :
      μ.bind (treeDPFReduction b prg convert α β D) =
        (PMF.uniformOfFintype (Fin n)).bind fun ω =>
          if ω.val < n then games (idx ω) else PMF.pure false := by
    unfold treeDPFReduction
    peel_binds ω
    simp only [ω.isLt, ↓reduceIte, games, hybridKeyDist]
    peel_binds sB
    rw [PMF.bind_map]
    exact hstep ω sB
  rw [← hred prg.outputDist (fun ω => ω.val) (fun ω sB =>
        (eval_stepAdv_real_and_ideal prg convert b ω ⟨sB, b⟩ α β _).1),
      ← hred (PMF.uniformOfFintype _) (fun ω => ω.val + 1) (fun ω sB =>
        (eval_stepAdv_real_and_ideal prg convert b ω ⟨sB, b⟩ α β _).2)] at havg
  simpa only [games, hybridTailDist_zero_eq_real, PRG.Generator.realExperiment,
      PRG.Generator.idealExperiment] using havg

private theorem treeDPF_privacy_gap {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out) (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.succProbability ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D) : ℝ) -
        Game.succProbability ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) =
      n * ((Game.succProbability (prg.realExperiment (treeDPFReduction b prg convert α β D)) : ℝ) -
        Game.succProbability
          (PRG.Generator.idealExperiment (treeDPFReduction b prg convert α β D))) := by
  simpa only [hybridTailDist_n_eq_sim prg convert hconv] using
    treeDPF_privacy_hybrid_gap prg convert b α β D

/-- **Concrete hybrid privacy bound for BGI's GGM-tree DPF (`[NeZero n]`) over arbitrary finite
additive groups `Out`**: intermediate concrete step (`#5293`) showing that for any
`convert : BitString κ → Out`, the distinguishing advantage between party `b`'s real key and
`treeDPFSimKey` is at most `n * prg.advantage (treeDPFReduction ...)` plus the statistical
distance `dist ((PMF.uniformOfFintype (BitString κ)).map convert) (PMF.uniformOfFintype Out)`
incurred by converting a uniform `κ`-bit seed to `Out`. When `hconv` holds (possible iff
`Fintype.card Out ∣ 2 ^ κ`, by `Cslib.Probability.PMF.exists_map_uniformOfFintype_eq_iff` and
`Cslib.BitString.card`), this distance vanishes and `treeDPF_privacy_eq` sharpens the bound to an
equality. -/
theorem treeDPF_privacy_le {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (b : Bool) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
      ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) ≤
      n * prg.advantage (treeDPFReduction b prg convert α β D) +
        dist ((PMF.uniformOfFintype (BitString κ)).map convert) (PMF.uniformOfFintype Out) := by
  have htri :
      (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
          ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) ≤
        (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
            ((hybridKeyDist prg convert n b α β).bind D) : ℝ) +
          (Game.advantage ((hybridKeyDist prg convert n b α β).bind D)
            ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) := by
    exact_mod_cast Game.advantage_triangle
      ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
      ((hybridKeyDist prg convert n b α β).bind D)
      ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D)
  have h1 : (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
        ((hybridKeyDist prg convert n b α β).bind D) : ℝ) =
      n * prg.advantage (treeDPFReduction b prg convert α β D) := by
    rw [PRG.Generator.advantage_eq_game, Game.coe_advantage, Game.coe_advantage,
      treeDPF_privacy_hybrid_gap prg convert b α β D, abs_mul, Nat.abs_cast]
  have h2 : (Game.advantage ((hybridKeyDist prg convert n b α β).bind D)
        ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) ≤
      dist ((PMF.uniformOfFintype (BitString κ)).map convert) (PMF.uniformOfFintype Out) := by
    rw [Game.advantage_eq_nnDist, coe_nnDist]
    exact (Probability.PMF.dist_bind_le _ _ D).trans
      (dist_hybridKeyDist_n_sim_le prg convert b α β)
  linarith

/-- **Concrete hybrid privacy identity for BGI's GGM-tree DPF (`[NeZero n]`)**: intermediate
concrete step (`#5293`) showing that under the exact-uniformity conversion hypothesis
`hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out`, the
distinguishing advantage between party `b`'s real key and `treeDPFSimKey` equals
`n * prg.advantage (treeDPFReduction ...)`. By
`Cslib.Probability.PMF.exists_map_uniformOfFintype_eq_iff` and `Cslib.BitString.card`, `hconv` is
satisfiable if and only if `Fintype.card Out ∣ 2 ^ κ` (for example `Out = BitString κ` with
`convert = id` or `Out = ZMod 2` at seed length `κ + 1` with `convBit0`), and is vacuous whenever
`¬ Fintype.card Out ∣ 2 ^ κ` (for example `Out = ZMod 7`). For arbitrary finite `Out` without
`hconv`, see `treeDPF_privacy_le`. -/
theorem treeDPF_privacy_eq {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
      ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) =
      n * prg.advantage (treeDPFReduction b prg convert α β D) := by
  rw [PRG.Generator.advantage_eq_game, Game.coe_advantage, Game.coe_advantage,
    treeDPF_privacy_gap prg convert hconv b α β D, abs_mul, Nat.abs_cast]

private theorem map_flatten_encodeDPFCW_uniform (κ : ℕ) :
    ∀ n : ℕ,
      (PMF.uniformOfFintype (Fin n → DPFCW κ)).map
          (fun cws => (List.ofFn fun i => encodeDPFCW (cws i)).flatten) =
        BitString.uniformList (n * (κ + 2))
  | 0 => by
    simp only [Nat.zero_mul, BitString.uniformList_zero, List.ofFn_zero, List.flatten_nil]
    exact PMF.bind_const _ _
  | n + 1 => by
    rw [show (n + 1) * (κ + 2) = (κ + 2) + n * (κ + 2) by ring, BitString.uniformList_add,
      ← map_encodeDPFCW_uniform κ, ← map_flatten_encodeDPFCW_uniform κ n]
    relabel_uniform (Fin.consEquiv (fun _ : Fin (n + 1) => DPFCW κ)) with p
    simp [List.ofFn_succ]

private theorem eval_treeDPFSimKey_map_encode (κ n : ℕ) :
    (ProbComp.eval (treeDPFSimKey κ n (BitString κ))).map encodeDPFTreeKey =
      BitString.uniformList (κ + n * (κ + 2) + κ) := by
  rw [eval_treeDPFSimKey, BitString.uniformList_add, BitString.uniformList_add,
    ← map_flatten_encodeDPFCW_uniform κ n, BitString.uniformList]
  relabel_uniform (dpfTreeKeyEquivProd κ n (BitString κ)).symm

@[program_certificate]
private theorem isPPT_treeDPFSampledWordReduction {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {sample : ℕ → ProbComp (List Bool)}
    {point payload aux : ℕ → List Bool → List Bool} {D : Distinguisher}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hD : IsPPT encBool D) :
    IsPPT encBool (treeDPFSampledWordReduction generator b depth sample point payload aux D) := by
  have _ := isPPTOn_treeDPFSampledWordChallenge b hgen hdepth hsample hpoint hpayload haux
  exact (by realize_ppt : IsPPT encBool fun κ prgOut => do
      let (ok, param, word) ←
        treeDPFSampledWordChallenge generator b depth sample point payload aux (κ, prgOut)
      let bit ← D param word
      pure (ok && bit)).congr fun κ prgOut =>
    (eval_treeDPFSampledWordReduction_eq_challenge generator b depth sample point payload aux D
      κ prgOut).symm

/-- Exact pointwise decomposition linking `treeDPFWordReduction` directly to the typed hybrid
reduction `treeDPFReduction` (at `Out = BitString κ`, `convert = id`): indices below `depth κ`
run `treeDPFReduction` with weight `depth κ / dyadicSize (depth κ)`, and padding indices output
`false`. -/
private theorem eval_treeDPFWordReduction_eq_treeDPFReduction
    (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) [NeZero (depth κ)]
    (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ)
    (prgOut : BitString (2 * κ + 2)) (r : Bool) :
    ProbComp.eval (treeDPFWordReduction generator b depth α β D κ (List.ofFn prgOut)) r =
      ((depth κ : ENNReal) / (dyadicSize (depth κ) : ENNReal)) *
        treeDPFReduction b (wordPRG generator κ) id (BitString.ofList (depth κ) (α κ))
          (BitString.ofList κ (β κ)) (fun key => ProbComp.eval (D κ (encodeDPFTreeKey key)))
          (prgOutEquiv κ prgOut) r +
      ((dyadicSize (depth κ) - depth κ : ℕ) : ENNReal) / (dyadicSize (depth κ) : ENNReal) *
        PMF.pure false r :=
  eval_treeDPFWordReduction_eq_stepAvg generator hlen b depth α β D κ hα hβ prgOut r

/-- Signed word-level BGI GGM-tree hybrid for one fixed target: the success gap of `D` between
party `b`'s encoded key and a uniform word is `dyadicSize (depth κ)` times the success gap of
`treeDPFWordReduction` between a generated and a uniform PRG output. -/
theorem treeDPF_word_gap (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ) :
    (Game.succProbability
        (distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β κ)) (D κ)) : ℝ) -
      Game.succProbability
        (distinguishingGame (BitString.uniformList (κ + depth κ * (κ + 2) + κ)) (D κ)) =
      ((dyadicSize (depth κ) : ℝ≥0) : ℝ) *
        ((Game.succProbability (distinguishingGame (generatorEnsemble generator κ)
            (treeDPFWordReduction generator b depth α β D κ)) : ℝ) -
          Game.succProbability (distinguishingGame (BitString.uniformList (2 * κ + 2))
            (treeDPFWordReduction generator b depth α β D κ))) := by
  by_cases hm0 : depth κ = 0
  · have heq := hm0 ▸ eval_treeDPFKeyWord_depth_zero generator b α β κ (hα.trans hm0) hβ
    simp [heq, eval_treeDPFWordReduction_depth_zero generator b depth α β D κ hm0,
      distinguishingGame_eq_bind]
  · have : NeZero (depth κ) := ⟨hm0⟩
    set m := depth κ
    set M := dyadicSize m
    have hM_ne : (M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le m) (lt_dyadicSize m)))
    let D' : DPFTreeKey κ m (BitString κ) → PMF Bool :=
      fun key => ProbComp.eval (D κ (encodeDPFTreeKey key))
    let adv := treeDPFReduction b (wordPRG generator κ) id
      (BitString.ofList m (α κ)) (BitString.ofList κ (β κ)) D'
    have honMap {γ : Type} (ν : PMF γ) (f : γ → List Bool) (g : γ → BitString (2 * κ + 2))
        (hfg : ∀ a, f a = List.ofFn (g a)) :
        distinguishingGame (ν.map f)
            (treeDPFWordReduction generator b depth α β D κ) true =
          ((m : ENNReal) / (M : ENNReal)) *
            (ν.bind fun a => adv (prgOutEquiv κ (g a))) true := by
      simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_apply,
        Function.comp_def]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [hfg a, mul_left_comm]
      congr 1
      simpa only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero] using
        eval_treeDPFWordReduction_eq_treeDPFReduction generator hlen b depth α β D κ
          hα hβ (g a) true
    have hreal_true :
        distinguishingGame (generatorEnsemble generator κ)
            (treeDPFWordReduction generator b depth α β D κ) true =
          ((m : ENNReal) / (M : ENNReal)) * (wordPRG generator κ).realExperiment adv true := by
      rw [generatorEnsemble, BitString.uniformList, PMF.map_comp,
        PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map]
      exact honMap (PMF.uniformOfFintype (BitString κ)) (fun s => generator (List.ofFn s))
        (fun s => BitString.ofList (2 * κ + 2) (generator (List.ofFn s)))
        fun s => (BitString.ofFn_ofList (by simp [hlen])).symm
    have hideal : PRG.Generator.idealExperiment adv =
        (PMF.uniformOfFintype (BitString (2 * κ + 2))).bind (adv ∘ prgOutEquiv κ) := by
      unfold PRG.Generator.idealExperiment
      relabel_uniform (prgOutEquiv κ)
    have hideal_true : distinguishingGame (BitString.uniformList (2 * κ + 2)) _ true =
        ((m : ENNReal) / (M : ENNReal)) * PRG.Generator.idealExperiment adv true :=
      hideal.symm ▸ honMap (PMF.uniformOfFintype (BitString (2 * κ + 2))) List.ofFn id fun _ => rfl
    rw [eval_treeDPFKeyWord generator hlen b α β κ m hα hβ, ← eval_treeDPFSimKey_map_encode κ m,
      distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    rw [treeDPF_privacy_gap (wordPRG generator κ) id (PMF.map_id _) b _ _ D',
      Game.coe_succProbability, Game.coe_succProbability, Game.coe_succProbability,
      Game.coe_succProbability, hreal_true, hideal_true, NNReal.coe_natCast]
    dsimp only [adv]
    ennreal_to_real
    field_simp

/-- The sampled-target hybrid identity: the advantage of `D` between `treeDPFSampledKeyWord` and
its uniform counterpart is `dyadicSize (depth κ)` times the PRG advantage of
`treeDPFSampledWordReduction`. -/
theorem treeDPF_sampled_word_advantage_eq (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (b : Bool) (depth : ℕ → ℕ)
    (sample : ℕ → ProbComp (List Bool)) (point payload aux : ℕ → List Bool → List Bool)
    (D : Distinguisher) (κ : ℕ)
    (hpoint : ∀ r ∈ (ProbComp.eval (sample κ)).support, (point κ r).length = depth κ)
    (hpayload : ∀ r ∈ (ProbComp.eval (sample κ)).support, (payload κ r).length = κ) :
    Game.advantage
        (distinguishingGame
          (ProbComp.eval (treeDPFSampledKeyWord generator b sample point payload aux κ)) (D κ))
        (distinguishingGame (ProbComp.eval (do
          let r ← sample κ
          let key ← BitString.sampleList (κ + depth κ * (κ + 2) + κ)
          return key ++ aux κ r)) (D κ)) =
      dyadicSize (depth κ) *
        Game.advantage
          (distinguishingGame (generatorEnsemble generator κ)
            (treeDPFSampledWordReduction generator b depth sample point payload aux D κ))
          (distinguishingGame (BitString.uniformList (2 * κ + 2))
            (treeDPFSampledWordReduction generator b depth sample point payload aux D κ)) := by
  let red (r : List Bool) := treeDPFWordReduction generator b depth (fun _ => point κ r)
    (fun _ => payload κ r) (fun κ' word => D κ' (word ++ aux κ r)) κ
  have hswap (X : PMF (List Bool)) :
      distinguishingGame X
          (treeDPFSampledWordReduction generator b depth sample point payload aux D κ) =
        (ProbComp.eval (sample κ)).bind fun r => distinguishingGame X (red r) := by
    simp only [distinguishingGame_eq_bind, treeDPFSampledWordReduction, red, PMF.monad_bind_eq_bind,
      ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  apply Game.advantage_eq_mul_of_sub_eq
  simp only [treeDPFSampledKeyWord, distinguishingGame_eq_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    BitString.eval_sampleList] at hswap ⊢
  rw [hswap, hswap]
  refine Game.succProbability_bind_gap _ _ _ _ _ _ fun r hr => ?_
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, NNReal.coe_natCast] using
    treeDPF_word_gap generator hlen b depth (fun _ => point κ r) (fun _ => payload κ r)
      (fun κ' word => D κ' (word ++ aux κ r)) κ (hpoint r hr) (hpayload r hr)

/-- **Asymptotic uniform strict-PPT key-indistinguishability step for sampled targets
(`#5293`)**: given any uniform `PseudorandomGenerator generator (fun κ => 2 * κ + 2)`, a uniform
strict-PPT sampler `sample` and maps `point`, `payload`, `aux` computable in deterministic
polynomial time from `(κ, r)`, party `b`'s encoded `BitString κ`-valued DPF key for the point
`point κ r` and payload `payload κ r`, followed by `aux κ r` (`treeDPFSampledKeyWord`), is
computationally indistinguishable from a uniform word of the key length followed by `aux κ r`, for
`r ← sample κ`. The auxiliary word may depend on the point, so the distinguisher may know it. -/
theorem treeDPF_word_indistinguishable_of_sampler {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 2 * κ + 2)) (b : Bool) {depth : ℕ → ℕ}
    {sample : ℕ → ProbComp (List Bool)} {point payload aux : ℕ → List Bool → List Bool}
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpoint_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (point κ r).length = depth κ)
    (hpayload_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (payload κ r).length = κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFSampledKeyWord generator b sample point payload aux κ))
      (fun κ => ProbComp.eval (do
        let r ← sample κ
        let key ← BitString.sampleList (κ + depth κ * (κ + 2) + κ)
        return key ++ aux κ r)) := by
  intro D hD
  obtain ⟨_, _, evaluate, heval_pt, heval_supp, _⟩ :=
    IsPPTOn.exists_total_seeded_evaluator hsample
  have hdepth : ComputableInPolyTime depth encUnary encUnary := by
    have harg : ComputableInPolyTime (fun κ => (κ, ([] : List Bool)))
        encUnary (encProd encUnary encBits) := by realize_ppt
    have _ : ComputableInPolyTime (fun κ => evaluate κ []) encUnary encBits := heval_pt.comp harg
    rw [show depth = fun κ => (point κ (evaluate κ [])).length from
      funext fun κ => (hpoint_len κ (evaluate κ []) (heval_supp κ [])).symm]
    realize_ppt
  have hneg := hprg.indistinguishable
    (treeDPFSampledWordReduction generator b depth sample point payload aux D)
    (isPPT_treeDPFSampledWordReduction b hprg.polyTime hdepth hsample hpoint hpayload haux hD)
  negligible using fun κ =>
    (treeDPF_sampled_word_advantage_eq generator hprg.length_eq b depth sample point payload aux D
      κ (hpoint_len κ) (hpayload_len κ)).le

/-- **Asymptotic uniform strict-PPT key-indistinguishability step (`#5293`)**: given any uniform
`PseudorandomGenerator generator (fun κ => 2 * κ + 2)` and deterministic polynomial-time depth
and point-function families `(depth, α, β)`, party `b`'s encoded `BitString κ`-valued DPF key
(`treeDPFKeyWord`) is computationally indistinguishable from a uniform bit string of length
`κ + depth κ * (κ + 2) + κ` (fixed non-adaptive target family, `Out = BitString κ`; see
`treeDPF_word_indistinguishable_of_sampler` for sampled targets with auxiliary output). -/
theorem treeDPF_word_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 2 * κ + 2))
    (b : Bool) {depth : ℕ → ℕ} {α β : ℕ → List Bool}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ)
    (hβ_len : ∀ κ, (β κ).length = κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFKeyWord generator b α β κ))
      (fun κ => BitString.uniformList (κ + depth κ * (κ + 2) + κ)) := by
  intro D hD
  have hneg := hprg.indistinguishable (treeDPFWordReduction generator b depth α β D)
    (isPPT_treeDPFWordReduction b hprg.polyTime hdepth hα hβ hD)
  negligible using fun κ => (Game.advantage_eq_mul_of_sub_eq
    (treeDPF_word_gap generator hprg.length_eq b depth α β D κ (hα_len κ) (hβ_len κ))).le

/-- **Asymptotic uniform strict-PPT two-server PIR query-indistinguishability step (`#5293`)**:
given any uniform `PseudorandomGenerator generator (fun κ => 2 * κ + 2)` and deterministic
polynomial-time depth and index families `(depth, α)`, server `b`'s encoded PIR query key
(`treeDPFPirZMod2KeyWord`, matching `treeDPF.toPIRScheme.serverQuery` at seed length `κ + 1` via
`eval_treeDPFPirZMod2KeyWord`) is computationally indistinguishable from a uniform bit string of
length `κ + 1 + depth κ * (κ + 3) + 1`. -/
theorem treeDPF_pir_word_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 2 * κ + 2))
    (b : Bool) {depth : ℕ → ℕ} {α : ℕ → List Bool}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ))
      (fun κ => BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1)) := by
  have hbase := (treeDPF_word_indistinguishable hprg b
    (depth := fun j => depth (j - 1)) (α := fun j => α (j - 1))
    (β := fun j => if j = 0 then [] else true :: List.replicate (j - 1) false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun j => hα_len (j - 1)) (fun j => by cases j <;> simp)).shift 1
  have hmap := hbase.map (f := fun κ w => w.take (κ + 1 + depth κ * (κ + 3) + 1)) (by realize_ppt)
  convert hmap using 1
  · funext κ
    exact eval_treeDPFPirZMod2KeyWord_eq_take generator b depth α κ
  · funext κ
    simpa [show κ + 1 - 1 = κ by omega, show κ + 1 + 2 = κ + 3 by omega] using
      (BitString.uniformList_take (n := κ + 1 + depth κ * (κ + 3) + (κ + 1))
        (k := κ + 1 + depth κ * (κ + 3) + 1) (by omega)).symm

end Cslib.Crypto.Protocols.MPC
