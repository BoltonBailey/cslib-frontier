/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.OKVS
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Bounds and Sharpness Separations for Linear OKVS

Packages the linear OKVS layers of `CslibFrontier.Crypto.Primitives.OKVS` into resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds with exact attainment and sharpness
refutations:

1. **Affine-fiber obliviousness and correctness (`encodeDist`):** `0`-error obliviousness
   (`indistinguishableWithin_obliviousGame_encodeDist`) and decoding correctness
   (`succWithin_encodeCorrectnessFailGame`, `succWithin_encodeCorrectnessFailGame_vandermonde`),
   separated at `1 - |R|⁻¹` / `1 - |F|⁻¹` / `1` under fixed values, deterministic
   `PeelingOrder.peelingEncode` at `n < m`, and colliding keys.
2. **Matched sparse rank failure (`sparseOKVS`):** `n / |F|` rank-failure bound
   (`succWithin_sparseRankFailGame`), exact `n = 1` attainment
   (`succProbability_sparseRankFailGame_singleton_eq`), and probability-`1` separations for
   colliding keys, small key spaces `|K| < n`, and empty supports.
3. **Slack and row-independence (`RowsOutsideSpan`):** `0`-error joint and constant-encoded
   evaluation uniformity (`indistinguishableWithin_slackEvalGame`,
   `indistinguishableWithin_slackEvalGame_vandermonde`,
   `indistinguishableWithin_slackConstEvalGame`)
   and `1 - |F|⁻¹` separations at rate `1` (`m = n`), colliding evaluation keys, and insufficient
   slack (`m = n + 1` when `evalKeys a₀ ∉ Set.range keys`).

## Main definitions

* `Cslib.Crypto.OKVS.ObliviousAdversary`, `Cslib.Crypto.OKVS.obliviousGame`,
  `Cslib.Crypto.OKVS.obliviousIdealGame`
* `Cslib.Crypto.OKVS.EncodeQuery`, `Cslib.Crypto.OKVS.encodeCorrectnessFailGame`
* `Cslib.Crypto.OKVS.sparseRankFailGame`
* `Cslib.Crypto.OKVS.SlackInstance`, `Cslib.Crypto.OKVS.SlackAdversary`,
  `Cslib.Crypto.OKVS.slackEvalRealGame`, `Cslib.Crypto.OKVS.slackEvalIdealGame`,
  `Cslib.Crypto.OKVS.slackConstEvalRealGame`

## Main results

* `Cslib.Crypto.OKVS.indistinguishableWithin_obliviousGame_encodeDist`,
  `Cslib.Crypto.OKVS.not_indistinguishableWithin_obliviousGame_of_fixed_values`,
  `Cslib.Crypto.OKVS.not_indistinguishableWithin_obliviousGame_of_peelingEncode`
* `Cslib.Crypto.OKVS.succWithin_encodeCorrectnessFailGame`,
  `Cslib.Crypto.OKVS.succWithin_encodeCorrectnessFailGame_vandermonde`,
  `Cslib.Crypto.OKVS.not_succWithin_encodeCorrectnessFailGame_of_colliding_keys`
* `Cslib.Crypto.OKVS.succWithin_sparseRankFailGame`,
  `Cslib.Crypto.OKVS.succProbability_sparseRankFailGame_singleton_eq`,
  `Cslib.Crypto.OKVS.not_succWithin_sparseRankFailGame_of_colliding_keys`,
  `Cslib.Crypto.OKVS.not_succWithin_sparseRankFailGame_of_card_lt`,
  `Cslib.Crypto.OKVS.not_succWithin_sparseRankFailGame_of_empty_support`
* `Cslib.Crypto.OKVS.indistinguishableWithin_slackEvalGame`,
  `Cslib.Crypto.OKVS.indistinguishableWithin_slackEvalGame_vandermonde`,
  `Cslib.Crypto.OKVS.indistinguishableWithin_slackConstEvalGame`,
  `Cslib.Crypto.OKVS.not_indistinguishableWithin_slackEvalGame_vandermonde_rateOne`,
  `Cslib.Crypto.OKVS.not_indistinguishableWithin_slackEvalGame_of_colliding_evalKeys`,
  `Cslib.Crypto.OKVS.not_indistinguishableWithin_slackEvalGame_vandermonde_insufficientSlack`

## References

* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRosulekTrieuYanai2020]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

namespace Cslib.Crypto.OKVS

open Matrix Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Affine-fiber obliviousness and correctness -/

section AffineFiber

/-- Adaptive-key distinguisher against an OKVS store. -/
structure ObliviousAdversary (K R State : ℕ → Type*) (n m : ℕ → ℕ) where
  /-- Key-list and adversarial-state sampler. -/
  chooseKeys : ∀ κ, ProbComp ((Fin (n κ) → K κ) × State κ)
  /-- Distinguisher receiving state and candidate store `Fin (m κ) → R κ`. -/
  distinguish : ∀ κ, State κ → (Fin (m κ) → R κ) → ProbComp Bool

/-- Deterministic single-key-list adversary testing predicate `pred₀` at parameter `κ₀`. -/
private def obliviousPredAdversary {K R : ℕ → Type*} {n m : ℕ → ℕ}
    (keys : ∀ κ, Fin (n κ) → K κ) (κ₀ : ℕ) (pred₀ : (Fin (m κ₀) → R κ₀) → Bool) :
    ObliviousAdversary K R (fun _ => Unit) n m where
  chooseKeys κ := pure (keys κ, ())
  distinguish κ _ P := pure (if h : κ = κ₀ then pred₀ (h ▸ P) else false)

/-- Real OKVS store-obliviousness experiment for encoder `enc` and value law `valDist`. -/
@[expose] noncomputable def obliviousGame {K R State : ℕ → Type*} {n m : ℕ → ℕ}
    (enc : ∀ κ, (Fin (n κ) → K κ) → (Fin (n κ) → R κ) → PMF (Fin (m κ) → R κ))
    (valDist : ∀ κ, (Fin (n κ) → K κ) → PMF (Fin (n κ) → R κ))
    (adv : ObliviousAdversary K R State n m) (κ : ℕ) : Game :=
  (ProbComp.eval (adv.chooseKeys κ)).bind fun ⟨keys, st⟩ =>
    (valDist κ keys).bind fun v =>
      (enc κ keys v).bind fun P => ProbComp.eval (adv.distinguish κ st P)

/-- Ideal OKVS store-obliviousness experiment sampling an independent uniform store. -/
@[expose] noncomputable def obliviousIdealGame {K R State : ℕ → Type*} {n m : ℕ → ℕ}
    [∀ κ, Fintype (R κ)] [∀ κ, Nonempty (R κ)]
    (adv : ObliviousAdversary K R State n m) (κ : ℕ) : Game :=
  (ProbComp.eval (adv.chooseKeys κ)).bind fun ⟨_, st⟩ =>
    (PMF.uniformOfFintype (Fin (m κ) → R κ)).bind fun P => ProbComp.eval (adv.distinguish κ st P)

/-- **Concrete `0`-error obliviousness of `encodeDist`:** for uniform values over any finite
ring, `obliviousGame` has `0` advantage against `obliviousIdealGame` for every `Within`. -/
theorem indistinguishableWithin_obliviousGame_encodeDist {K R State : ℕ → Type*} {Resource : Type*}
    {n m : ℕ → ℕ} [∀ κ, Ring (R κ)] [∀ κ, Fintype (R κ)]
    (O : ∀ κ, LinearOKVS (K κ) (R κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (R κ))
    (Within : ℕ → Resource → ObliviousAdversary K R State n m → Prop) :
    Game.IndistinguishableWithin
      (obliviousGame (fun κ keys => encodeDist ((O κ).rowMatrix keys) (Rinv κ keys))
        (fun κ _ => PMF.uniformOfFintype (Fin (n κ) → R κ)))
      obliviousIdealGame Within (fun _ _ => 0) := by
  refine Game.indistinguishableWithin_zero_of_eq fun κ _ adv _ => ?_
  refine congrArg (PMF.bind _) (funext fun ⟨keys, st⟩ => ?_)
  dsimp only
  rw [← PMF.bind_bind]
  exact congrArg (PMF.bind · _)
    (encodeDist_uniform_of_uniform_values ((O κ).rowMatrix keys) (Rinv κ keys))

/-- **Value-randomness separation:** if `valDist κ₀ (keys κ₀)` concentrates on `v₀` and `Rinv` is
a right inverse, checking `keys κ₀ i₀` breaks obliviousness with advantage `1 - |R|⁻¹`. -/
theorem not_indistinguishableWithin_obliviousGame_of_fixed_values {K R Resource : Type*}
    {n m : ℕ → ℕ} [Ring R] [Fintype R] [DecidableEq R] (O : ∀ κ, LinearOKVS K R (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K) → Matrix (Fin (m κ)) (Fin (n κ)) R)
    (valDist : ∀ κ, (Fin (n κ) → K) → PMF (Fin (n κ) → R))
    (Within : ℕ → Resource → ObliviousAdversary (fun _ => K) (fun _ => R) (fun _ => Unit) n m →
      Prop) (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource}
    (keys : ∀ κ, Fin (n κ) → K) (v₀ : Fin (n κ₀) → R) (i₀ : Fin (n κ₀))
    (hval : valDist κ₀ (keys κ₀) = PMF.pure v₀)
    (hR : (O κ₀).rowMatrix (keys κ₀) * Rinv κ₀ (keys κ₀) = 1)
    (hWithin : ∀ adv : ObliviousAdversary (fun _ => K) (fun _ => R) (fun _ => Unit) n m,
      adv.chooseKeys κ₀ = pure (keys κ₀, ()) →
      (∀ P, adv.distinguish κ₀ () P = pure (decide ((O κ₀).decode P (keys κ₀ i₀) = v₀ i₀))) →
      Within κ₀ r₀ adv)
    (hε : ε κ₀ r₀ < 1 - (Fintype.card R : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (obliviousGame (fun κ ks => encodeDist ((O κ).rowMatrix ks) (Rinv κ ks)) valDist)
      obliviousIdealGame Within ε := by
  let pred : (Fin (m κ₀) → R) → Bool := fun P => decide ((O κ₀).decode P (keys κ₀ i₀) = v₀ i₀)
  have hreal : obliviousGame (fun κ ks => encodeDist ((O κ).rowMatrix ks) (Rinv κ ks)) valDist
      (obliviousPredAdversary keys κ₀ pred) κ₀ = PMF.pure true := by
    simp only [obliviousGame, obliviousPredAdversary, pmf_norm, hval, ↓reduceDIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun P hP => congrArg PMF.pure ?_
    simp [pred, encodeDist_correct (O κ₀) (keys κ₀) hR v₀ P hP i₀]
  have hmap : (PMF.uniformOfFintype (Fin (m κ₀) → R)).map
      (fun P => (O κ₀).decode P (keys κ₀ i₀)) = PMF.uniformOfFintype R := by
    rw [← encodeDist_uniform_of_uniform_values ((O κ₀).rowMatrix (keys κ₀)) (Rinv κ₀ (keys κ₀)),
      PMF.map_bind]
    have hrow (v : Fin (n κ₀) → R) :
        (encodeDist ((O κ₀).rowMatrix (keys κ₀)) (Rinv κ₀ (keys κ₀)) v).map
          (fun P => (O κ₀).decode P (keys κ₀ i₀)) = PMF.pure (v i₀) :=
      PMF.map_eq_pure_iff.mpr fun P hP => congrFun ((mem_support_encodeDist_iff hR v P).1 hP) i₀
    simp_rw [hrow]
    rw [show (fun v : Fin (n κ₀) → R => PMF.pure (v i₀)) = PMF.pure ∘ fun v => v i₀ from rfl,
      PMF.bind_pure_comp]
    exact PMF.uniformOfFintype_pi_map_eval i₀
  have hideal :
      (obliviousIdealGame (obliviousPredAdversary (R := fun _ => R) (m := m) keys κ₀ pred) κ₀)
        true ≤ (((Fintype.card R : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp only [obliviousIdealGame, obliviousPredAdversary, pmf_norm, ↓reduceDIte]
    rw [show (fun P : Fin (m κ₀) → R => PMF.pure (pred P)) =
        PMF.pure ∘ ((fun y => decide (y = v₀ i₀)) ∘ (fun P => (O κ₀).decode P (keys κ₀ i₀)))
        from rfl,
      PMF.bind_pure_comp, ← PMF.map_comp _ (PMF.uniformOfFintype (Fin (m κ₀) → R)) _, hmap,
      PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le hreal hideal
    (hWithin _ rfl fun P => by simp only [obliviousPredAdversary, ↓reduceDIte, pred]) hε

/-- **Nullspace-randomness separation (`PeelingOrder.peelingEncode`):** when `n κ₀ < m κ₀`,
deterministic `peelingEncode` leaves an unpivoted slot identically `0` on uniform values,
breaking store obliviousness with advantage `1 - |F|⁻¹`. -/
theorem not_indistinguishableWithin_obliviousGame_of_peelingEncode {K F Resource : Type*}
    {n m : ℕ → ℕ} [Field F] [Fintype F] [DecidableEq F] (O : ∀ κ, LinearOKVS K F (m κ))
    (enc : ∀ κ, (Fin (n κ) → K) → (Fin (n κ) → F) → PMF (Fin (m κ) → F))
    (Within : ℕ → Resource → ObliviousAdversary (fun _ => K) (fun _ => F) (fun _ => Unit) n m →
      Prop) (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} (keys : ∀ κ, Fin (n κ) → K)
    (hpeel : PeelingOrder ((O κ₀).rowMatrix (keys κ₀)))
    (henc : ∀ v, enc κ₀ (keys κ₀) v = PMF.pure (hpeel.peelingEncode v)) (hnm : n κ₀ < m κ₀)
    (hWithin : ∀ j₀ : Fin (m κ₀), j₀ ∉ Set.range hpeel.π →
      ∀ adv : ObliviousAdversary (fun _ => K) (fun _ => F) (fun _ => Unit) n m,
        adv.chooseKeys κ₀ = pure (keys κ₀, ()) →
        (∀ P, adv.distinguish κ₀ () P = pure (decide (P j₀ = 0))) → Within κ₀ r₀ adv)
    (hε : ε κ₀ r₀ < 1 - (Fintype.card F : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (obliviousGame enc (fun κ _ => PMF.uniformOfFintype (Fin (n κ) → F)))
      obliviousIdealGame Within ε := by
  have hslot : ∃ j₀ : Fin (m κ₀), j₀ ∉ Set.range hpeel.π := by
    by_contra hall
    push Not at hall
    have hle := Fintype.card_le_of_surjective hpeel.π fun j => hall j
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨j₀, hj₀⟩ := hslot
  have hreal : obliviousGame enc (fun κ _ => PMF.uniformOfFintype (Fin (n κ) → F))
      (obliviousPredAdversary keys κ₀ fun P => decide (P j₀ = 0)) κ₀ = PMF.pure true := by
    simp only [obliviousGame, obliviousPredAdversary, pmf_norm, ↓reduceDIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun v _ => by
      rw [henc v, PMF.pure_bind]
      have hz : hpeel.peelingEncode v j₀ = 0 := by
        rw [PeelingOrder.peelingEncode, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun h => hj₀ ⟨hpeel.σ i, h.symm⟩) _
      simp [hz]
  have hideal : (obliviousIdealGame
      (obliviousPredAdversary (R := fun _ => F) (m := m) keys κ₀ fun P => decide (P j₀ = 0))
        κ₀) true ≤ (((Fintype.card F : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp only [obliviousIdealGame, obliviousPredAdversary, pmf_norm, ↓reduceDIte]
    rw [show (fun P : Fin (m κ₀) → F => PMF.pure (decide (P j₀ = 0))) =
        PMF.pure ∘ ((fun y => decide (y = 0)) ∘ (fun P => P j₀)) from rfl,
      PMF.bind_pure_comp, ← PMF.map_comp _ (PMF.uniformOfFintype (Fin (m κ₀) → F)) _,
      PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (m κ₀) => F) j₀,
      PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le hreal hideal
    (hWithin j₀ hj₀ _ rfl fun P => by simp only [obliviousPredAdversary, ↓reduceDIte]) hε

/-- Key-value query bundle `(keys, vals)` submitted in the OKVS decoding-correctness game. -/
structure EncodeQuery (K R : Type*) (n : ℕ) where
  /-- Encoded keys. -/
  keys : Fin n → K
  /-- Target values for `keys`. -/
  vals : Fin n → R

/-- Decoding correctness-failure experiment for `encodeDist`. -/
@[expose] noncomputable def encodeCorrectnessFailGame {K R : ℕ → Type*} {n m : ℕ → ℕ}
    [∀ κ, Ring (R κ)] [∀ κ, Fintype (R κ)] [∀ κ, DecidableEq (R κ)]
    (O : ∀ κ, LinearOKVS (K κ) (R κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (R κ))
    (adv : ∀ κ, ProbComp (EncodeQuery (K κ) (R κ) (n κ))) (κ : ℕ) : Game :=
  (ProbComp.eval (adv κ)).bind fun q =>
    (encodeDist ((O κ).rowMatrix q.keys) (Rinv κ q.keys) q.vals).bind fun P =>
      PMF.pure (decide (∃ i, (O κ).decode P (q.keys i) ≠ q.vals i))

/-- **Concrete `0`-error correctness of `encodeDist`:** whenever every supported query has a right
inverse `Rinv κ q.keys`, decoding failure occurs with probability `0`. -/
theorem succWithin_encodeCorrectnessFailGame {K R : ℕ → Type*} {Resource : Type*} {n m : ℕ → ℕ}
    [∀ κ, Ring (R κ)] [∀ κ, Fintype (R κ)] [∀ κ, DecidableEq (R κ)]
    (O : ∀ κ, LinearOKVS (K κ) (R κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (R κ))
    (Within : ℕ → Resource → (∀ κ, ProbComp (EncodeQuery (K κ) (R κ) (n κ))) → Prop)
    (hR : ∀ κ r adv, Within κ r adv →
      ∀ q ∈ (ProbComp.eval (adv κ)).support, (O κ).rowMatrix q.keys * Rinv κ q.keys = 1) :
    Game.SuccWithin (encodeCorrectnessFailGame O Rinv) Within (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_support_false fun κ r adv hw b hb => ?_
  dsimp only [encodeCorrectnessFailGame] at hb
  supp_cases hb
  exact decide_eq_false fun ⟨i, hne⟩ =>
    hne (encodeDist_correct (O κ) _ (hR κ r adv hw _ ‹_›) _ _ ‹_› i)

/-- **Polynomial OKVS concrete correctness:** for `n κ ≤ m κ` over a finite field,
`vandermondeOKVS` with `rightInvOrZero` achieves `0` error on injective keys. -/
theorem succWithin_encodeCorrectnessFailGame_vandermonde {F : ℕ → Type*} {Resource : Type*}
    {n m : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (hnm : ∀ κ, n κ ≤ m κ)
    (Within : ℕ → Resource → (∀ κ, ProbComp (EncodeQuery (F κ) (F κ) (n κ))) → Prop)
    (hinj : ∀ κ r adv, Within κ r adv →
      ∀ q ∈ (ProbComp.eval (adv κ)).support, Function.Injective q.keys) :
    Game.SuccWithin
      (encodeCorrectnessFailGame (fun κ => vandermondeOKVS (F κ) (m κ))
        (fun κ keys => rightInvOrZero ((vandermondeOKVS (F κ) (m κ)).rowMatrix keys)))
      Within (fun _ _ => 0) :=
  succWithin_encodeCorrectnessFailGame _ _ Within fun κ r adv hw q hq =>
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv (hinj κ r adv hw q hq) (hnm κ))

/-- **Colliding-key correctness refutation:** a collision `keys κ₀ i₀ = keys κ₀ i₁` (`i₀ ≠ i₁`)
over `[Nontrivial (R κ₀)]` forces decoding failure with probability `1` for every `Rinv`. -/
theorem not_succWithin_encodeCorrectnessFailGame_of_colliding_keys {K R : ℕ → Type*}
    {Resource : Type*} {n m : ℕ → ℕ} [∀ κ, Ring (R κ)] [∀ κ, Fintype (R κ)]
    [∀ κ, DecidableEq (R κ)] (O : ∀ κ, LinearOKVS (K κ) (R κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (R κ))
    (Within : ℕ → Resource → (∀ κ, ProbComp (EncodeQuery (K κ) (R κ) (n κ))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} [Nontrivial (R κ₀)]
    (keys : ∀ κ, Fin (n κ) → K κ) {i₀ i₁ : Fin (n κ₀)} (hne : i₀ ≠ i₁)
    (hcol : keys κ₀ i₀ = keys κ₀ i₁)
    (hWithin : Within κ₀ r₀ fun κ => pure ⟨keys κ,
      if h : κ = κ₀ then fun i => if i = h ▸ i₀ then 1 else 0 else 0⟩)
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (encodeCorrectnessFailGame O Rinv) Within ε := by
  let adv : ∀ κ, ProbComp (EncodeQuery (K κ) (R κ) (n κ)) := fun κ =>
    pure ⟨keys κ, if h : κ = κ₀ then fun i => if i = h ▸ i₀ then 1 else 0 else 0⟩
  have h1 : Game.succProbability (encodeCorrectnessFailGame O Rinv adv κ₀) = 1 := by
    refine Game.succProbability_eq_one_iff.mpr ?_
    simp only [encodeCorrectnessFailGame, adv, pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun P _ => congrArg PMF.pure (decide_eq_true ?_)
    by_contra! hall
    have h0 := hall i₀
    have h2 := hall i₁
    simp only [↓reduceDIte, ↓reduceIte, hne.symm] at h0 h2
    exact one_ne_zero (h0.symm.trans (by rw [hcol, h2]))
  exact Game.SuccWithin.not_of_lt κ₀ r₀ adv hWithin (h1 ▸ hε)

end AffineFiber

/-! ### 2. Sparse OKVS rank failure -/

section Sparse

/-- Rank-failure game for `sparseOKVS`: adversary chooses `keys`, uniform weights `w` are drawn,
and the adversary wins when `(sparseOKVS (hashSet κ) w).rowMatrix keys` lacks full row rank. -/
@[expose] noncomputable def sparseRankFailGame (F : ℕ → Type*) {K : ℕ → Type*} {n m : ℕ → ℕ}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (K κ)] [∀ κ, DecidableEq (K κ)]
    (hashSet : ∀ κ, K κ → Finset (Fin (m κ))) (adv : ∀ κ, ProbComp (Fin (n κ) → K κ)) (κ : ℕ) :
    Game :=
  (ProbComp.eval (adv κ)).bind fun keys =>
    (PMF.uniformOfFintype (K κ → Fin (m κ) → F κ)).map fun w =>
      @decide (¬ Function.Surjective ((sparseOKVS (hashSet κ) w).rowMatrix keys).mulVec)
        (Classical.propDecidable _)

/-- **Concrete `n / |F|` rank-failure bound for `sparseOKVS`:** whenever every supported key list
is injective and its hashed support sets admit a left-perfect matching, rank failure occurs with
probability at most `n / |F|`. -/
theorem succWithin_sparseRankFailGame (F : ℕ → Type*) {K : ℕ → Type*} {Resource : Type*}
    {n m : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (K κ)]
    [∀ κ, DecidableEq (K κ)] (hashSet : ∀ κ, K κ → Finset (Fin (m κ)))
    (Within : ℕ → Resource → (∀ κ, ProbComp (Fin (n κ) → K κ)) → Prop)
    (hmatch : ∀ κ r adv, Within κ r adv → ∀ keys ∈ (ProbComp.eval (adv κ)).support,
      Function.Injective keys ∧ HasLeftPerfectMatching (hashSet κ ∘ keys)) :
    Game.SuccWithin (sparseRankFailGame F hashSet) Within
      (fun κ _ => (n κ : ℝ≥0) / Fintype.card (F κ)) := by
  intro κ r adv hw
  have hle : (sparseRankFailGame F hashSet adv κ) true ≤ (n κ : ℝ≥0∞) / Fintype.card (F κ) := by
    simp only [sparseRankFailGame]
    refine PMF.bind_apply_le_on_support _ fun keys hkeys => ?_
    obtain ⟨hinj, hm⟩ := hmatch κ r adv hw keys hkeys
    have hfail := sparseOKVS_failProb_le (F := F κ) (hashSet κ) hinj hm
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun w : K κ → Fin (m κ) → F κ =>
          @decide (¬ Function.Surjective ((sparseOKVS (hashSet κ) w).rowMatrix keys).mulVec)
            (Classical.propDecidable _)) ⁻¹' {true} =
          {w | ¬ Function.Surjective ((sparseOKVS (hashSet κ) w).rowMatrix keys).mulVec} from by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          @decide_eq_true_iff _ (Classical.propDecidable _)]]
    exact hfail
  ennreal_to_nnreal [Game.succProbability, div_eq_mul_inv] using hle

/-- **Exact `n = 1` attainment of `succWithin_sparseRankFailGame`:** at load `1` with singleton
support `hashSet κ k₀ = {j₀}`, rank failure occurs with probability exactly `1 / |F κ|`. -/
theorem succProbability_sparseRankFailGame_singleton_eq (F : ℕ → Type*) {K : ℕ → Type*}
    {n m : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (K κ)]
    [∀ κ, DecidableEq (K κ)] (hashSet : ∀ κ, K κ → Finset (Fin (m κ))) {κ : ℕ}
    (hn : n κ = 1) (keys : ∀ j, Fin (n j) → K j) (k₀ : K κ) (j₀ : Fin (m κ))
    (hkeys : keys κ = fun _ => k₀) (hset : hashSet κ k₀ = {j₀}) :
    Game.succProbability (sparseRankFailGame F hashSet (fun j => pure (keys j)) κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  have hiff (w : K κ → Fin (m κ) → F κ) :
      ¬ Function.Surjective ((sparseOKVS (hashSet κ) w).rowMatrix (keys κ)).mulVec ↔
        w k₀ j₀ = 0 := by
    have hdot (P : Fin (m κ) → F κ) (i : Fin (n κ)) :
        (((sparseOKVS (hashSet κ) w).rowMatrix (keys κ)) *ᵥ P) i = w k₀ j₀ * P j₀ := by
      rw [Matrix.mulVec, dotProduct]
      refine (Finset.sum_eq_single j₀ (fun j _ hj => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · simp [LinearOKVS.rowMatrix_apply, sparseOKVS, hkeys, hset, hj]
      · simp [LinearOKVS.rowMatrix_apply, sparseOKVS, hkeys, hset]
    refine ⟨fun hns => by_contra fun hne => hns fun v =>
        ⟨Pi.single j₀ ((w k₀ j₀)⁻¹ * v ⟨0, hn ▸ zero_lt_one⟩), funext fun i => ?_⟩,
      fun hz hsurj => ?_⟩
    · have hi0 : i = ⟨0, hn ▸ zero_lt_one⟩ := Fin.ext (by omega)
      rw [hdot, Pi.single_eq_same, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hi0]
    · obtain ⟨P, hP⟩ := hsurj fun _ => 1
      have h1 := congrFun hP ⟨0, hn ▸ zero_lt_one⟩
      rw [hdot, hz, zero_mul] at h1
      exact zero_ne_one h1
  refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
  simp only [sparseRankFailGame, pmf_norm, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  rw [show (fun w : K κ → Fin (m κ) → F κ =>
        @decide (¬ Function.Surjective ((sparseOKVS (hashSet κ) w).rowMatrix (keys κ)).mulVec)
          (Classical.propDecidable _)) ⁻¹' {true} =
      (fun w : K κ → Fin (m κ) → F κ => w k₀ j₀) ⁻¹' {0} from by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff,
      @decide_eq_true_iff _ (Classical.propDecidable _), hiff w],
    ← PMF.toOuterMeasure_map_apply]
  have hmap : (PMF.uniformOfFintype (K κ → Fin (m κ) → F κ)).map (fun w => w k₀ j₀) =
      PMF.uniformOfFintype (F κ) := by
    rw [show (fun w : K κ → Fin (m κ) → F κ => w k₀ j₀) =
        (fun f : Fin (m κ) → F κ => f j₀) ∘ (fun w => w k₀) from rfl,
      ← PMF.map_comp (fun w => w k₀) (PMF.uniformOfFintype (K κ → Fin (m κ) → F κ))
        (fun f => f j₀),
      PMF.uniformOfFintype_pi_map_eval k₀, PMF.uniformOfFintype_pi_map_eval j₀]
  rw [hmap, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    ← ENNReal.coe_natCast, ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private theorem not_succWithin_sparseRankFailGame_of_unsolvable (F : ℕ → Type*) {K : ℕ → Type*}
    {Resource : Type*} {n m : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (K κ)] [∀ κ, DecidableEq (K κ)] (hashSet : ∀ κ, K κ → Finset (Fin (m κ)))
    (Within : ℕ → Resource → (∀ κ, ProbComp (Fin (n κ) → K κ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} (keys : ∀ κ, Fin (n κ) → K κ)
    (hfail : ∀ w : K κ₀ → Fin (m κ₀) → F κ₀,
      ¬ Function.Surjective ((sparseOKVS (hashSet κ₀) w).rowMatrix (keys κ₀)).mulVec)
    (hWithin : Within κ₀ r₀ fun κ => pure (keys κ)) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (sparseRankFailGame F hashSet) Within ε := by
  let adv : ∀ κ, ProbComp (Fin (n κ) → K κ) := fun κ => pure (keys κ)
  have h1 : Game.succProbability (sparseRankFailGame F hashSet adv κ₀) = 1 :=
    Game.succProbability_eq_one_iff.mpr <| by
      simp only [sparseRankFailGame, adv, pmf_norm]
      exact PMF.map_eq_pure_iff.mpr fun w _ =>
        @decide_eq_true _ (Classical.propDecidable _) (hfail w)
  exact Game.SuccWithin.not_of_lt κ₀ r₀ adv hWithin (h1 ▸ hε)

/-- **Colliding-key rank-failure refutation:** a key collision forces rank failure with
probability `1`. -/
theorem not_succWithin_sparseRankFailGame_of_colliding_keys (F : ℕ → Type*) {K : ℕ → Type*}
    {Resource : Type*} {n m : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (K κ)] [∀ κ, DecidableEq (K κ)] (hashSet : ∀ κ, K κ → Finset (Fin (m κ)))
    (Within : ℕ → Resource → (∀ κ, ProbComp (Fin (n κ) → K κ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} (keys : ∀ κ, Fin (n κ) → K κ)
    {i₀ i₁ : Fin (n κ₀)} (hne : i₀ ≠ i₁) (hcol : keys κ₀ i₀ = keys κ₀ i₁)
    (hWithin : Within κ₀ r₀ fun κ => pure (keys κ)) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (sparseRankFailGame F hashSet) Within ε := by
  refine not_succWithin_sparseRankFailGame_of_unsolvable F hashSet Within ε keys ?_ hWithin hε
  intro w hsurj
  obtain ⟨P, hP⟩ := hsurj fun i => if i = i₀ then 1 else 0
  have h0 := congrFun hP i₀
  have h1 := congrFun hP i₁
  simp only [Matrix.mulVec, LinearOKVS.rowMatrix_apply, hcol, ↓reduceIte, hne.symm] at h0 h1
  exact one_ne_zero (h0.symm.trans h1)

/-- **Key-space pigeonhole refutation:** when `|K κ₀| < n κ₀`, every key list collides and
breaks `sparseRankFailGame` with probability `1`. -/
theorem not_succWithin_sparseRankFailGame_of_card_lt (F : ℕ → Type*) {K : ℕ → Type*}
    {Resource : Type*} {n m : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (K κ)] [∀ κ, DecidableEq (K κ)] (hashSet : ∀ κ, K κ → Finset (Fin (m κ)))
    (Within : ℕ → Resource → (∀ κ, ProbComp (Fin (n κ) → K κ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} (keys : ∀ κ, Fin (n κ) → K κ)
    (hlt : Fintype.card (K κ₀) < n κ₀)
    (hWithin : Within κ₀ r₀ fun κ => pure (keys κ)) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (sparseRankFailGame F hashSet) Within ε := by
  obtain ⟨i₀, i₁, hne, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt (keys κ₀) (by simpa using hlt)
  exact not_succWithin_sparseRankFailGame_of_colliding_keys F hashSet Within ε keys hne hcol
    hWithin hε

/-- **Empty-support rank-failure refutation:** if `hashSet κ₀ (keys κ₀ i₀) = ∅`,
`sparseRankFailGame` succeeds with probability `1`. -/
theorem not_succWithin_sparseRankFailGame_of_empty_support (F : ℕ → Type*) {K : ℕ → Type*}
    {Resource : Type*} {n m : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (K κ)] [∀ κ, DecidableEq (K κ)] (hashSet : ∀ κ, K κ → Finset (Fin (m κ)))
    (Within : ℕ → Resource → (∀ κ, ProbComp (Fin (n κ) → K κ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} (keys : ∀ κ, Fin (n κ) → K κ)
    (i₀ : Fin (n κ₀)) (hempty : hashSet κ₀ (keys κ₀ i₀) = ∅)
    (hWithin : Within κ₀ r₀ fun κ => pure (keys κ)) (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (sparseRankFailGame F hashSet) Within ε := by
  refine not_succWithin_sparseRankFailGame_of_unsolvable F hashSet Within ε keys ?_ hWithin hε
  intro w hsurj
  obtain ⟨P, hP⟩ := hsurj fun _ => 1
  have h1 := congrFun hP i₀
  simp [Matrix.mulVec, dotProduct, sparseOKVS, hempty] at h1

end Sparse

/-! ### 3. Slack and row-independence evaluation games -/

section Slack

/-- Evaluation query bundle `(keys, vals, evalKeys)` for slack evaluation games. -/
structure SlackInstance (K F : Type*) (n t : ℕ) where
  /-- Encoded keys. -/
  keys : Fin n → K
  /-- Encoded values. -/
  vals : Fin n → F
  /-- Evaluation keys whose decoded outputs are observed. -/
  evalKeys : Fin t → K

/-- Adaptive distinguisher against decoded OKVS values at `evalKeys`. -/
structure SlackAdversary (K F State : ℕ → Type*) (n t : ℕ → ℕ) where
  /-- Instance and state sampler. -/
  choose : ∀ κ, ProbComp (SlackInstance (K κ) (F κ) (n κ) (t κ) × State κ)
  /-- Distinguisher receiving state and decoded values `Fin t → F`. -/
  distinguish : ∀ κ, State κ → (Fin (t κ) → F κ) → ProbComp Bool

/-- Deterministic single-instance adversary testing predicate `pred₀` at parameter `κ₀`. -/
private def slackPredAdversary {K F : ℕ → Type*} {n t : ℕ → ℕ}
    (q : ∀ κ, SlackInstance (K κ) (F κ) (n κ) (t κ)) (κ₀ : ℕ)
    (pred₀ : (Fin (t κ₀) → F κ₀) → Bool) : SlackAdversary K F (fun _ => Unit) n t where
  choose κ := pure (q κ, ())
  distinguish κ _ u := pure (if h : κ = κ₀ then pred₀ (h ▸ u) else false)

/-- Real slack-evaluation game decoding `encodeDist` at `q.evalKeys`. -/
@[expose] noncomputable def slackEvalRealGame {K F State : ℕ → Type*} {n m t : ℕ → ℕ}
    [∀ κ, Ring (F κ)] [∀ κ, Fintype (F κ)]
    (O : ∀ κ, LinearOKVS (K κ) (F κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (F κ))
    (adv : SlackAdversary K F State n t) (κ : ℕ) : Game :=
  (ProbComp.eval (adv.choose κ)).bind fun ⟨q, st⟩ =>
    (encodeDist ((O κ).rowMatrix q.keys) (Rinv κ q.keys) q.vals).bind fun P =>
      ProbComp.eval (adv.distinguish κ st (fun a => (O κ).decode P (q.evalKeys a)))

/-- Ideal slack-evaluation game feeding an independent uniform vector `u : Fin (t κ) → F κ`. -/
@[expose] noncomputable def slackEvalIdealGame {K F State : ℕ → Type*} {n t : ℕ → ℕ}
    [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    (adv : SlackAdversary K F State n t) (κ : ℕ) : Game :=
  (ProbComp.eval (adv.choose κ)).bind fun ⟨_, st⟩ =>
    (PMF.uniformOfFintype (Fin (t κ) → F κ)).bind fun u => ProbComp.eval (adv.distinguish κ st u)

/-- **Concrete `0`-error joint slack uniformity:** whenever every supported instance satisfies
`RowsOutsideSpan`, `slackEvalRealGame` is `0`-close to `slackEvalIdealGame`. -/
theorem indistinguishableWithin_slackEvalGame {K F State : ℕ → Type*} {Resource : Type*}
    {n m t : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (O : ∀ κ, LinearOKVS (K κ) (F κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (F κ))
    (Within : ℕ → Resource → SlackAdversary K F State n t → Prop)
    (hspan : ∀ κ r adv, Within κ r adv →
      ∀ q st, (q, st) ∈ (ProbComp.eval (adv.choose κ)).support →
        (O κ).RowsOutsideSpan q.keys q.evalKeys) :
    Game.IndistinguishableWithin (slackEvalRealGame O Rinv) slackEvalIdealGame Within
      (fun _ _ => 0) := by
  refine Game.indistinguishableWithin_zero_of_eq fun κ r adv hw => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨q, st⟩ hmem => ?_
  dsimp only
  rw [← encodeDist_decode_pi_eq_uniform (O κ) q.keys (Rinv κ q.keys) q.vals
      (hspan κ r adv hw q st hmem), PMF.bind_map]
  rfl

/-- **Polynomial OKVS concrete slack uniformity:** with `n κ + t κ ≤ m κ`, `vandermondeOKVS` has
`0` distinguishing advantage whenever `q.evalKeys` are injective and disjoint from `q.keys`. -/
theorem indistinguishableWithin_slackEvalGame_vandermonde {F State : ℕ → Type*} {Resource : Type*}
    {n m t : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (Rinv : ∀ κ, (Fin (n κ) → F κ) → Matrix (Fin (m κ)) (Fin (n κ)) (F κ))
    (hm : ∀ κ, n κ + t κ ≤ m κ) (Within : ℕ → Resource → SlackAdversary F F State n t → Prop)
    (hkeys : ∀ κ r adv, Within κ r adv →
      ∀ q st, (q, st) ∈ (ProbComp.eval (adv.choose κ)).support →
        Function.Injective q.evalKeys ∧ ∀ a, q.evalKeys a ∉ Set.range q.keys) :
    Game.IndistinguishableWithin
      (slackEvalRealGame (fun κ => vandermondeOKVS (F κ) (m κ)) Rinv) slackEvalIdealGame
      Within (fun _ _ => 0) :=
  indistinguishableWithin_slackEvalGame _ Rinv Within fun κ r adv hw q st hmem =>
    let ⟨hinj, hdisj⟩ := hkeys κ r adv hw q st hmem
    vandermondeOKVS_rowsOutsideSpan (by simpa [Fintype.card_fin] using hm κ) hinj hdisj

/-- Constant-encoded slack game sampling `c` uniformly and encoding `fun _ => c` at `q.keys`. -/
@[expose] noncomputable def slackConstEvalRealGame {K F State : ℕ → Type*} {n m t : ℕ → ℕ}
    [∀ κ, Ring (F κ)] [∀ κ, Fintype (F κ)]
    (O : ∀ κ, LinearOKVS (K κ) (F κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (F κ))
    (adv : SlackAdversary K F State n t) (κ : ℕ) : Game :=
  (ProbComp.eval (adv.choose κ)).bind fun ⟨q, st⟩ =>
    (PMF.uniformOfFintype (F κ)).bind fun c =>
      (encodeDist ((O κ).rowMatrix q.keys) (Rinv κ q.keys) (fun _ => c)).bind fun P =>
        ProbComp.eval (adv.distinguish κ st (fun a => (O κ).decode P (q.evalKeys a)))

/-- **Concrete `0`-error uniform-constant slack uniformity:** if `q.evalKeys a₀ = q.keys i₀` and
the off-`a₀` evaluation rows satisfy `RowsOutsideSpan` with right inverse `Rinv`,
`slackConstEvalRealGame` is `0`-close to `slackEvalIdealGame`. -/
theorem indistinguishableWithin_slackConstEvalGame {K F State : ℕ → Type*} {Resource : Type*}
    {n m t : ℕ → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (O : ∀ κ, LinearOKVS (K κ) (F κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (F κ))
    (Within : ℕ → Resource → SlackAdversary K F State n t → Prop)
    (hspec : ∀ κ r adv, Within κ r adv →
      ∀ q st, (q, st) ∈ (ProbComp.eval (adv.choose κ)).support →
        (O κ).rowMatrix q.keys * Rinv κ q.keys = 1 ∧
        ∃ (a₀ : Fin (t κ)) (i₀ : Fin (n κ)), q.evalKeys a₀ = q.keys i₀ ∧
          (O κ).RowsOutsideSpan q.keys fun a : {a // a ≠ a₀} => q.evalKeys a) :
    Game.IndistinguishableWithin (slackConstEvalRealGame O Rinv) slackEvalIdealGame Within
      (fun _ _ => 0) := by
  refine Game.indistinguishableWithin_zero_of_eq fun κ r adv hw => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨q, st⟩ hmem => ?_
  dsimp only
  obtain ⟨hR, a₀, i₀, hhit, hxs⟩ := hspec κ r adv hw q st hmem
  rw [← bind_encodeDist_const_decode_pi_eq_uniform (O κ) q.keys hR hhit hxs, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  rw [PMF.bind_map]
  rfl

private theorem ideal_slack_update_le {K F : ℕ → Type*} {n t : ℕ → ℕ}
    [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)]
    (q : ∀ κ, SlackInstance (K κ) (F κ) (n κ) (t κ)) {κ₀ : ℕ}
    (pred₀ : (Fin (t κ₀) → F κ₀) → Bool) (a₁ : Fin (t κ₀))
    (hsub : ∀ f : Fin (t κ₀) → F κ₀,
      {s : F κ₀ | pred₀ (Function.update f a₁ s) = true}.Subsingleton) :
    (slackEvalIdealGame (slackPredAdversary q κ₀ pred₀) κ₀) true ≤
      (((Fintype.card (F κ₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  simp only [slackEvalIdealGame, slackPredAdversary, pmf_norm, ↓reduceDIte]
  rw [show (fun u : Fin (t κ₀) → F κ₀ => PMF.pure (pred₀ u)) = PMF.pure ∘ pred₀ from rfl,
    PMF.bind_pure_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update a₁ (pred₀ ⁻¹' {true}) fun f =>
    PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton ?_).trans_eq ?_
  · simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hsub f
  · rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Rate-one no-slack separation (`m = n`):** for `vandermondeOKVS F (n κ₀)` with a right
inverse `Rinv` and zero values, every decoded value is `0`, breaking uniformity with advantage
`1 - |F|⁻¹`. -/
theorem not_indistinguishableWithin_slackEvalGame_vandermonde_rateOne {F Resource : Type*}
    {n t : ℕ → ℕ} [Field F] [Fintype F] [DecidableEq F]
    (Rinv : ∀ κ, (Fin (n κ) → F) → Matrix (Fin (n κ)) (Fin (n κ)) F)
    (Within : ℕ → Resource → SlackAdversary (fun _ => F) (fun _ => F) (fun _ => Unit) n t → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} (q : ∀ κ, SlackInstance F F (n κ) (t κ))
    (hvals : (q κ₀).vals = 0)
    (hR : (vandermondeOKVS F (n κ₀)).rowMatrix (q κ₀).keys * Rinv κ₀ (q κ₀).keys = 1)
    (i₀ : Fin (t κ₀))
    (hWithin : ∀ adv : SlackAdversary (fun _ => F) (fun _ => F) (fun _ => Unit) n t,
      adv.choose κ₀ = pure (q κ₀, ()) →
      (∀ u, adv.distinguish κ₀ () u = pure (decide (u i₀ = 0))) → Within κ₀ r₀ adv)
    (hε : ε κ₀ r₀ < 1 - (Fintype.card F : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (slackEvalRealGame (fun κ => vandermondeOKVS F (n κ)) Rinv) slackEvalIdealGame Within ε := by
  let pred : (Fin (t κ₀) → F) → Bool := fun u => decide (u i₀ = 0)
  have hreal : slackEvalRealGame (fun κ => vandermondeOKVS F (n κ)) Rinv
      (slackPredAdversary q κ₀ pred) κ₀ = PMF.pure true := by
    simp only [slackEvalRealGame, slackPredAdversary, pmf_norm, ↓reduceDIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun P hP => congrArg PMF.pure ?_
    have hmul : ((vandermondeOKVS F (n κ₀)).rowMatrix (q κ₀).keys) *ᵥ P = 0 := by
      simpa only [hvals] using (mem_support_encodeDist_iff hR (q κ₀).vals P).1 hP
    have hdet : ((vandermondeOKVS F (n κ₀)).rowMatrix (q κ₀).keys).det *
        (Rinv κ₀ (q κ₀).keys).det = 1 := by
      rw [← Matrix.det_mul, hR, Matrix.det_one]
    have hinjM := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hdet)))
    simp [pred, hinjM (hmul.trans (Matrix.mulVec_zero _).symm)]
  have hideal := ideal_slack_update_le q pred i₀ fun f s₁ hs₁ s₂ hs₂ => by
    simp only [Set.mem_ofPred_eq, pred, decide_eq_true_eq, Function.update_self] at hs₁ hs₂
    exact hs₁.trans hs₂.symm
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le hreal hideal
    (hWithin _ rfl fun u => by simp only [slackPredAdversary, ↓reduceDIte, pred]) hε

/-- **Colliding evaluation-key separation:** if `(q κ₀).evalKeys a₀ = (q κ₀).evalKeys a₁` with
`a₀ ≠ a₁`, decoded outputs coincide at `a₀, a₁`, breaking uniformity with advantage `1 - |F|⁻¹`.
-/
theorem not_indistinguishableWithin_slackEvalGame_of_colliding_evalKeys {K F : ℕ → Type*}
    {Resource : Type*} {n m t : ℕ → ℕ} [∀ κ, Ring (F κ)] [∀ κ, Fintype (F κ)]
    (O : ∀ κ, LinearOKVS (K κ) (F κ) (m κ))
    (Rinv : ∀ κ, (Fin (n κ) → K κ) → Matrix (Fin (m κ)) (Fin (n κ)) (F κ))
    (Within : ℕ → Resource → SlackAdversary K F (fun _ => Unit) n t → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} [DecidableEq (F κ₀)]
    (q : ∀ κ, SlackInstance (K κ) (F κ) (n κ) (t κ)) {a₀ a₁ : Fin (t κ₀)} (hne : a₀ ≠ a₁)
    (hcol : (q κ₀).evalKeys a₀ = (q κ₀).evalKeys a₁)
    (hWithin : ∀ adv : SlackAdversary K F (fun _ => Unit) n t,
      adv.choose κ₀ = pure (q κ₀, ()) →
      (∀ u, adv.distinguish κ₀ () u = pure (decide (u a₀ = u a₁))) → Within κ₀ r₀ adv)
    (hε : ε κ₀ r₀ < 1 - (Fintype.card (F κ₀) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (slackEvalRealGame O Rinv) slackEvalIdealGame Within ε := by
  let pred : (Fin (t κ₀) → F κ₀) → Bool := fun u => decide (u a₀ = u a₁)
  have hreal : slackEvalRealGame O Rinv (slackPredAdversary q κ₀ pred) κ₀ = PMF.pure true := by
    simp only [slackEvalRealGame, slackPredAdversary, pmf_norm, ↓reduceDIte]
    exact PMF.bind_eq_pure_of_forall_mem_support fun P _ => congrArg PMF.pure (by simp [pred, hcol])
  have hideal := ideal_slack_update_le q pred a₁ fun f s₁ hs₁ s₂ hs₂ => by
    simp only [Set.mem_ofPred_eq, pred, decide_eq_true_eq, Function.update_of_ne hne,
      Function.update_self] at hs₁ hs₂
    exact hs₁.symm.trans hs₂
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le hreal hideal
    (hWithin _ rfl fun u => by simp only [slackPredAdversary, ↓reduceDIte, pred]) hε

private theorem vandermonde_zero_eval_relation {F : Type*} [Field F] {n : ℕ}
    {keys : Fin n → F} (hinj : Function.Injective keys) {P : Fin (n + 1) → F}
    (hP : (vandermondeOKVS F (n + 1)).rowMatrix keys *ᵥ P = 0) {x₀ x₁ : F}
    (hx₀ : x₀ ∉ Set.range keys) :
    (vandermondeOKVS F (n + 1)).decode P x₁ * (∏ i : Fin n, (x₀ - keys i)) =
      (vandermondeOKVS F (n + 1)).decode P x₀ * (∏ i : Fin n, (x₁ - keys i)) := by
  classical
  let p : Polynomial F := ∑ j : Fin (n + 1), Polynomial.C (P j) * Polynomial.X ^ j.val
  let b : Polynomial F := ∏ i : Fin n, (Polynomial.X - Polynomial.C (keys i))
  let g : Polynomial F :=
    p * Polynomial.C (∏ i : Fin n, (x₀ - keys i)) - Polynomial.C (p.eval x₀) * b
  have hev (y : F) : (vandermondeOKVS F (n + 1)).decode P y = p.eval y := by
    simp only [LinearOKVS.decode, vandermondeOKVS, dotProduct, p, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hg0 : g = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g
      (insert x₀ (Finset.univ.image keys)) (fun x hx => ?_) ?_
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [g, b, Polynomial.eval_prod]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have hpi : p.eval (keys i) = 0 := (hev (keys i)).symm.trans (congrFun hP i)
        have hbi : b.eval (keys i) = 0 := by
          simp only [b, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
        simp [g, hpi, hbi]
    · have hnot : x₀ ∉ Finset.univ.image keys := by simpa using hx₀
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
      nat_degree [g, p, b]
  have hev1 := congrArg (Polynomial.eval x₁) hg0
  simp only [g, b, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_zero, sub_eq_zero, ← hev] at hev1
  exact hev1

/-- **Insufficient-slack separation (`m = n + 1`):** for `vandermondeOKVS` at `m = n + 1`
encoding `0` with right inverse `Rinv`, any two evaluation indices `a₀ ≠ a₁` with
`evalKeys a₀ ∉ Set.range keys` (and `a₁` unconstrained) are distinguishable via a fixed linear
relation with advantage `1 - |F|⁻¹`. -/
theorem not_indistinguishableWithin_slackEvalGame_vandermonde_insufficientSlack
    {F Resource : Type*} {n t : ℕ → ℕ} [Field F] [Fintype F] [DecidableEq F]
    (Rinv : ∀ κ, (Fin (n κ) → F) → Matrix (Fin (n κ + 1)) (Fin (n κ)) F)
    (Within : ℕ → Resource → SlackAdversary (fun _ => F) (fun _ => F) (fun _ => Unit) n t → Prop)
    (ε : ℕ → Resource → ℝ≥0) {κ₀ : ℕ} {r₀ : Resource} (q : ∀ κ, SlackInstance F F (n κ) (t κ))
    (hvals : (q κ₀).vals = 0)
    (hR : (vandermondeOKVS F (n κ₀ + 1)).rowMatrix (q κ₀).keys * Rinv κ₀ (q κ₀).keys = 1)
    {a₀ a₁ : Fin (t κ₀)} (hne : a₀ ≠ a₁) (hx₀ : (q κ₀).evalKeys a₀ ∉ Set.range (q κ₀).keys)
    (hWithin : ∀ adv : SlackAdversary (fun _ => F) (fun _ => F) (fun _ => Unit) n t,
      adv.choose κ₀ = pure (q κ₀, ()) →
      (∀ u, adv.distinguish κ₀ () u = pure (decide
        (u a₁ * (∏ i : Fin (n κ₀), ((q κ₀).evalKeys a₀ - (q κ₀).keys i)) =
          u a₀ * (∏ i : Fin (n κ₀), ((q κ₀).evalKeys a₁ - (q κ₀).keys i))))) →
      Within κ₀ r₀ adv)
    (hε : ε κ₀ r₀ < 1 - (Fintype.card F : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (slackEvalRealGame (fun κ => vandermondeOKVS F (n κ + 1)) Rinv) slackEvalIdealGame Within
      ε := by
  let c₀ : F := ∏ i : Fin (n κ₀), ((q κ₀).evalKeys a₀ - (q κ₀).keys i)
  let pred : (Fin (t κ₀) → F) → Bool := fun u =>
    decide (u a₁ * c₀ = u a₀ * ∏ i : Fin (n κ₀), ((q κ₀).evalKeys a₁ - (q κ₀).keys i))
  have hc₀ : c₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => hx₀ ⟨i, h.symm⟩
  have hinj : Function.Injective (q κ₀).keys := fun i j hij => by_contra fun hne => by
    have heq : ((vandermondeOKVS F (n κ₀ + 1)).rowMatrix (q κ₀).keys *
        Rinv κ₀ (q κ₀).keys) i i =
        ((vandermondeOKVS F (n κ₀ + 1)).rowMatrix (q κ₀).keys *
        Rinv κ₀ (q κ₀).keys) j i := by
      simp only [Matrix.mul_apply, LinearOKVS.rowMatrix_apply, hij]
    rw [hR, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at heq
    exact one_ne_zero heq
  have hreal : slackEvalRealGame (fun κ => vandermondeOKVS F (n κ + 1)) Rinv
      (slackPredAdversary q κ₀ pred) κ₀ = PMF.pure true := by
    simp only [slackEvalRealGame, slackPredAdversary, pmf_norm, ↓reduceDIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun P hP => congrArg PMF.pure ?_
    have hmul : ((vandermondeOKVS F (n κ₀ + 1)).rowMatrix (q κ₀).keys) *ᵥ P = 0 := by
      simpa only [hvals] using (mem_support_encodeDist_iff hR (q κ₀).vals P).1 hP
    simp [pred, c₀, vandermonde_zero_eval_relation hinj hmul hx₀]
  have hideal := ideal_slack_update_le q pred a₁ fun f s₁ hs₁ s₂ hs₂ => by
    simp only [Set.mem_ofPred_eq, pred, decide_eq_true_eq, Function.update_self,
      Function.update_of_ne hne] at hs₁ hs₂
    exact mul_right_cancel₀ hc₀ (hs₁.trans hs₂.symm)
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le hreal hideal
    (hWithin _ rfl fun u => by simp only [slackPredAdversary, ↓reduceDIte, pred, c₀]) hε

end Slack

end Cslib.Crypto.OKVS

end
