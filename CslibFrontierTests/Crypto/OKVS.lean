/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.OKVS.Concrete
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete witnesses for Linear OKVS, PaXoS Peeling, and Matched Sparse OKVS

Non-vacuity, computational `decide`, and quantitative witnesses over `ZMod 11` exercising:
* `Cslib.Crypto.OKVS.vandermondeOKVS_surjective`,
* `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective` and concrete `peelingEncode` evaluation,
* `Cslib.Crypto.OKVS.mem_support_encodeDist_iff` on an explicit right-invertible `3 × 4` matrix,
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching` (unfolded from an external
  `module` client without `import all`) and `Cslib.Crypto.OKVS.sparseOKVS_failProb_le`,
* concrete-security games, positive instantiations, exact attainment, and sharpness separations in
  `CslibFrontier.Crypto.Primitives.OKVS.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OKVS

open Matrix Cslib.Crypto.OKVS Cslib.Probability
open scoped ENNReal

private local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! ### 1. Polynomial OKVS and PaXoS peeling witnesses -/

/-- The rate-one polynomial OKVS over `ZMod 11` encodes arbitrary values at the keys `2, 5, 7`. -/
example : Function.Surjective ((vandermondeOKVS (ZMod 11) 3).rowMatrix ![2, 5, 7]).mulVec :=
  vandermondeOKVS_surjective (by decide)

/-- A `3 × 4` peelable PaXoS matrix over `ZMod 11` (rate `3 / 4`). -/
private def paxosExampleMatrix : Matrix (Fin 3) (Fin 4) (ZMod 11) :=
  !![1, 0, 0, 3; 2, 5, 0, 1; 0, 4, 6, 0]

/-- A peeling order of `paxosExampleMatrix`. -/
private def paxosExamplePeeling : PeelingOrder paxosExampleMatrix where
  σ := Equiv.refl _
  π := Fin.castSuccEmb
  diag_ne_zero := by decide
  upper_eq_zero := by decide

example : Function.Surjective paxosExampleMatrix.mulVec :=
  paxosExamplePeeling.peelable_surjective

/-- Concrete evaluation of `peelingEncode` on `![1, 2, 3]` yields `![1, 0, 6, 0]` over
`ZMod 11`. -/
example : paxosExamplePeeling.peelingEncode ![1, 2, 3] = ![1, 0, 6, 0] := by
  have h5 : (5 : ZMod 11)⁻¹ = 9 := ZMod.inv_eq_of_mul_eq_one 11 5 9 (by decide)
  have h6 : (6 : ZMod 11)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 11 6 2 (by decide)
  have hc0 : paxosExamplePeeling.coeff ![1, 2, 3] 0 = 1 := by
    rw [PeelingOrder.coeff_eq, Finset.sum_eq_zero (fun ⟨_, hj⟩ _ => absurd hj (Fin.not_lt_zero _))]
    change (1 - 0 : ZMod 11) / 1 = 1
    simp
  have hc1 : paxosExamplePeeling.coeff ![1, 2, 3] 1 = 0 := by
    rw [PeelingOrder.coeff_eq, Finset.sum_eq_single ⟨0, by decide⟩]
    · simp only [hc0, div_eq_mul_inv]
      change (2 - 2 * 1 : ZMod 11) * (5 : ZMod 11)⁻¹ = 0
      rw [h5]; decide
    · rintro ⟨j, hj⟩ _ hne
      exact absurd (Subtype.ext (Fin.ext (Nat.lt_one_iff.mp hj))) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc2 : paxosExamplePeeling.coeff ![1, 2, 3] 2 = 6 := by
    rw [PeelingOrder.coeff_eq]
    have hsum : ∑ j : {j : Fin 3 // j < 2},
        paxosExampleMatrix (paxosExamplePeeling.σ 2)
          (paxosExamplePeeling.π (paxosExamplePeeling.σ j)) *
          paxosExamplePeeling.coeff ![1, 2, 3] j = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ => ?_
      fin_cases j
      · change (0 : ZMod 11) * _ = 0; simp
      · change _ * paxosExamplePeeling.coeff ![1, 2, 3] 1 = 0; rw [hc1, mul_zero]
      · exact absurd hj (by decide)
    rw [hsum, div_eq_mul_inv]
    change (3 - 0 : ZMod 11) * (6 : ZMod 11)⁻¹ = 6
    rw [h6]; decide
  ext j
  simp only [PeelingOrder.peelingEncode, Finset.sum_apply, Fin.sum_univ_three, hc0, hc1, hc2]
  fin_cases j <;> decide

/-- Explicit right inverse of `paxosExampleMatrix` over `ZMod 11`, showing the concrete affine
fiber support of `encodeDist` contains `![1, 0, 6, 0]` for target `![1, 2, 3]`. -/
private def paxosExampleRightInv : Matrix (Fin 4) (Fin 3) (ZMod 11) :=
  !![1, 0, 0; 4, 9, 0; 1, 5, 2; 0, 0, 0]

example : ![1, 0, 6, 0] ∈
    (encodeDist paxosExampleMatrix paxosExampleRightInv ![1, 2, 3]).support :=
  (mem_support_encodeDist_iff (by decide : paxosExampleMatrix * paxosExampleRightInv = 1)
    ![1, 2, 3] ![1, 0, 6, 0]).2 (by decide)

/-! ### 2. Matched sparse OKVS witnesses -/

/-- A concrete `2`-key, `3`-slot sparse support map with a left-perfect matching. -/
private def sparseExampleConfig : Fin 2 → Finset (Fin 3) :=
  ![{0, 1}, {1, 2}]

private theorem sparseExampleConfig_matching : HasLeftPerfectMatching sparseExampleConfig :=
  ⟨![0, 2], by decide, by decide⟩

/-- The rank-failure probability of `sparseExampleConfig` over `ZMod 11` is at most `2 / 11`
(stated directly on `PMF.toOuterMeasure` from an external `module` client). -/
example :
    (PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).toOuterMeasure
        {w | ¬ Function.Surjective (sparseMatrix sparseExampleConfig w).mulVec} ≤ 2 / 11 := by
  have h := sparseFailProb_le_of_hasLeftPerfectMatching (F := ZMod 11)
    sparseExampleConfig sparseExampleConfig_matching
  simpa [sparseFailProb, ZMod.card] using h

/-- The row matrix of `sparseOKVS` on two distinct keys fails full row rank with probability at
most `2 / 11` over `ZMod 11`. -/
example :
    (PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).toOuterMeasure
        {w | ¬ Function.Surjective
          ((sparseOKVS sparseExampleConfig w).rowMatrix id).mulVec} ≤ 2 / 11 := by
  have h := sparseOKVS_failProb_le (F := ZMod 11) sparseExampleConfig
    (keys := id) Function.injective_id sparseExampleConfig_matching
  simpa [ZMod.card] using h

/-! ### 3. Concrete-security bounds, instantiations, and sharpness separations -/

section ConcreteSecurity

open Cslib Cslib.Crypto
open scoped NNReal

private def vandKeys2 : ∀ _ : ℕ, Fin 2 → ZMod 11 := fun _ => ![1, 2]

private noncomputable def vandRinv23 :
    ∀ _ : ℕ, (Fin 2 → ZMod 11) → Matrix (Fin 3) (Fin 2) (ZMod 11) :=
  fun _ ks => rightInvOrZero ((vandermondeOKVS (ZMod 11) 3).rowMatrix ks)

private def paxosOKVS : LinearOKVS (Fin 3) (ZMod 11) 4 where
  row k := paxosExampleMatrix k

private theorem half_lt_one_sub_inv_eleven :
    (1 / 2 : ℝ≥0) < 1 - (Fintype.card (ZMod 11) : ℝ≥0)⁻¹ := by
  have h : (11 : ℝ≥0)⁻¹ < (2 : ℝ≥0)⁻¹ :=
    (inv_lt_inv₀ (Nat.cast_pos.mpr (by decide : 0 < 11))
      (Nat.cast_pos.mpr (by decide : 0 < 2))).mpr (by exact_mod_cast (by decide : 2 < 11))
  rw [ZMod.card, lt_tsub_iff_left, one_div]
  exact (add_lt_add_left h (2 : ℝ≥0)⁻¹).trans_eq (by rw [← one_div, add_halves])

/-- `encodeDist` instantiates to `0`-error obliviousness over `ZMod 11`. -/
example :
    Game.IndistinguishableWithin
        (obliviousGame
          (fun κ ks => encodeDist ((vandermondeOKVS (ZMod 11) 3).rowMatrix ks) (vandRinv23 κ ks))
          (fun _ _ => PMF.uniformOfFintype (Fin 2 → ZMod 11)))
        obliviousIdealGame
        (fun (_ : ℕ) (_ : Unit) (_ : ObliviousAdversary (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => Unit) (fun _ => 2) (fun _ => 3)) => True)
        (fun _ _ => 0) :=
  indistinguishableWithin_obliviousGame_encodeDist _ _ _

/-- Fixed target values break store obliviousness with advantage `1 - 11⁻¹ > 1 / 2` over `ZMod 11`.
-/
example :
    ¬ Game.IndistinguishableWithin
        (obliviousGame
          (fun κ ks =>
            encodeDist ((vandermondeOKVS (ZMod 11) 2).rowMatrix ks)
              (rightInvOrZero ((vandermondeOKVS (ZMod 11) 2).rowMatrix (vandKeys2 κ))))
          (fun _ _ => PMF.pure ![3, 5]))
        obliviousIdealGame
        (fun (κ : ℕ) (_ : Unit) (adv : ObliviousAdversary (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => Unit) (fun _ => 2) (fun _ => 2)) =>
          κ = 0 ∧ adv.chooseKeys 0 = pure (vandKeys2 0, ()) ∧ ∀ P, adv.distinguish 0 () P =
            pure (decide ((vandermondeOKVS (ZMod 11) 2).decode P (vandKeys2 0 0) = 3)))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hR : (vandermondeOKVS (ZMod 11) 2).rowMatrix (vandKeys2 0) *
      rightInvOrZero ((vandermondeOKVS (ZMod 11) 2).rowMatrix (vandKeys2 0)) = 1 :=
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv (by decide) (by omega))
  exact not_indistinguishableWithin_obliviousGame_of_fixed_values
    (fun _ => vandermondeOKVS (ZMod 11) 2)
    (fun κ _ => rightInvOrZero ((vandermondeOKVS (ZMod 11) 2).rowMatrix (vandKeys2 κ)))
    (fun _ _ => PMF.pure ![3, 5]) _ _ (κ₀ := 0) (r₀ := ()) vandKeys2 ![3, 5] 0 rfl hR
    (fun _ hch hdist => ⟨rfl, hch, hdist⟩) half_lt_one_sub_inv_eleven

/-- Deterministic `paxosExamplePeeling.peelingEncode` at rate `3 / 4` leaves slot `3` zero and
breaks obliviousness with advantage `1 - 11⁻¹ > 1 / 2` over `ZMod 11`. -/
example :
    ¬ Game.IndistinguishableWithin
        (obliviousGame (fun _ _ v => PMF.pure (paxosExamplePeeling.peelingEncode v))
          (fun _ _ => PMF.uniformOfFintype (Fin 3 → ZMod 11)))
        obliviousIdealGame
        (fun (_ : ℕ) (_ : Unit) (_ : ObliviousAdversary (fun _ => Fin 3) (fun _ => ZMod 11)
          (fun _ => Unit) (fun _ => 3) (fun _ => 4)) => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_obliviousGame_of_peelingEncode (fun _ => paxosOKVS)
    (fun _ _ v => PMF.pure (paxosExamplePeeling.peelingEncode v)) _ _ (κ₀ := 0) (r₀ := ())
    (fun _ => id) paxosExamplePeeling (fun _ => rfl) (by omega) (fun _ _ _ _ _ => trivial)
    half_lt_one_sub_inv_eleven

/-- Both the general right-inverse bound and `vandermondeOKVS` give `0`-error correctness over
`ZMod 11`, witnessed on a concrete injective query `![1, 4]`. -/
example :
    (let Within : ℕ → Unit →
        (∀ _ : ℕ, ProbComp (EncodeQuery (ZMod 11) (ZMod 11) 2)) → Prop :=
      fun κ _ adv => ∀ q ∈ (ProbComp.eval (adv κ)).support, Function.Injective q.keys
    Game.SuccWithin
      (encodeCorrectnessFailGame (fun _ => vandermondeOKVS (ZMod 11) 3)
        (fun _ ks => rightInvOrZero ((vandermondeOKVS (ZMod 11) 3).rowMatrix ks)))
      Within (fun _ _ => 0) ∧
    Game.SuccWithin
      (encodeCorrectnessFailGame (fun _ => vandermondeOKVS (ZMod 11) 3) vandRinv23)
      (fun κ (_ : Unit) adv => ∀ q ∈ (ProbComp.eval (adv κ)).support,
        (vandermondeOKVS (ZMod 11) 3).rowMatrix q.keys * vandRinv23 κ q.keys = 1)
      (fun _ _ => 0) ∧
    Within 0 () fun _ => pure ⟨![1, 4], ![7, 9]⟩) := by
  refine ⟨succWithin_encodeCorrectnessFailGame_vandermonde (fun _ => by omega) _
      (fun _ _ _ hw q hq => hw q hq),
    succWithin_encodeCorrectnessFailGame _ _ _ (fun _ _ _ hw q hq => hw q hq), ?_⟩
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
  rintro _ rfl
  decide

/-- Colliding keys break `encodeCorrectnessFailGame` with probability `1 > 1 / 2`. -/
example :
    ¬ Game.SuccWithin
        (encodeCorrectnessFailGame (fun _ => vandermondeOKVS (ZMod 11) 3) vandRinv23)
        (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, ProbComp (EncodeQuery (ZMod 11) (ZMod 11) 2)) =>
          True)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_encodeCorrectnessFailGame_of_colliding_keys _ _ _ _ (κ₀ := 0) (r₀ := ())
    (fun _ _ => (1 : ZMod 11)) (by decide : (0 : Fin 2) ≠ 1) rfl trivial (half_lt_self one_pos)

/-- Matched `sparseExampleConfig` satisfies `Game.SuccWithin (2 / 11)` over `ZMod 11`, witnessed
on `id`, and achieves `1 / 11` exactly at `n = 1` with singleton support. -/
example :
    (let Within : ℕ → Unit → (∀ _ : ℕ, ProbComp (Fin 2 → Fin 2)) → Prop :=
      fun κ _ adv => ∀ ks ∈ (ProbComp.eval (adv κ)).support,
        Function.Injective ks ∧ HasLeftPerfectMatching (sparseExampleConfig ∘ ks)
    Game.SuccWithin (sparseRankFailGame (fun _ => ZMod 11) (fun _ => sparseExampleConfig))
      Within (fun _ _ => (2 : ℝ≥0) / 11) ∧
    Within 0 () (fun _ => pure id) ∧
    Game.succProbability (sparseRankFailGame (fun _ => ZMod 11) (n := fun _ => 1)
      (fun _ (_ : Fin 1) => ({0} : Finset (Fin 3)))
      (fun _ => pure (fun _ => (0 : Fin 1))) 0) = (11 : ℝ≥0)⁻¹) := by
  refine ⟨succWithin_sparseRankFailGame _ _ _ (fun _ _ _ hw ks hks => hw ks hks), ?_, ?_⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
    rintro _ rfl
    exact ⟨Function.injective_id, sparseExampleConfig_matching⟩
  · simpa [ZMod.card] using succProbability_sparseRankFailGame_singleton_eq
      (fun _ => ZMod 11) (fun _ (_ : Fin 1) => ({0} : Finset (Fin 3)))
      (n := fun _ => 1) (m := fun _ => 3) (κ := 0) rfl (fun _ _ => 0) 0 0 rfl rfl

/-- Colliding keys, small key space (`|Fin 11| < 12`), and empty support each break
`sparseRankFailGame` with probability `1 > 1 / 2`. -/
example :
    ¬ Game.SuccWithin
        (sparseRankFailGame (fun _ => ZMod 11) (n := fun _ => 2) (fun _ => sparseExampleConfig))
        (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, ProbComp (Fin 2 → Fin 2)) => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (sparseRankFailGame (fun _ => ZMod 11) (n := fun _ => 12)
          (fun _ (_ : Fin 11) => ({0} : Finset (Fin 12))))
        (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, ProbComp (Fin 12 → Fin 11)) => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (sparseRankFailGame (fun _ => ZMod 11) (n := fun _ => 1)
          (fun _ (_ : Fin 1) => (∅ : Finset (Fin 3))))
        (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, ProbComp (Fin 1 → Fin 1)) => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_succWithin_sparseRankFailGame_of_colliding_keys _ _ _ _ (κ₀ := 0) (r₀ := ())
      (fun _ _ => (0 : Fin 2)) (by decide : (0 : Fin 2) ≠ 1) rfl trivial (half_lt_self one_pos),
   not_succWithin_sparseRankFailGame_of_card_lt _ _ _ _ (κ₀ := 0) (r₀ := ())
      (fun _ i => Fin.ofNat 11 i.val) (by simp) trivial (half_lt_self one_pos),
   not_succWithin_sparseRankFailGame_of_empty_support _ _ _ _ (κ₀ := 0) (r₀ := ())
      (fun _ _ => (0 : Fin 1)) 0 rfl trivial (half_lt_self one_pos)⟩

/-- `vandermondeOKVS` achieves `0`-error joint slack uniformity at `(n = 2, t = 2, m = 4)` and
`0`-error constant-encoded slack uniformity at `(n = 2, t = 2, m = 3)`. -/
example :
    (let q₀ : SlackInstance (ZMod 11) (ZMod 11) 2 2 := ⟨![1, 2], ![5, 8], ![3, 4]⟩
    let Within₂ : ℕ → Unit →
        SlackAdversary (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => Unit)
          (fun _ => 2) (fun _ => 2) → Prop :=
      fun κ _ adv => ∀ q st, (q, st) ∈ (ProbComp.eval (adv.choose κ)).support →
        Function.Injective q.evalKeys ∧ ∀ a, q.evalKeys a ∉ Set.range q.keys
    let q₁ : SlackInstance (ZMod 11) (ZMod 11) 2 2 := ⟨![1, 2], 0, ![1, 3]⟩
    Game.IndistinguishableWithin
      (slackEvalRealGame (fun _ => vandermondeOKVS (ZMod 11) 4)
        (fun _ ks => rightInvOrZero ((vandermondeOKVS (ZMod 11) 4).rowMatrix ks)))
      slackEvalIdealGame Within₂ (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (slackEvalRealGame (fun _ => vandermondeOKVS (ZMod 11) 4)
        (fun _ ks => rightInvOrZero ((vandermondeOKVS (ZMod 11) 4).rowMatrix ks)))
      slackEvalIdealGame
      (fun κ (_ : Unit) (adv : SlackAdversary (fun _ => ZMod 11) (fun _ => ZMod 11)
        (fun _ => Unit) (fun _ => 2) (fun _ => 2)) =>
        ∀ q st, (q, st) ∈ (ProbComp.eval (adv.choose κ)).support →
          (vandermondeOKVS (ZMod 11) 4).RowsOutsideSpan q.keys q.evalKeys)
      (fun _ _ => 0) ∧
    Within₂ 0 ()
      { choose := fun _ => pure (q₀, ()), distinguish := fun _ _ u => pure (decide (u 0 = 0)) } ∧
    Game.IndistinguishableWithin
      (slackConstEvalRealGame (fun _ => vandermondeOKVS (ZMod 11) 3) vandRinv23)
      slackEvalIdealGame
      (fun (κ : ℕ) (_ : Unit) adv =>
        κ = 0 ∧ adv = { choose := fun _ => pure (q₁, ()), distinguish := fun _ _ _ => pure true })
      (fun _ _ => 0)) := by
  refine ⟨indistinguishableWithin_slackEvalGame_vandermonde _ (fun _ => by omega) _
      (fun _ _ _ hw q st hmem => hw q st hmem),
    indistinguishableWithin_slackEvalGame _ _ _ (fun _ _ _ hw q st hmem => hw q st hmem),
    ?_, ?_⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨by decide, by decide⟩
  · refine indistinguishableWithin_slackConstEvalGame _ _ _ ?_
    intro κ _ adv ⟨hκ, hadv⟩ q st hmem
    subst hκ
    rw [hadv] at hmem
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    refine ⟨mul_rightInvOrZero (vandermondeOKVS_exists_rightInv (by decide) (by omega)), 0, 0,
      rfl, vandermondeOKVS_rowsOutsideSpan ?_ ?_ ?_⟩
    · have hcard : Fintype.card {a : Fin 2 // a ≠ 0} = 1 := by decide
      omega
    · have hsub : Subsingleton {a : Fin 2 // a ≠ 0} := ⟨by decide⟩
      intro a b _
      exact hsub.elim a b
    · rintro ⟨a, ha⟩ ⟨i, hi⟩
      revert a i ha hi
      decide

/-- Rate `1` (`m = n = 2`), colliding `evalKeys`, and insufficient slack (`m = 3, t = 2`) each
break `slackEvalRealGame` vs `slackEvalIdealGame` with advantage `1 - 11⁻¹ > 1 / 2`. -/
example :
    ¬ Game.IndistinguishableWithin
        (slackEvalRealGame (fun _ => vandermondeOKVS (ZMod 11) 2)
          (fun _ ks => rightInvOrZero ((vandermondeOKVS (ZMod 11) 2).rowMatrix ks)))
        slackEvalIdealGame
        (fun (_ : ℕ) (_ : Unit) (_ : SlackAdversary (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => Unit) (fun _ => 2) (fun _ => 1)) => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (slackEvalRealGame (fun _ => vandermondeOKVS (ZMod 11) 4)
          (fun _ ks => rightInvOrZero ((vandermondeOKVS (ZMod 11) 4).rowMatrix ks)))
        slackEvalIdealGame
        (fun (_ : ℕ) (_ : Unit) (_ : SlackAdversary (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => Unit) (fun _ => 2) (fun _ => 2)) => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (slackEvalRealGame (fun _ => vandermondeOKVS (ZMod 11) 3) vandRinv23)
        slackEvalIdealGame
        (fun (_ : ℕ) (_ : Unit) (_ : SlackAdversary (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => Unit) (fun _ => 2) (fun _ => 2)) => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hlt : (1 / 2 : ℝ≥0) < 1 - (Fintype.card (ZMod 11) : ℝ≥0)⁻¹ :=
    half_lt_one_sub_inv_eleven
  have hR2 : (vandermondeOKVS (ZMod 11) 2).rowMatrix ![1, 2] *
      rightInvOrZero ((vandermondeOKVS (ZMod 11) 2).rowMatrix ![1, 2]) = 1 :=
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv (by decide) (by omega))
  have hR3 : (vandermondeOKVS (ZMod 11) 3).rowMatrix ![1, 2] * vandRinv23 0 ![1, 2] = 1 :=
    mul_rightInvOrZero (vandermondeOKVS_exists_rightInv (by decide) (by omega))
  refine ⟨?_, ?_, ?_⟩
  · exact not_indistinguishableWithin_slackEvalGame_vandermonde_rateOne _ _ _ (κ₀ := 0)
      (r₀ := ()) (fun _ => ⟨![1, 2], 0, ![3]⟩) rfl hR2 0 (fun _ _ _ => trivial) hlt
  · exact not_indistinguishableWithin_slackEvalGame_of_colliding_evalKeys _ _ _ _ (κ₀ := 0)
      (r₀ := ()) (fun _ => ⟨![1, 2], 0, ![3, 3]⟩) (by decide : (0 : Fin 2) ≠ 1) rfl
      (fun _ _ _ => trivial) hlt
  · exact not_indistinguishableWithin_slackEvalGame_vandermonde_insufficientSlack _ _ _ (κ₀ := 0)
      (r₀ := ()) (fun _ => ⟨![1, 2], 0, ![3, 4]⟩) rfl hR3 (a₀ := 0) (a₁ := 1)
      (by decide) (by decide) (fun _ _ _ => trivial) hlt

end ConcreteSecurity

end CslibFrontierTests.Crypto.OKVS
