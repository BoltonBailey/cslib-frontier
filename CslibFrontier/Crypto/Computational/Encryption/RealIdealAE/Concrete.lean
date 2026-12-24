/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Concrete
import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop

/-!
# One-encryption-query concrete security and Shannon barrier for real-or-ideal AE

Query-bounded concrete counterparts of the equivalence between real-or-ideal authenticated
encryption (`aeRealGame` vs `aeIdealGame`) and chosen-ciphertext security (`ccaGame`) plus
ciphertext integrity (`ciGame`) in `CslibFrontier.Crypto.Computational.Encryption.RealIdealAE`.

Because `AEWithinQueries` and `Game.WithinQueries` bound oracle call counts without bounding
runtime or finite-control description size, multi-encryption-query transfers over arbitrary
`(Qe, Qd)` collapse for every `SymmetricCipher` whose supported keys at parameter `n` have length
`keyLen n ≤ n`: the `(2, 0)`-query Shannon key-enumeration distinguisher
`aeTwoQueryKeyEnumDist E keyLen` achieves advantage at least `1 - 1 / 2 ^ n`, forcing
`1 ≤ 2 * εAE n (q, 0)` for `1 ≤ n` and `(3 : ℝ≥0) / 2 ≤ 2 * εAE n (q, 0)` (strictly exceeding `1`)
for `2 ≤ n` at every `2 ≤ q` (`realIdealAE_queries_cpa_cca_collapse`).

Accordingly, the query-only transfers here are scoped to the non-collapsing one-encryption-query
regime (`AEWithinOneEncQuery n qd := AEWithinQueries n (1, qd)` and `Game.WithinQueries n 1`),
where information-theoretic one-time AE constructions such as `otpLinearHashCipher` achieve
strictly sub-unit concrete bounds across all four transfers. Uniform strict-PPT multi-query
computational equivalence lives in `CslibFrontier.Crypto.Computational.Encryption.RealIdealAE`.

## Main definitions

* `Cslib.Crypto.AEWithinOneEncQuery`: `AEWithinQueries` restricted to at most `1` encryption query
  and `qd` decryption queries.
* `Cslib.Crypto.aeTwoQueryKeyEnumDist`: `(2, 0)`-query Shannon key-enumeration distinguisher
  against `aeRealGame` vs `aeIdealGame`.

## Main results

* `Cslib.Crypto.aeWithinQueries_aeToCCAAdversary`,
  `Cslib.Crypto.aeWithinQueries_cpaToAEAdversary`,
  `Cslib.Crypto.aeWithinQueries_ciToAEAdversary`: `AEWithinQueries` budgets of the three
  reductions.
* `Cslib.Crypto.realIdealAE_indistinguishableWithin_oneEncQuery`: one-encryption-query `INDCCA`
  and `CiphertextIntegrity` bounds give a one-encryption-query real/ideal bound with loss `qd` on
  the CI error.
* `Cslib.Crypto.cpa_indistinguishableWithin_oneQuery`,
  `Cslib.Crypto.ci_succWithin_oneQuery`,
  `Cslib.Crypto.cca_indistinguishableWithin_oneEncQuery`: one-encryption-query real/ideal bounds
  give `1`-query `INDCPA`, `1`-query `CiphertextIntegrity`, and `(1, qd)`-query `INDCCA` bounds.
* `Cslib.Crypto.aeWithinQueries_aeTwoQueryKeyEnumDist`,
  `Cslib.Crypto.eval_aeRealGame_aeTwoQueryKeyEnumDist`,
  `Cslib.Crypto.succProbability_aeIdealGame_aeTwoQueryKeyEnumDist_le`,
  `Cslib.Crypto.advantage_aeTwoQueryKeyEnumDist_ge`,
  `Cslib.Crypto.not_realIdealAE_indistinguishableWithin_queries_of_lt`,
  `Cslib.Crypto.realIdealAE_queries_cpa_cca_collapse`: `(2, 0)`-query Shannon key-enumeration
  lower bound and collapse of unbounded-encryption-query `AEWithinQueries` bounds.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1
  (Definitions 5.2-5.4 and Theorem 5.5, pp. 151-153).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 9.1 and 9.2.2-9.2.3 (printed pp. 357-365).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Query budgets of the reductions -/

/-- Separate encryption/decryption query budget restricted to at most `1` encryption query and
`qd` decryption queries on empty auxiliary input at security parameter `n`. -/
abbrev AEWithinOneEncQuery (n qd : ℕ) (adversary : CCAAdversary) : Prop :=
  AEWithinQueries n (1, qd) adversary

/-- `aeToCCAAdversary` preserves `AEWithinQueries`. -/
theorem aeWithinQueries_aeToCCAAdversary (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : CCAAdversary} {n : ℕ} {r : ℕ × ℕ}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.1,
    SymmetricCipher.isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.2⟩

/-- `cpaToAEAdversary` satisfies `AEWithinQueries n (Qe, 0)` whenever `adversary` makes at most
`Qe` CPA queries. -/
theorem aeWithinQueries_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 0) (SymmetricCipher.cpaToAEAdversary ctBound bit adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_cpaToAEAdversary ctBound bit [] hq,
    SymmetricCipher.isDecryptionQueryBounded_cpaToAEAdversary ctBound bit adversary n []⟩

/-- `ciToAEAdversary` satisfies `AEWithinQueries n (Qe, 1)` whenever `adversary` makes at most `Qe`
CI encryption queries. -/
theorem aeWithinQueries_ciToAEAdversary (ctBound : ℕ → ℕ)
    {adversary : CIAdversary} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 1) (SymmetricCipher.ciToAEAdversary ctBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_ciToAEAdversary ctBound [] hq,
    SymmetricCipher.isDecryptionQueryBounded_ciToAEAdversary ctBound adversary n []⟩

/-! ### One-encryption-query concrete transfers -/

/-- Concrete one-encryption-query `(1, qd)` forward transfer from `INDCCA` and
`CiphertextIntegrity` to `RealIdealAE`. A `(1, qd)` real/ideal adversary reduces to a `(1, qd)`
CCA adversary and `qd` CI adversaries making at most `1` encryption query each. -/
theorem realIdealAE_indistinguishableWithin_oneEncQuery
    (E : SymmetricCipher) {εCCA : ℕ → ℕ → ℝ≥0} {εCI : ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinOneEncQuery εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun n (_ : Unit) adversary => Game.WithinQueries n 1 adversary) (fun n _ => εCI n)) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinOneEncQuery (fun n qd => εCCA n qd + (qd : ℝ≥0) * εCI n) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  intro n qd adversary hadv
  let B := SymmetricCipher.aeToCCAAdversary ctBound decBound adversary
  have hsum := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => qd) B true n
    (SymmetricCipher.isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2)
    (hctBound n)
  have hterm : ∀ j ∈ Finset.range qd, (Game.succProbability (ProbComp.eval
      (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true B) n)) : ℝ) ≤
      εCI n := fun j _ => NNReal.coe_le_coe.mpr (hCI n () _
    (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded ctBound j
      true B n [] (SymmetricCipher.isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound []
        hadv.1)))
  have hci : ∑ j ∈ Finset.range qd, (Game.succProbability (ProbComp.eval
      (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true B) n)) : ℝ) ≤
      (qd : ℝ) * εCI n := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have htri : (Game.advantage (ProbComp.eval (E.aeRealGame adversary n))
      (ProbComp.eval (E.aeIdealGame adversary n)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (E.ccaGame B false n))
        (ProbComp.eval (E.ccaGame B true n)) : ℝ) +
      ∑ j ∈ Finset.range qd, (Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true B) n)) : ℝ) := by
    rw [← E.eval_ccaGame_aeToCCAAdversary ctBound decBound adversary n (hctBound n) (hdecBound n),
      ← E.eval_ccaRejectGame_aeToCCAAdversary ctBound decBound adversary n (hctBound n)]
    game_trans [ProbComp.eval (E.ccaGame B true n)] using [le_rfl, hsum]
  exact_mod_cast htri.trans
    (add_le_add (NNReal.coe_le_coe.mpr (hCCA n qd B (aeWithinQueries_aeToCCAAdversary ctBound
      decBound hadv))) hci)

/-- Concrete one-query `RealIdealAE → INDCPA` transfer (`(1, 0)` AE queries, `2 * εAE n 0` loss). -/
theorem cpa_indistinguishableWithin_oneQuery
    (E : SymmetricCipher) {εAE : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinOneEncQuery εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      (fun n (_ : Unit) adversary => Game.WithinQueries n 1 adversary)
      (fun n _ => 2 * εAE n 0) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n _ adversary hq
  have hAE' := fun bit => hAE n 0 _ (aeWithinQueries_cpaToAEAdversary ctBound bit hq)
  exact (E.advantage_cpaGame_le_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)).trans
    ((add_le_add (hAE' false) (hAE' true)).trans_eq (two_mul _).symm)

/-- Concrete one-query `RealIdealAE → CiphertextIntegrity` transfer (`(1, 1)` AE queries). -/
theorem ci_succWithin_oneQuery
    (E : SymmetricCipher) {εAE : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinOneEncQuery εAE) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      (fun n (_ : Unit) adversary => Game.WithinQueries n 1 adversary)
      (fun n _ => εAE n 1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n _ adversary hq
  rw [E.succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)]
  exact hAE n 1 _ (aeWithinQueries_ciToAEAdversary ctBound hq)

/-- Concrete one-encryption-query `RealIdealAE → INDCCA` transfer: a `(1, qd)` CCA adversary loses
`2 * εAE n 0` for the CPA hop and `εAE n 1` per decryption index in each world. -/
theorem cca_indistinguishableWithin_oneEncQuery
    (E : SymmetricCipher) {εAE : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinOneEncQuery εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinOneEncQuery (fun n qd => 2 * εAE n 0 + 2 * (qd : ℝ≥0) * εAE n 1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hCPA := cpa_indistinguishableWithin_oneQuery E hAE
  have hCI := ci_succWithin_oneQuery E hAE
  intro n qd adv hadv
  have hcpa := NNReal.coe_le_coe.mpr (hCPA n () _
    (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded
      ctBound adv n [] hadv.1))
  have hci (bit : Bool) : ∑ j ∈ Finset.range qd,
      (Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j bit adv) n)) : ℝ) ≤
      (qd : ℝ) * (εAE n 1 : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range qd) fun j _ => NNReal.coe_le_coe.mpr (hCI n () _
        (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded
          ctBound j bit adv n [] hadv.1))
  refine NNReal.coe_le_coe.mp ((E.advantage_ccaGame_le_sum ctBound (fun _ => qd) adv n hadv.2
    (hctBound n)).trans ?_)
  have hle := add_le_add (add_le_add (hci false) hcpa) (hci true)
  exact hle.trans_eq (by push_cast; ring)

/-! ### Multi-encryption-query Shannon key-enumeration collapse -/

/-- `(2, 0)`-query Shannon key-enumeration distinguisher against `aeRealGame` vs `aeIdealGame`:
samples a uniform `2 * n`-bit word `m`, issues encryption queries on `m.take n` and `m.drop n`
with `0` decryption queries, and checks whether some `keyLen n`-bit key decrypts both ciphertexts
back to `(m.take n, m.drop n)`. -/
noncomputable def aeTwoQueryKeyEnumDist (E : SymmetricCipher) (keyLen : ℕ → ℕ) : CCAAdversary :=
  fun n _ => do
    let m ← ProbOracleComp.sample (BitString.sampleList (2 * n))
    let ct₁ ← ProbOracleComp.query (false, m.take n)
    let ct₂ ← ProbOracleComp.query (false, m.drop n)
    return decide (∃ kb : BitString (keyLen n),
      E.decrypt n (List.ofFn kb) ct₁ = some (m.take n) ∧
      E.decrypt n (List.ofFn kb) ct₂ = some (m.drop n))

/-- `aeTwoQueryKeyEnumDist E keyLen` satisfies `AEWithinQueries n (q, qd)` for every `2 ≤ q` and
every `qd : ℕ` (including `qd = 0`). -/
theorem aeWithinQueries_aeTwoQueryKeyEnumDist (E : SymmetricCipher) (keyLen : ℕ → ℕ)
    {n q qd : ℕ} (hq : 2 ≤ q) :
    AEWithinQueries n (q, qd) (aeTwoQueryKeyEnumDist E keyLen) := by
  have hcost (w : Bool → ℕ) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => w req.1)
        (aeTwoQueryKeyEnumDist E keyLen n []) (w false + w false) := by
    unfold aeTwoQueryKeyEnumDist
    refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    exact ((ProbOracleComp.isCostBounded_query
        (fun req : Bool × List Bool => w req.1) _).bind fun _ =>
      (ProbOracleComp.isCostBounded_query
        (fun req : Bool × List Bool => w req.1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  exact ⟨(hcost (fun b => if b then 0 else 1)).mono (by simpa using hq),
    (hcost (fun b => if b then 1 else 0)).mono (by simp)⟩

/-- In `E.aeRealGame`, whenever every supported key of `E.keyGen n` has length `keyLen n`,
`aeTwoQueryKeyEnumDist E keyLen` outputs `true` with exact probability `1`. -/
theorem eval_aeRealGame_aeTwoQueryKeyEnumDist (E : SymmetricCipher) (keyLen : ℕ → ℕ) {n : ℕ}
    (hkey : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k.length = keyLen n) :
    ProbComp.eval (E.aeRealGame (aeTwoQueryKeyEnumDist E keyLen) n) = PMF.pure true := by
  simp only [SymmetricCipher.aeRealGame, aeTwoQueryKeyEnumDist, SymmetricCipher.aeRealOracle,
    Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList, runWith_norm, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun m hm => ?_
  have hmLen : m.length = 2 * n := BitString.length_of_mem_support_uniformList hm
  have htake : (m.take n).length = n := by simp [hmLen]; omega
  have hdrop : (m.drop n).length = n := by simp [hmLen]; omega
  simp only [htake, hdrop, beq_self_eq_true, ↓reduceIte, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct₁ hct₁ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct₂ hct₂ => ?_
  have hex : ∃ kb : BitString (keyLen n),
      E.decrypt n (List.ofFn kb) ct₁ = some (m.take n) ∧
      E.decrypt n (List.ofFn kb) ct₂ = some (m.drop n) := by
    refine ⟨BitString.ofList (keyLen n) k, ?_, ?_⟩
    · rw [BitString.ofFn_ofList (hkey k hk)]
      exact E.decrypt_encrypt n k hk (m.take n) htake ct₁ hct₁
    · rw [BitString.ofFn_ofList (hkey k hk)]
      exact E.decrypt_encrypt n k hk (m.drop n) hdrop ct₂ hct₂
  rw [decide_eq_true hex]

/-- In `E.aeIdealGame`, `aeTwoQueryKeyEnumDist E keyLen` accepts with probability at most
`2 ^ keyLen n / 2 ^ (2 * n)`. -/
theorem succProbability_aeIdealGame_aeTwoQueryKeyEnumDist_le (E : SymmetricCipher)
    (keyLen : ℕ → ℕ) (n : ℕ) :
    Game.succProbability (ProbComp.eval (E.aeIdealGame (aeTwoQueryKeyEnumDist E keyLen) n)) ≤
      ((2 : ℝ≥0) ^ keyLen n) / (2 : ℝ≥0) ^ (2 * n) := by
  classical
  open scoped ENNReal in
  refine Game.succProbability_le_iff_apply_true_le.mpr ?_
  simp only [ENNReal.coe_div (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
    ENNReal.coe_pow, ENNReal.coe_ofNat, SymmetricCipher.aeIdealGame, aeTwoQueryKeyEnumDist,
    SymmetricCipher.aeIdealOracle, Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList,
    runWith_norm, pmf_norm]
  refine PMF.bind_apply_le_on_support _ fun k _ => ?_
  let z := List.replicate n false
  let pred (ct₁ ct₂ m : List Bool) : Bool := decide (∃ kb : BitString (keyLen n),
    E.decrypt n (List.ofFn kb) ct₁ = some (m.take n) ∧
    E.decrypt n (List.ofFn kb) ct₂ = some (m.drop n))
  have hswap :
      ((BitString.uniformList (2 * n)).bind fun m =>
        (ProbComp.eval (if (m.take n).length == n then do
            let ct ← E.encrypt n k z; pure (ct, ()) else pure ([], ()))).bind fun a₁ =>
          (ProbComp.eval (if (m.drop n).length == n then do
              let ct ← E.encrypt n k z; pure (ct, ()) else pure ([], ()))).bind fun a₂ =>
            PMF.pure (pred a₁.1 a₂.1 m)) =
      (ProbComp.eval (E.encrypt n k z)).bind (fun ct₁ =>
        (ProbComp.eval (E.encrypt n k z)).bind fun ct₂ =>
          (BitString.uniformList (2 * n)).bind fun m => PMF.pure (pred ct₁ ct₂ m)) := by
    refine (PMF.bind_congr_on_support _ _
      (fun m => (ProbComp.eval (E.encrypt n k z)).bind fun ct₁ =>
        (ProbComp.eval (E.encrypt n k z)).bind fun ct₂ => PMF.pure (pred ct₁ ct₂ m))
      fun m hm => ?_).trans ?_
    · have hmLen : m.length = 2 * n := BitString.length_of_mem_support_uniformList hm
      have htake : (m.take n).length = n := by simp [hmLen]; omega
      have hdrop : (m.drop n).length = n := by simp [hmLen]; omega
      simp only [htake, hdrop, beq_self_eq_true, ↓reduceIte, pmf_norm]
    · rw [PMF.bind_comm]
      exact congrArg _ (funext fun ct₁ => PMF.bind_comm _ _ _)
  rw [hswap]
  refine PMF.bind_apply_le_on_support _ fun ct₁ _ =>
    PMF.bind_apply_le_on_support _ fun ct₂ _ => ?_
  let S : Finset (List Bool) := Finset.univ.image fun kb : BitString (keyLen n) =>
    (E.decrypt n (List.ofFn kb) ct₁).getD [] ++ (E.decrypt n (List.ofFn kb) ct₂).getD []
  have hsub : pred ct₁ ct₂ ⁻¹' {true} ⊆ (S : Set (List Bool)) := by
    intro m hm
    obtain ⟨kb, h₁, h₂⟩ := of_decide_eq_true (Set.mem_singleton_iff.mp hm)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨kb, Finset.mem_univ kb, ?_⟩)
    simp only [h₁, h₂, Option.getD_some, List.take_append_drop]
  have hhit : ((BitString.uniformList (2 * n)).bind fun m => PMF.pure (pred ct₁ ct₂ m)) true ≤
      (S.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (2 * n)) := by
    rw [show ((BitString.uniformList (2 * n)).bind fun m => PMF.pure (pred ct₁ ct₂ m)) =
        (BitString.uniformList (2 * n)).map (pred ct₁ ct₂) from rfl,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact ((BitString.uniformList (2 * n)).toOuterMeasure.mono hsub).trans
      (BitString.toOuterMeasure_uniformList_finset_le (2 * n) S)
  refine hhit.trans ?_
  have hcard : (S.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ keyLen n := by
    exact_mod_cast (Finset.card_image_le.trans_eq (by simp) : S.card ≤ 2 ^ keyLen n)
  rw [mul_one_div]
  gcongr

/-- For every `SymmetricCipher` `E` whose supported keys at parameter `n` have length
`keyLen n ≤ n`, `aeTwoQueryKeyEnumDist E keyLen` achieves real-vs-ideal AE advantage at least
`1 - 1 / 2 ^ n`. -/
theorem advantage_aeTwoQueryKeyEnumDist_ge (E : SymmetricCipher) (keyLen : ℕ → ℕ) {n : ℕ}
    (hkey : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k.length = keyLen n)
    (hlen : keyLen n ≤ n) :
    1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤
      Game.advantage
        (ProbComp.eval (E.aeRealGame (aeTwoQueryKeyEnumDist E keyLen) n))
        (ProbComp.eval (E.aeIdealGame (aeTwoQueryKeyEnumDist E keyLen) n)) := by
  have hideal :
      Game.succProbability (ProbComp.eval (E.aeIdealGame (aeTwoQueryKeyEnumDist E keyLen) n)) ≤
        (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    refine (succProbability_aeIdealGame_aeTwoQueryKeyEnumDist_le E keyLen n).trans ?_
    have hpow : (2 : ℝ≥0) ^ keyLen n ≤ (2 : ℝ≥0) ^ n :=
      pow_le_pow_right₀ (by norm_num) hlen
    have hne : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
    calc ((2 : ℝ≥0) ^ keyLen n) / (2 : ℝ≥0) ^ (2 * n)
        ≤ ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n) := by
          rw [two_mul, pow_add]; gcongr
      _ = (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
          rw [div_mul_eq_div_div, div_self hne]
  exact Game.tsub_le_advantage_of_le
    (by simp [eval_aeRealGame_aeTwoQueryKeyEnumDist E keyLen hkey, Game.succProbability]) hideal

/-- Any unbounded-encryption-query `AEWithinQueries` real/ideal bound strictly below `1 - 1 / 2 ^ n`
at `2 ≤ q` fails for every `SymmetricCipher` whose supported keys at `n` have length `≤ n`. -/
theorem not_realIdealAE_indistinguishableWithin_queries_of_lt
    (E : SymmetricCipher) (keyLen : ℕ → ℕ) {εAE : ℕ → ℕ × ℕ → ℝ≥0} {n q qd : ℕ}
    (hkey : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k.length = keyLen n)
    (hlen : keyLen n ≤ n) (hq : 2 ≤ q) (hε : εAE n (q, qd) < 1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.aeRealGame adversary m))
      (fun adversary m => ProbComp.eval (E.aeIdealGame adversary m))
      AEWithinQueries εAE :=
  Game.IndistinguishableWithin.not_of_lt n (q, qd) (aeTwoQueryKeyEnumDist E keyLen)
    (aeWithinQueries_aeTwoQueryKeyEnumDist E keyLen hq)
    (hε.trans_le (advantage_aeTwoQueryKeyEnumDist_ge E keyLen hkey hlen))

/-- Under an unbounded-encryption-query `AEWithinQueries` premise `hAE`, for every
`SymmetricCipher` whose supported keys at `n` have length `keyLen n ≤ n`, every `2 ≤ q`, and every
`qd : ℕ`, the naive CPA/CCA concrete bounds collapse: `1 ≤ 2 * εAE n (q, 0)` for `1 ≤ n`, and
`(3 : ℝ≥0) / 2 ≤ 2 * εAE n (q, 0) ≤ 2 * εAE n (q, 0) + 2 * qd * εAE n (q, 1)` (strictly above `1`)
for `2 ≤ n`. -/
theorem realIdealAE_queries_cpa_cca_collapse
    (E : SymmetricCipher) (keyLen : ℕ → ℕ) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE)
    {n q : ℕ} (qd : ℕ)
    (hkey : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k.length = keyLen n)
    (hlen : keyLen n ≤ n) (hq : 2 ≤ q) :
    (1 ≤ n → (1 : ℝ≥0) ≤ 2 * εAE n (q, 0)) ∧
      (2 ≤ n → (3 : ℝ≥0) / 2 ≤ 2 * εAE n (q, 0) ∧
        (3 : ℝ≥0) / 2 ≤ 2 * εAE n (q, 0) + 2 * (qd : ℝ≥0) * εAE n (q, 1)) := by
  have hadv : 1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ εAE n (q, 0) :=
    (advantage_aeTwoQueryKeyEnumDist_ge E keyLen hkey hlen).trans
      (hAE n (q, 0) (aeTwoQueryKeyEnumDist E keyLen)
        (aeWithinQueries_aeTwoQueryKeyEnumDist E keyLen hq))
  have hbound (k : ℕ) (c : ℝ≥0) (hk : k ≤ n) (hc : c = 2 * (1 - 1 / (2 : ℝ≥0) ^ k)) :
      c ≤ 2 * εAE n (q, 0) := by
    have hpow : (2 : ℝ≥0) ^ k ≤ (2 : ℝ≥0) ^ n := pow_le_pow_right₀ (by norm_num) hk
    have hdiv : (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ k :=
      one_div_le_one_div_of_le (by positivity) hpow
    rw [hc]
    exact mul_le_mul_of_nonneg_left ((tsub_le_tsub_left hdiv 1).trans hadv) zero_le
  have hhalf : (1 : ℝ≥0) = 2 * (1 - 1 / (2 : ℝ≥0) ^ 1) := by
    apply NNReal.eq
    rw [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_sub (div_le_one_of_le₀ (by norm_num) zero_le)]
    push_cast; norm_num
  have h34 : (3 : ℝ≥0) / 2 = 2 * (1 - 1 / (2 : ℝ≥0) ^ 2) := by
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub (div_le_one_of_le₀ (by norm_num) zero_le)]
    push_cast; norm_num
  refine ⟨fun hn1 => hbound 1 1 hn1 hhalf, fun hn2 => ?_⟩
  have h32 : (3 : ℝ≥0) / 2 ≤ 2 * εAE n (q, 0) := hbound 2 (3 / 2) hn2 h34
  exact ⟨h32, h32.trans le_self_add⟩

/-! ### Non-vacuity and boundary witnesses -/

private theorem eval_ciGame_eq_ciOneTimeGame_of_isQueryBounded_one (E : SymmetricCipher)
    {adversary : CIAdversary} {n : ℕ} (hq : (adversary n []).IsQueryBounded 1) :
    ProbComp.eval (E.ciGame adversary n) = ProbComp.eval (E.ciOneTimeGame adversary n) := by
  simp only [SymmetricCipher.ciGame, SymmetricCipher.ciOneTimeGame,
    ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  have hrun :
      ProbOracleComp.runWith (fun q s => ProbComp.eval (E.ciEncryptionOracle n k q s))
          (adversary n []) [] =
        ProbOracleComp.runWith (fun q s => ProbComp.eval (E.oneTimeCIEncryptionOracle n k q s))
          (adversary n []) [] := by
    simpa only [Prod.map_id, PMF.map_id, id_eq] using
      ProbOracleComp.runWith_map_state_of_budget_invariant
        (fun q s => ProbComp.eval (E.ciEncryptionOracle n k q s))
        (fun q s => ProbComp.eval (E.oneTimeCIEncryptionOracle n k q s))
        id (fun j s => j = 0 → s = []) (fun _ => True) 1
        (fun j q s hj _ hs => by
          obtain rfl : j = 0 := by omega
          obtain rfl : s = [] := hs rfl
          exact ⟨by simp [SymmetricCipher.ciEncryptionOracle,
            SymmetricCipher.oneTimeCIEncryptionOracle, Prod.map_id, PMF.map_id],
            fun _ _ _ h => nomatch h⟩)
        hq (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _) (Nat.zero_add 1).le
        (fun _ => rfl)
  rw [hrun]

private theorem runWith_ccaOracle_eq_oneTime (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (bit : Bool) {α : Type} {prog : FunctionOracleComp Bool α} {rem : ℕ}
    (hq : SymmetricCipher.IsEncryptionQueryBounded prog rem) (hrem : rem ≤ 1)
    {s : List (List Bool)} (hs : rem = 1 → s = []) :
    ProbOracleComp.runWith (fun q st => ProbComp.eval (E.ccaOracle n k bit q st)) prog s =
      ProbOracleComp.runWith (fun q st => ProbComp.eval (E.oneTimeCCAOracle n k bit q st))
        prog s := by
  induction hq generalizing s with
  | pure a _ => simp only [ProbOracleComp.runWith_pure]
  | liftBind q cont rem _ ih =>
    rcases q with m | ⟨isDec, word⟩
    · simp only [Sum.elim_inl, Nat.add_zero] at hrem hs ⊢
      simp only [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind]
      exact congrArg (PMF.bind _) (funext fun x => ih x hrem hs)
    · cases isDec
      · simp only [Sum.elim_inr, Bool.false_eq_true, ↓reduceIte] at hrem hs ⊢
        obtain rfl : rem = 0 := by omega
        obtain rfl : s = [] := hs rfl
        simp only [ProbOracleComp.runWith_bind,
          show OracleComp.query (Sum.inr (false, word)) = ProbOracleComp.query (false, word)
            from rfl,
          ProbOracleComp.runWith_query, SymmetricCipher.ccaOracle,
          SymmetricCipher.oneTimeCCAOracle, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
          Bool.true_and]
        exact PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ _ =>
          ih ans (Nat.zero_le 1) (fun h => nomatch h)
      · simp only [Sum.elim_inr, ↓reduceIte, Nat.add_zero] at hrem hs ⊢
        simp only [ProbOracleComp.runWith_bind,
          show OracleComp.query (Sum.inr (true, word)) = ProbOracleComp.query (true, word)
            from rfl,
          ProbOracleComp.runWith_query, SymmetricCipher.ccaOracle,
          SymmetricCipher.oneTimeCCAOracle, ↓reduceIte]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ hmem => ?_
        have hs' : s' = s := by
          split_ifs at hmem <;>
            exact (Prod.mk.inj (by simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
              using hmem)).2
        exact ih ans hrem (fun h => hs'.trans (hs h))

private theorem eval_ccaGame_eq_ccaOneTimeGame_of_isEncryptionQueryBounded_one
    (E : SymmetricCipher) {adversary : CCAAdversary} {bit : Bool} {n : ℕ}
    (hq : SymmetricCipher.IsEncryptionQueryBounded (adversary n []) 1) :
    ProbComp.eval (E.ccaGame adversary bit n) =
      ProbComp.eval (E.ccaOneTimeGame adversary bit n) := by
  simp only [SymmetricCipher.ccaGame, SymmetricCipher.ccaOneTimeGame,
    ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  rw [runWith_ccaOracle_eq_oneTime E n k bit hq le_rfl (fun _ => rfl)]

/-- Positive non-vacuity witness: on `otpLinearHashCipher id _`, all four one-encryption-query
transfers yield strictly sub-unit concrete bounds at `n = 4` (`3 / 8 < 1` for real/ideal AE at
`qd = 2`, `0 < 1` for `1`-query CPA, `3 / 16 < 1` for `1`-query CI, and `3 / 4 < 1` for `(1, 2)`
CCA). -/
private example :
    let E := otpLinearHashCipher id ComputableInPolyTime.id'
    let εAE : ℕ → ℕ → ℝ≥0 := fun n qd =>
      2 * (qd : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ + (qd : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹
    Game.IndistinguishableWithin
        (fun adv n => ProbComp.eval (E.aeRealGame adv n))
        (fun adv n => ProbComp.eval (E.aeIdealGame adv n))
        AEWithinOneEncQuery εAE ∧
      Game.IndistinguishableWithin
        (fun adv n => ProbComp.eval (E.cpaGame adv false n))
        (fun adv n => ProbComp.eval (E.cpaGame adv true n))
        (fun n (_ : Unit) adv => Game.WithinQueries n 1 adv) (fun n _ => 2 * εAE n 0) ∧
      Game.SuccWithin (fun adv n => ProbComp.eval (E.ciGame adv n))
        (fun n (_ : Unit) adv => Game.WithinQueries n 1 adv) (fun n _ => εAE n 1) ∧
      Game.IndistinguishableWithin
        (fun adv n => ProbComp.eval (E.ccaGame adv false n))
        (fun adv n => ProbComp.eval (E.ccaGame adv true n))
        AEWithinOneEncQuery (fun n qd => 2 * εAE n 0 + 2 * (qd : ℝ≥0) * εAE n 1) ∧
      εAE 4 2 < 1 ∧ 2 * εAE 4 0 < 1 ∧ εAE 4 1 < 1 ∧ 2 * εAE 4 0 + 2 * 2 * εAE 4 1 < 1 := by
  let E := otpLinearHashCipher id ComputableInPolyTime.id'
  have hCCA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n))
      AEWithinOneEncQuery (fun n qd => 2 * (qd : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹) := by
    intro n qd adv hadv
    dsimp only
    rw [eval_ccaGame_eq_ccaOneTimeGame_of_isEncryptionQueryBounded_one E hadv.1,
      eval_ccaGame_eq_ccaOneTimeGame_of_isEncryptionQueryBounded_one E hadv.1]
    exact otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries id _ n (1, qd) adv hadv
  have hCI : Game.SuccWithin (fun adv n => ProbComp.eval (E.ciGame adv n))
      (fun n (_ : Unit) adv => Game.WithinQueries n 1 adv)
      (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) := by
    intro n _ adv hq
    dsimp only
    rw [eval_ciGame_eq_ciOneTimeGame_of_isQueryBounded_one E hq]
    exact otpLinearHashCipher_oneTimeCI_le id _ adv n
  have hAE := realIdealAE_indistinguishableWithin_oneEncQuery E hCCA hCI
  exact ⟨hAE, cpa_indistinguishableWithin_oneQuery E hAE, ci_succWithin_oneQuery E hAE,
    cca_indistinguishableWithin_oneEncQuery E hAE, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Negative boundary witness at `q = 2`: `Encryption.xorSymmetricCipher` has exact key length `n`,
so at `n = 4` and `(q, qd) = (2, 0)` its unbounded `AEWithinQueries` real/ideal bound fails at
`29 / 32 < 15 / 16` and any `AEWithinQueries` bound forces `3 / 2 ≤ 2 * εAE 4 (2, 0)`. -/
private example :
    (¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (Encryption.xorSymmetricCipher.aeRealGame adv m))
      (fun adv m => ProbComp.eval (Encryption.xorSymmetricCipher.aeIdealGame adv m))
      AEWithinQueries (fun _ _ => (29 : ℝ≥0) / 32)) ∧
    ∀ {εAE : ℕ → ℕ × ℕ → ℝ≥0},
      Game.IndistinguishableWithin
        (fun adv m => ProbComp.eval (Encryption.xorSymmetricCipher.aeRealGame adv m))
        (fun adv m => ProbComp.eval (Encryption.xorSymmetricCipher.aeIdealGame adv m))
        AEWithinQueries εAE →
      (3 : ℝ≥0) / 2 ≤ 2 * εAE 4 (2, 0) ∧
        (3 : ℝ≥0) / 2 ≤ 2 * εAE 4 (2, 0) + 2 * (1 : ℝ≥0) * εAE 4 (2, 1) := by
  have hkey : ∀ k ∈ (ProbComp.eval (Encryption.xorSymmetricCipher.keyGen 4)).support,
      k.length = 4 :=
    fun k hk => BitString.length_of_mem_support_uniformList (by
      simpa only [Encryption.xorSymmetricCipher_keyGen, BitString.eval_sampleList] using hk)
  have hlt : ((29 : ℝ≥0) / 32) < 1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ 4 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (div_le_one_of_le₀ (by norm_num) zero_le)]
    push_cast; norm_num
  refine ⟨not_realIdealAE_indistinguishableWithin_queries_of_lt Encryption.xorSymmetricCipher id
      (n := 4) (q := 2) (qd := 0) hkey le_rfl (by omega) hlt,
    fun hAE => by simpa only [Nat.cast_one] using
      (realIdealAE_queries_cpa_cca_collapse Encryption.xorSymmetricCipher id hAE
        (n := 4) (q := 2) 1 hkey le_rfl (by omega)).2 (by omega)⟩

end Cslib.Crypto
