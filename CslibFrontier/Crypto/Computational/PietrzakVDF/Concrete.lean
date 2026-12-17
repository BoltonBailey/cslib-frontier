/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.PietrzakVDF.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `(t, q, ε)` security, `runOracle` transfer, and sharpness for Pietrzak VDF

Original concrete repackaging and `0`-query `N = 15` break over the **novel** assumption
`SignedLowOrderHard` on the full signed-unit quotient `SignedUnit N := (ZMod N)ˣ ⧸ {±1}`
(`CslibFrontier/Crypto/Computational/PietrzakVDF/Security.lean`, distinct from the signed
quadratic-residue subgroup `QR_N^+ = QR_N / {±1}` used in [Pietrzak2019] and
[BonehBunzFisch2018]):

* **Finite-control signed low-order assumption and witness refutation**:
  `WithinSignedLowOrderControl`, `signedLowOrderHard_of_controlWithin`, and
  `not_signedLowOrder_succWithin_of_witness`.
* **Concrete Fiat–Shamir error surface and `< 1` regime criterion**: `encPietrzakFSOutput`,
  `pietrzakFSConcreteError`, and `pietrzakFSConcreteError_lt_one`.
* **Explicit `runOracle` transfer and asymptotic recovery**:
  `succProbability_pietrzakFSGame_le_of_runOracle` and
  `pietrzakFSSoundness_step_of_signedLowOrderControlWithin`.
* **`0`-query modulus-`15` sharpness witness**: `pietrzakZeroQueryMod15Forger`,
  `isQueryBounded_pietrzakZeroQueryMod15Forger`, `isPPT_pietrzakZeroQueryMod15Forger`,
  `succProbability_pietrzakFSGame_zeroQueryMod15_ge`, `not_pietrzakFS_succWithin_const_15`, and
  `not_pietrzakFSSoundness_const_15`.

## Main definitions

* `Cslib.Crypto.PietrzakVDF.WithinSignedLowOrderControl`: finite-control concrete predicate on
  `SignedLowOrderAdversary`.
* `Cslib.Crypto.PietrzakVDF.encPietrzakFSOutput`,
  `Cslib.Crypto.PietrzakVDF.pietrzakFSConcreteError`: output encoding
  `ℕ × ℕ × VdfProof ↪ List Bool` and explicit Fiat–Shamir soundness error
  `(Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO)`.
* `Cslib.Crypto.PietrzakVDF.pietrzakZeroQueryMod15Forger`: `0`-query uniform strict-PPT forger
  breaking `pietrzakFSGame` on modulus `15` for any `1 ≤ rounds n` and `1 ≤ challengeBits n`.

## Main results

* `Cslib.Crypto.PietrzakVDF.signedLowOrderHard_of_controlWithin`,
  `Cslib.Crypto.PietrzakVDF.not_signedLowOrder_succWithin_of_witness`: asymptotic low-order
  recovery from finite-control bounds and witness-based concrete refutation.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSConcreteError_lt_one`: concrete `< 1` regime criterion.
* `Cslib.Crypto.PietrzakVDF.succProbability_pietrzakFSGame_le_of_runOracle`,
  `Cslib.Crypto.PietrzakVDF.pietrzakFSSoundness_step_of_signedLowOrderControlWithin`: explicit
  halting-clock `Adv(A) ≤ f(Adv(B_A))` reduction inequality and asymptotic `PietrzakFSSoundness`
  step over the novel `SignedLowOrderHard` assumption.
* `Cslib.Crypto.PietrzakVDF.succProbability_pietrzakFSGame_zeroQueryMod15_ge`,
  `Cslib.Crypto.PietrzakVDF.not_pietrzakFS_succWithin_const_15`,
  `Cslib.Crypto.PietrzakVDF.not_pietrzakFSSoundness_const_15`: exact `≥ 1 / 2` `0`-query
  forgery on `N = 15` and concrete/asymptotic soundness refutations.

## References

* [K. Pietrzak, *Simple Verifiable Delay Functions*][Pietrzak2019] (metadata checked; full PDF
  not inspected directly; background context for `QR_N^+` VDF, not `SignedLowOrderHard`).
* [D. Boneh, B. Bünz, B. Fisch, *A Survey of Two Verifiable Delay Functions*][BonehBunzFisch2018]
  (metadata checked; full PDF not inspected directly; background context for `QR_N^+` VDF, not
  `SignedLowOrderHard`).
-/

public section

namespace Cslib.Crypto.PietrzakVDF

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Protocols.PietrzakVDF
  Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Finite-control `SignedLowOrderHard` predicate, recovery, and sharpness -/

/-- Finite-control concrete predicate on `SignedLowOrderAdversary` over
`encProd encUnary encNat`. -/
abbrev WithinSignedLowOrderControl (n : ℕ) (B : ControlProfile)
    (adversary : SignedLowOrderAdversary) : Prop :=
  WithinControlProfile (encProd encUnary encNat) (encProd encNat encNat) n B
    fun p => adversary p.1 p.2

/-- Recover asymptotic `SignedLowOrderHard setup` from concrete finite-control
`WithinSignedLowOrderControl` bounds negligible along every polynomially bounded `ControlProfile`.
-/
theorem signedLowOrderHard_of_controlWithin {setup : ℕ → PMF ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLO : Game.SuccWithin (signedLowOrderGame setup) WithinSignedLowOrderControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    SignedLowOrderHard setup := by
  intro adversary hadv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hLO n B adversary (hw n)

/-- Lower bound on `signedLowOrderGame` win probability for any explicit witness `(u, e)` at
modulus `N` under a general modulus distribution `setup`. -/
theorem succProbability_signedLowOrderGame_constWitness_ge (setup : ℕ → PMF ℕ)
    {N u e : ℕ} (hw : isSignedLowOrderSolution N (u, e) = true) (n : ℕ) :
    ((setup n N).toReal).toNNReal ≤
      Game.succProbability (signedLowOrderGame setup (fun _ _ => pure (u, e)) n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  change ENNReal.ofReal (setup n N).toReal ≤ _
  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp only [signedLowOrderGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
  simpa [hw] using
    le_tsum (f := fun N' => setup n N' *
      (if true = isSignedLowOrderSolution N' (u, e) then 1 else 0)) N

/-- Any concrete resource predicate `Within` admitting the constant witness adversary
`fun _ _ => pure (u, e)` at `(n, r)` cannot satisfy `Game.SuccWithin (signedLowOrderGame setup)
Within ε` strictly below `(setup n N).toReal.toNNReal` when `(u, e)` is a valid low-order
witness for `N`. -/
theorem not_signedLowOrder_succWithin_of_witness (setup : ℕ → PMF ℕ) {N u e : ℕ}
    (hwit : isSignedLowOrderSolution N (u, e) = true) {Resource : Type*}
    {Within : ℕ → Resource → SignedLowOrderAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : Within n r (fun _ _ => pure (u, e)))
    (hε : ε n r < ((setup n N).toReal).toNNReal) :
    ¬ Game.SuccWithin (signedLowOrderGame setup) Within ε :=
  Game.SuccWithin.not_of_lt n r (fun _ _ => pure (u, e)) hw
    (lt_of_lt_of_le hε (succProbability_signedLowOrderGame_constWitness_ge setup hwit n))

/-! ### Concrete Fiat–Shamir error surface and `< 1` regime criterion -/

/-- Output `(x, y, proof)` of `PietrzakFSAdversary`: binary input `x` and binary output `y`
(`encNat`, both framed inside the right-nested `encProd`) followed by `proof` (`encVdfProof`). -/
abbrev encPietrzakFSOutput : ℕ × ℕ × VdfProof ↪ List Bool :=
  encProd encNat (encProd encNat encVdfProof)

/-- Concrete Pietrzak Fiat–Shamir soundness error surface for query bound `Q`, challenge width
`w`, and low-order advantage bound `εLO`: `(Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO)`. -/
@[expose] noncomputable def pietrzakFSConcreteError (Q w : ℕ) (εLO : ℝ≥0) : ℝ≥0 :=
  (Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO)

/-- Concrete `< 1` regime criterion for `pietrzakFSConcreteError`: if `2 * Q < 2 ^ w` and
`4 * (Q : ℝ≥0) * εLO < 1`, then `pietrzakFSConcreteError Q w εLO < 1`. -/
theorem pietrzakFSConcreteError_lt_one {Q w : ℕ} {εLO : ℝ≥0}
    (hq : 2 * Q < 2 ^ w) (hε : 4 * (Q : ℝ≥0) * εLO < 1) :
    pietrzakFSConcreteError Q w εLO < 1 := by
  unfold pietrzakFSConcreteError
  have h1 : (Q : ℝ≥0) / 2 ^ w < (1 / 2 : ℝ≥0) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ w), one_div, ← div_eq_inv_mul,
      lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    exact_mod_cast (by omega : Q * 2 < 2 ^ w)
  have h2 : NNReal.sqrt ((Q : ℝ≥0) * εLO) < (1 / 2 : ℝ≥0) := by
    rw [← NNReal.sqrt_sq (1 / 2 : ℝ≥0)]
    refine NNReal.sqrt_lt_sqrt.mpr ?_
    rw [div_pow, one_pow, show (2 : ℝ≥0) ^ 2 = 4 from by norm_num,
      lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 4)]
    simpa only [mul_assoc, mul_comm ((Q : ℝ≥0) * εLO) 4] using hε
  calc
    (Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO) < (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) :=
      add_lt_add h1 h2
    _ = 1 := by norm_num

/-! ### Explicit `runOracle` transfer and asymptotic recovery -/

private theorem queryBound_pietrzakFS_le (setup : ℕ → PMF ℕ) (rounds : ℕ → ℕ)
    (c d n LN : ℕ) (hGroup : ∀ N ∈ (setup n).support, (encNat N).length ≤ LN) :
    ∀ N ∈ (setup n).support,
      c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤
        c * (2 * n + 2 + LN) ^ d + rounds n + 1 := fun N hN => by
  have hNle := hGroup N hN
  have hlen : (encProd encUnary encNat (n, N)).length ≤ 2 * n + 1 + LN := by enc_len
  have hpow := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left
      (by omega : (encProd encUnary encNat (n, N)).length + 1 ≤ 2 * n + 2 + LN) d)
  omega

/-- Explicit oracle-machine concrete Fiat–Shamir reduction inequality: any `PietrzakFSAdversary`
realized via `machine.runOracle` at step schedule `c * (|x| + 1) ^ d` satisfies the concrete error
`pietrzakFSConcreteError (c * (2 * n + 2 + LN) ^ d + rounds n + 1)` relative to the explicit
two-pass forking reduction `pietrzakFSForkingAdversary machine c d rounds challengeBits` over the
novel signed-unit low-order game `signedLowOrderGame`. -/
theorem succProbability_pietrzakFSGame_le_of_runOracle
    {kTM : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM kTM Bool Control Unit)
    (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ)
    (A : PietrzakFSAdversary) (c d n : ℕ) {LN : ℕ}
    (hrun : ∀ n' N' s, ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
        (encPietrzakFSOutput <$> A n' N') s =
      ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
        (machine.runOracle (c * ((encProd encUnary encNat (n', N')).length + 1) ^ d)
          (encProd encUnary encNat (n', N'))) s)
    (hGroup : ∀ N ∈ (setup n).support, (encNat N).length ≤ LN) :
    Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      pietrzakFSConcreteError (c * (2 * n + 2 + LN) ^ d + rounds n + 1)
        (challengeBits n) (Game.succProbability (signedLowOrderGame setup
          (pietrzakFSForkingAdversary machine c d rounds challengeBits) n)) := by
  have hrep : ∀ n' N' s, ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
      (encPietrzakFSOutput <$> A n' N') s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n', N')).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n', N'))) s := fun n' N' s => by
    rw [hrun n' N' s]
    exact machine.runOracle_eq_bind_runCoins (wordHashHandler (challengeBits n')) _ _ s
  have hle := pietrzakFSGame_succProbability_le machine setup rounds challengeBits A c d hrep
    (c * (2 * n + 2 + LN) ^ d + rounds n + 1) n
    (queryBound_pietrzakFS_le setup rounds c d n LN hGroup)
  simpa only [pietrzakFSConcreteError, one_div, ← div_eq_mul_inv] using hle

/-- Asymptotic Fiat–Shamir soundness step recovering `PietrzakFSSoundness setup rounds
challengeBits` from finite-control `WithinSignedLowOrderControl` bounds negligible along every
polynomially bounded `ControlProfile` (original concrete repackaging over the novel assumption
`SignedLowOrderHard` on `SignedUnit N := (ZMod N)ˣ ⧸ {±1}`, not `QR_N^+` from [Pietrzak2019] /
[BonehBunzFisch2018]), by composing `signedLowOrderHard_of_controlWithin` with
`SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard`. -/
theorem pietrzakFSSoundness_step_of_signedLowOrderControlWithin
    {setup : ℕ → PMF ℕ} {rounds challengeBits : ℕ → ℕ}
    {εLO : ℕ → ControlProfile → ℝ≥0}
    (hLO : Game.SuccWithin (signedLowOrderGame setup) WithinSignedLowOrderControl εLO)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εLO n B)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support, (encNat N).length ≤ cN * (n + 1) ^ dN)
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary)
    (hchal_neg : Negligible fun n => (1 : ℝ≥0) / 2 ^ challengeBits n) :
    PietrzakFSSoundness setup rounds challengeBits :=
  (signedLowOrderHard_of_controlWithin hLO hneg).pietrzakFSSoundness_step_of_signedLowOrderHard
    hsetup hrounds hbudget hchal hchal_neg

/-! ### `0`-query modulus-`15` Fiat–Shamir forgery sharpness witness -/

/-- A `0`-query uniform strict-PPT `PietrzakFSAdversary` against modulus `N = 15`: outputs the
false claim `(x, y) = (1, 4)` (`wordEval 15 k 1 = 1 ≠ 4`) with midpoint list
`4 :: replicate (k-1) 1`, passing `wordFSVerify` whenever the round-`0` challenge is odd. -/
@[expose] def pietrzakZeroQueryMod15Forger (rounds : ℕ → ℕ) : PietrzakFSAdversary :=
  fun n _ => pure (1, 4, ⟨4 :: List.replicate (rounds n - 1) 1⟩)

/-- `pietrzakZeroQueryMod15Forger` makes `0` random-oracle queries on every input. -/
theorem isQueryBounded_pietrzakZeroQueryMod15Forger (rounds : ℕ → ℕ) (n N : ℕ) :
    (pietrzakZeroQueryMod15Forger rounds n N).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `pietrzakZeroQueryMod15Forger` is uniformly strict oracle PPT whenever `rounds` is computable
in unary polynomial time. -/
theorem isPPT_pietrzakZeroQueryMod15Forger {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary) :
    (pietrzakZeroQueryMod15Forger rounds).IsOraclePPT := by
  rw [PietrzakFSAdversary.IsOraclePPT]
  realize_ppt [pietrzakZeroQueryMod15Forger]

private theorem signedPow_15_one (r : ℕ) : signedPow 15 1 r = 1 := by
  have hu1 : isSignedUnit 15 1 = true := by decide
  exact signedUnitOf_inj (isSignedUnit_signedPow hu1 r) hu1
    (by rw [signedUnitOf_signedPow hu1 r, signedUnitOf_one (by decide), one_pow])

private theorem signedPow_15_four (r : ℕ) :
    signedPow 15 4 r = if r % 2 = 0 then 1 else 4 := by
  have hu4 : isSignedUnit 15 4 = true := by decide
  have h2 : (signedUnitOf 15 4 hu4) ^ 2 = 1 :=
    (signedUnitOf_signedPow hu4 2).symm.trans
      ((signedUnitOf_congr _ _ (by decide : signedPow 15 4 2 = 1)).trans
        (signedUnitOf_one (by decide : 1 < 15)))
  refine signedUnitOf_inj (isSignedUnit_signedPow hu4 r) (by split_ifs <;> decide) ?_
  rw [signedUnitOf_signedPow hu4 r]
  conv_lhs => rw [← Nat.div_add_mod r 2, pow_add, pow_mul, h2, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · simp [h, (signedUnitOf_one (by decide : 1 < 15)).symm]
  · simp [h]

private theorem wordEval_15_one (k : ℕ) : wordEval 15 k 1 = 1 := by
  have hu1 : isSignedUnit 15 1 = true := by decide
  rw [wordEval, wordIterSquare_eq_signedPow hu1 (2 ^ k)]
  exact signedPow_15_one (2 ^ 2 ^ k)

private theorem ofBits_listOfFn_mod_two {w : ℕ} (hw : 1 ≤ w) (bits : BitString w)
    (hb : bits ⟨0, hw⟩ = true) :
    Turing.MultiTapeTM.ofBits (List.ofFn bits) % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  rw [List.ofFn_succ]
  simp only [Turing.MultiTapeTM.ofBits, List.foldr_cons, Nat.bit]
  have hb0 : bits 0 = true := hb
  simp only [hb0, Bool.cond_true]
  omega

private theorem uniformOfFintype_bit0_eq_half {w : ℕ} (hw : 1 ≤ w) :
    (∑' bits : BitString w,
      if bits ⟨0, hw⟩ = true then PMF.uniformOfFintype (BitString w) bits else 0) =
      (1 : ℝ≥0∞) / 2 := by
  have h := congrArg (· true)
    (Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin w => Bool) ⟨0, hw⟩)
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_two,
    ← one_div] at h
  refine (tsum_congr fun bits => ?_).trans h
  by_cases hb : bits ⟨0, hw⟩ = true <;> simp [hb, eq_comm]

private theorem runWith_wordFSVerifyStep_tail_inv (w k m j x : ℕ)
    (hj : 1 ≤ j) (hjm : j + m ≤ k + 1) (hx : x = 1 ∨ x = 4)
    (c : List (List Bool × BitString w)) :
    ∀ res ∈ (ProbOracleComp.runWith (wordHashHandler w)
        (OracleComp.iterate m (wordFSVerifyStep w 15 ⟨4 :: List.replicate k 1⟩)
          (j, (x, 1))) c).support,
      (res.1.2.1 = 1 ∨ res.1.2.1 = 4) ∧ res.1.2.2 = 1 := by
  induction m generalizing j x c with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff]
    rintro res rfl
    exact ⟨hx, rfl⟩
  | succ m ih =>
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind]
    intro res hres
    supp_cases hres with ⟨⟨st₁, c₁⟩, hstep, htail⟩
    simp only [wordFSVerifyStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] at hstep
    supp_cases hstep with ⟨⟨r, c₂⟩, -, hfold⟩
    rcases hfold with ⟨rfl, rfl⟩
    have hμ : (4 :: List.replicate k 1).getD j 0 = 1 := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp [List.getD_eq_getElem?_getD, show j' < k by omega]
    have hfold_val : (wordFold 15 (x, 1) 1 r).1 ∈ ({1, 4} : Set ℕ) ∧
        (wordFold 15 (x, 1) 1 r).2 = 1 := by
      simp only [wordFold, signedMul, signedPow_15_one, Nat.mul_one, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases hx with rfl | rfl
      · exact ⟨Or.inl (by rw [signedPow_15_one]; decide), by decide⟩
      · rw [signedPow_15_four]; split_ifs <;> exact ⟨by decide, by decide⟩
    dsimp only at htail
    rw [hμ, show wordFold 15 (x, 1) 1 r = ((wordFold 15 (x, 1) 1 r).1, 1) from
      Prod.ext rfl hfold_val.2] at htail
    exact ih (j + 1) _ (by omega) (by omega) hfold_val.1 c₁ res htail

private theorem runWith_wordFSVerify_mod15_tail_one (w k : ℕ) (bits : BitString w) :
    ((ProbOracleComp.runWith (wordHashHandler w)
        (OracleComp.iterate k (wordFSVerifyStep w 15 ⟨4 :: List.replicate k 1⟩) (1, (4, 1)))
        [(encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩, bits)]).bind
      fun a => PMF.pure (decide (a.1.2.2 = signedMul 15 a.1.2.1 a.1.2.1) &&
        decide ((4 : ℕ) ≠ wordEval 15 (k + 1) 1))) true = 1 := by
  refine le_antisymm
    (Probability.PMF.bind_apply_le_on_support _ fun _ _ => by
      simp only [PMF.pure_apply]
      split_ifs <;> simp)
    (Probability.PMF.le_bind_apply_on_support _ fun a ha => ?_)
  obtain ⟨hfx, hfy⟩ := runWith_wordFSVerifyStep_tail_inv w k k 1 4 le_rfl (by omega)
    (Or.inr rfl) _ a ha
  have hdec : decide (a.1.2.2 = signedMul 15 a.1.2.1 a.1.2.1) = true := by
    rcases hfx with h | h <;> rw [hfy, h] <;> decide
  have hne : decide ((4 : ℕ) ≠ wordEval 15 (k + 1) 1) = true := by
    rw [wordEval_15_one]; decide
  simp [hdec, hne]

private theorem wordFSVerify_zeroQueryMod15_ge (w k : ℕ) (hw : 1 ≤ w) :
    ((1 : ℝ≥0∞) / 2) ≤
      ((ProbOracleComp.runWith (wordHashHandler w)
          (wordFSVerify w (k + 1) ⟨15, 1, 4⟩ ⟨4 :: List.replicate k 1⟩) []).bind
        fun (acc, _) => PMF.pure (acc && decide ((4 : ℕ) ≠ wordEval 15 (k + 1) 1))) true := by
  let prf : VdfProof := ⟨4 :: List.replicate k 1⟩
  have hcond : (isSignedUnit 15 1 && isSignedUnit 15 4 &&
      decide (prf.midpoints.length = k + 1) && prf.midpoints.all (isSignedUnit 15)) = true := by
    simp [prf, show isSignedUnit 15 1 = true by decide, show isSignedUnit 15 4 = true by decide]
  rw [wordFSVerify, ite_eq_left_iff.mpr fun h => absurd hcond h, OracleComp.iterate_succ_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
  simp only [wordFSVerifyStep, challengeQueryWord, List.getD_cons_zero,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
    absMod, show min (1 % 15) (15 - 1 % 15) = 1 from by decide,
    show min (4 % 15) (15 - 4 % 15) = 4 from by decide]
  have hq_empty : ProbOracleComp.runWith (wordHashHandler w)
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩)) [] =
      (PMF.uniformOfFintype (BitString w)).map fun bits =>
        (List.ofFn bits, [(encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩, bits)]) := by
    rw [ProbOracleComp.runWith_query]
    change PMF.map (Prod.map List.ofFn id)
      ((Protocols.ROMSignature.oracle (BitString w)
        (encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩)).run []) = _
    rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl, PMF.map_bind]
    simp only [PMF.pure_map, Prod.map_apply, id_eq]
    rfl
  rw [hq_empty]
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
    Prod.map_apply, id_eq]
  change (1 : ℝ≥0∞) / 2 ≤ _
  rw [← uniformOfFintype_bit0_eq_half hw]
  refine tsum_le_tsum fun bits => ?_
  by_cases hb : bits ⟨0, hw⟩ = true
  · simp only [hb, ↓reduceIte]
    have hodd : ofBits ((List.ofFn bits).take w) % 2 = 1 := by
      rw [List.take_of_length_le (by simp)]; exact ofBits_listOfFn_mod_two hw bits hb
    have hfold : wordFold 15 (1, 4) 4 (ofBits ((List.ofFn bits).take w)) = (4, 1) := by
      dsimp only [wordFold]
      rw [signedPow_15_one, signedPow_15_four, ite_eq_right_iff.mpr fun h => absurd h (by omega)]
      decide
    rw [hfold, ← PMF.bind_apply, runWith_wordFSVerify_mod15_tail_one w k bits, mul_one]
  · simp [hb]

/-- For any `1 ≤ rounds n` and `1 ≤ challengeBits n`, `pietrzakZeroQueryMod15Forger rounds` wins
`pietrzakFSGame setup rounds challengeBits` with probability at least
`(1 / 2 : ℝ≥0) * ((setup n 15).toReal).toNNReal`. -/
theorem succProbability_pietrzakFSGame_zeroQueryMod15_ge (setup : ℕ → PMF ℕ)
    (rounds challengeBits : ℕ → ℕ) (n : ℕ)
    (hr : 1 ≤ rounds n) (hw : 1 ≤ challengeBits n) :
    (1 / 2 : ℝ≥0) * ((setup n 15).toReal).toNNReal ≤
      Game.succProbability
        (pietrzakFSGame setup rounds challengeBits (pietrzakZeroQueryMod15Forger rounds) n) := by
  set k := rounds n - 1
  have hk : rounds n = k + 1 := by omega
  have hstep15 := wordFSVerify_zeroQueryMod15_ge (challengeBits n) k hw
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_mul]
  change _ * ENNReal.ofReal (setup n 15).toReal ≤ _
  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp only [pietrzakFSGame, pietrzakZeroQueryMod15Forger, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_apply]
  let f : ℕ → ℝ≥0∞ := fun N => setup n N *
    ∑' a, (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        (wordFSVerify (challengeBits n) (rounds n) ⟨N, 1, 4⟩ ⟨4 :: List.replicate k 1⟩) []) a *
      (PMF.pure (a.1 && decide ((4 : ℕ) ≠ wordEval N (rounds n) 1))) true
  rw [← hk, PMF.bind_apply] at hstep15
  calc
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) * setup n 15 = setup n 15 * ((1 : ℝ≥0∞) / 2) := by
      rw [mul_comm, one_div, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    _ ≤ f 15 := mul_le_mul_of_nonneg_left hstep15 zero_le
    _ ≤ ∑' N, f N := le_tsum f 15

/-- Any concrete resource predicate `Within` admitting `pietrzakZeroQueryMod15Forger rounds` at
`(n, r)` cannot satisfy `Game.SuccWithin (pietrzakFSGame (fun _ => PMF.pure 15) rounds
challengeBits) Within ε` strictly below `1 / 2` when `1 ≤ rounds n` and `1 ≤ challengeBits n`. -/
theorem not_pietrzakFS_succWithin_const_15 {rounds challengeBits : ℕ → ℕ}
    {Resource : Type*} {Within : ℕ → Resource → PietrzakFSAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hr : 1 ≤ rounds n) (hw : 1 ≤ challengeBits n)
    (hadmit : Within n r (pietrzakZeroQueryMod15Forger rounds))
    (hε : ε n r < (1 / 2 : ℝ≥0)) :
    ¬ Game.SuccWithin (pietrzakFSGame (fun _ => PMF.pure 15) rounds challengeBits) Within ε := by
  have hge := succProbability_pietrzakFSGame_zeroQueryMod15_ge (fun _ => PMF.pure 15)
    rounds challengeBits n hr hw
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, Real.toNNReal_one, mul_one] at hge
  exact Game.SuccWithin.not_of_lt n r (pietrzakZeroQueryMod15Forger rounds) hadmit
    (lt_of_lt_of_le hε hge)

/-- Original `0`-query asymptotic `PietrzakFSSoundness` refutation on `fun _ => PMF.pure 15`
whenever `∀ᶠ n in atTop, 1 ≤ rounds n ∧ 1 ≤ challengeBits n` and `rounds` is unary polynomial-time
(demonstrating why the novel `SignedLowOrderHard` assumption on `(ZMod N)ˣ ⧸ {±1}` is needed and
fails on `N = 15`). -/
theorem not_pietrzakFSSoundness_const_15 {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hge : ∀ᶠ n in Filter.atTop, 1 ≤ rounds n ∧ 1 ≤ challengeBits n) :
    ¬ PietrzakFSSoundness (fun _ => PMF.pure 15) rounds challengeBits := by
  intro hSound
  have hneg := hSound (pietrzakZeroQueryMod15Forger rounds)
    (isPPT_pietrzakZeroQueryMod15Forger hrounds)
  have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤
      Game.succProbability (pietrzakFSGame (fun _ => PMF.pure 15) rounds challengeBits
        (pietrzakZeroQueryMod15Forger rounds) n) :=
    hge.mono fun n ⟨hr, hw⟩ => by
      simpa using succProbability_pietrzakFSGame_zeroQueryMod15_ge (fun _ => PMF.pure 15)
        rounds challengeBits n hr hw
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_eventually_le hneg hev)

end Cslib.Crypto.PietrzakVDF
