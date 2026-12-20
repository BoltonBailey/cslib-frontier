/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.CCA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security and Tightness of the Half-Block PRP Encryption Scheme

This module lifts the security and impossibility results of
`CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP.lean` and
`CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP/CCA.lean` to concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements:

* **Unconditional ideal Strong-PRP CCA bound (`halfBlockCipher_ideal_indistinguishableWithin`):**
  every `Q`-query CCA adversary sees an ideal strong PRP bound of
  `Q.choose 2 * 2⁻ⁿ + 2 * Q.choose 2 * 2⁻²ⁿ` under `Game.WithinQueries`.
* **Conditional Strong-PRP → IND-CCA2 step helper (`#4088`, `#5285`, `#5293`, `#11120`):**
  `halfBlockCipher_cca_indistinguishableWithin_of_reduction_le` is a **conditional algebraic
  reduction step helper** taking an explicit reduction-admissibility hypothesis `hred`, with no
  encoded TM/Word-RAM running-time or `#5285` description-size certificate. In particular, under
  `#5285`, instantiating `Within` / `WithinPRP` with unbounded-description computational classes
  (such as `IsOraclePPT`, `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not by
  itself yield satisfiable computational bounds or an asymptotic adversary schedule.
* **Zero-query ciphertext-unforgeability budget (`isQueryBounded_allOnesForger`):**
  `F.allOnesForger` makes `0` external encryption queries (pairing with parent
  `BlockCipher.eval_encForgeGame_halfBlockCipher_allOnesForger`).
* **Unconditional `q`-query nonce-collision CCA2 attack (`halfBlockRepeatNonceAdv`):**
  a uniform oracle-PPT (`IsOraclePPT encBool`) `q`-query chosen-ciphertext distinguisher (using
  only `q n` encryption queries) achieves exact CCA advantage `1 - (1 - 2⁻ⁿ) ^ (q n - 1)` for
  every block cipher `F` (`1 ≤ n`, `1 ≤ q n`). At `q n = 2`, its advantage equals `2⁻ⁿ`,
  matching the leading `Q.choose 2 * 2⁻ⁿ` term of `halfBlockCipher_ideal_indistinguishableWithin`.
  Compose with `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt` to refute concrete bounds.

## Main definitions

* `Cslib.Crypto.halfBlockRepeatNonceAdv`: `q n`-query encryption-only nonce-collision CCA
  distinguisher against `BlockCipher.halfBlockCipher`.

## Main results

* `Cslib.Crypto.halfBlockCipher_ideal_indistinguishableWithin`: unconditional ideal Strong-PRP CCA
  bound under `Game.WithinQueries`.
* `Cslib.Crypto.halfBlockCipher_cca_indistinguishableWithin_of_reduction_le`: conditional
  Strong-PRP → IND-CCA2 reduction step helper.
* `Cslib.Crypto.isQueryBounded_allOnesForger`: zero-query budget for `BlockCipher.allOnesForger`.
* `Cslib.Crypto.isQueryBounded_halfBlockRepeatNonceAdv`,
  `Cslib.Crypto.isOraclePPT_halfBlockRepeatNonceAdv`,
  `Cslib.Crypto.advantage_ccaGame_halfBlockCipher_repeatNonceAdv`,
  `Cslib.Crypto.halfBlockCipher_repeatNonce_twoQueries_eq`: query/PPT certificates, exact
  `q`-query nonce-collision CCA advantage, and `q = 2` tightness witness.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.13, Exercise 9.12(a) (p. 394) and Section 9.2.3, remark after Theorem 9.1 (p. 363).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, Exercises 5.8 and 5.9
  (p. 165)][KatzLindell2020].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section IdealAndConditional

/-- **Unconditional ideal Strong-PRP CCA bound:** against an ideal random permutation on `2 * n`-bit
blocks, any CCA adversary making at most `Q` oracle queries has distinguishing advantage at most
`Q.choose 2 * 2⁻ⁿ + 2 * Q.choose 2 * 2⁻²ⁿ`. -/
theorem halfBlockCipher_ideal_indistinguishableWithin :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary false adv) n))
      (fun adv n => ProbComp.eval
        (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary true adv) n))
      Game.WithinQueries
      (fun n Q =>
        (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2) := by
  intro n Q adv hw
  exact NNReal.coe_le_coe.mp <| by
    simpa using advantage_strongPRPIdealGame_ccaToStrongPRPAdversary_le adv n Q hw

/-- **Conditional Strong-PRP → IND-CCA2 step helper (`#4088`, `#5285`, `#11120`):** given a
concrete Strong-PRP bound `(WithinPRP, ε)` for `F`, a query budget `qBound n r`, and a resource map
`mapRes` embedding `ccaToStrongPRPAdversary bit adv` into `WithinPRP`,
`(F.halfBlockCipher hblock).ccaGame` is concretely `Within`-indistinguishable with loss
`2 * ε n (mapRes n r) + q.choose 2 * 2⁻ⁿ + 2 * q.choose 2 * 2⁻²ⁿ`. Under `#5285`, instantiating
`Within` or `WithinPRP` with unbounded-description computational classes (such as `IsOraclePPT`,
`Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not yield satisfiable computational
bounds or an asymptotic adversary schedule. -/
theorem halfBlockCipher_cca_indistinguishableWithin_of_reduction_le
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {Resource ResourcePRP : Type*}
    (Within : ℕ → Resource → CCAAdversary → Prop)
    (qBound : ℕ → Resource → ℕ)
    {WithinPRP : ℕ → ResourcePRP → StrongPRPDistinguisher → Prop}
    (mapRes : ℕ → Resource → ResourcePRP)
    {ε : ℕ → ResourcePRP → ℝ≥0}
    (hq : ∀ n r adv, Within n r adv → Game.WithinQueries n (qBound n r) adv)
    (hred : ∀ n r adv bit, Within n r adv →
      WithinPRP n (mapRes n r) (ccaToStrongPRPAdversary bit adv))
    (hprp : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (F.strongPRPRealGame adv n))
      (fun adv n => ProbComp.eval (strongPRPIdealGame F.blockLen adv n))
      WithinPRP ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true n))
      Within
      (fun n r =>
        2 * ε n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2) := by
  intro n r adv hw
  have hcca := F.advantage_ccaGame_halfBlockCipher_le hblock adv n (qBound n r) (hq n r adv hw)
  have hbit (bit : Bool) : (Game.advantage
      (ProbComp.eval (F.strongPRPRealGame (ccaToStrongPRPAdversary bit adv) n))
      (ProbComp.eval (strongPRPIdealGame F.blockLen (ccaToStrongPRPAdversary bit adv) n)) :
        ℝ) ≤ ε n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hprp n _ _ (hred n r adv bit hw))
  refine NNReal.coe_le_coe.mp (hcca.trans ?_)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow]
  linarith [hbit false, hbit true]

end IdealAndConditional

section ZeroQueryEncForge

/-- `F.allOnesForger` issues `0` external encryption queries. -/
theorem isQueryBounded_allOnesForger (F : BlockCipher) (n : ℕ) (aux : List Bool) :
    (F.allOnesForger n aux).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

end ZeroQueryEncForge

section RepeatNonceAttack

private def repeatNoncePair (n : ℕ) (diffSecond : Bool) : List Bool :=
  encProd encBits encBits
    (List.replicate n false, if diffSecond then List.replicate n true else List.replicate n false)

private def repeatNonceLoop (n : ℕ) (c0 : List Bool) (m : ℕ) (hit : Bool) :
    FunctionOracleComp Bool Bool :=
  OracleComp.iterate m
    (fun acc => do
      let c ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n true)
      return acc || (c == c0))
    hit

/-- Explicit `q n`-query CCA distinguisher against `BlockCipher.halfBlockCipher`: when `1 ≤ q n`,
it encrypts `(0ⁿ, 0ⁿ)` once to record `c0` and then queries `(0ⁿ, 1ⁿ)` `q n - 1` times, outputting
`true` iff any subsequent reply collides with `c0` (making `0` decryption queries). -/
def halfBlockRepeatNonceAdv (q : ℕ → ℕ) : CCAAdversary :=
  fun n _ =>
    match q n with
    | 0 => pure false
    | m + 1 => do
      let c0 ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n false)
      repeatNonceLoop n c0 m false

private theorem isQueryBounded_repeatNonceLoop (n : ℕ) (c0 : List Bool) (m : ℕ) (hit : Bool) :
    (repeatNonceLoop n c0 m hit).IsQueryBounded m := by
  induction m generalizing hit with
  | zero => exact .pure hit 0
  | succ m ih =>
    rw [repeatNonceLoop, OracleComp.iterate_succ_bind]
    exact ((ProbOracleComp.isCostBounded_query_map_bind (n := 0) fun _ => .pure _ 0).bind
      fun _ => ih _).mono (by omega)

/-- `halfBlockRepeatNonceAdv q` issues at most `q n` oracle queries on every input `(n, aux)`. -/
theorem isQueryBounded_halfBlockRepeatNonceAdv (q : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (halfBlockRepeatNonceAdv q n aux).IsQueryBounded (q n) := by
  unfold halfBlockRepeatNonceAdv
  cases q n with
  | zero => exact .pure false 0
  | succ m =>
    exact ProbOracleComp.isCostBounded_query_map_bind fun c0 =>
      isQueryBounded_repeatNonceLoop n c0 m false

/-- Whenever `q : ℕ → ℕ` is computable in polynomial time, `halfBlockRepeatNonceAdv q` is a
uniform strict oracle-PPT adversary (`IsOraclePPT encBool`). -/
theorem isOraclePPT_halfBlockRepeatNonceAdv {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) :
    IsOraclePPT encBool (halfBlockRepeatNonceAdv q) := by
  have hloop : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBool
      (fun pair => repeatNonceLoop pair.1.1 pair.2 (q pair.1.1 - 1) false) := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth (by fun_prop) (by fun_prop)
      (by dsimp only [repeatNoncePair]; ppt) (growth := fun _ => 2) (.const 2)
      fun _ state next _ => by cases next <;> cases state <;> decide
  have hfirst : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun inp : ℕ × List Bool => List.take (2 * inp.1) <$>
        ProbOracleComp.query (false, repeatNoncePair inp.1 false)) := by
    dsimp only [repeatNoncePair]
    ppt
  refine ((IsOraclePPTOn.cond (by fun_prop : ComputableInPolyTime
      (fun inp : ℕ × List Bool => decide (0 < q inp.1)) (encProd encUnary encBits) encBool)
    (hfirst.bind_with (second := fun inp c0 => repeatNonceLoop inp.1 c0 (q inp.1 - 1) false) hloop)
    (by ppt : IsOraclePPTOn (encProd encUnary encBits) encBool fun _ => pure false)).congr
      fun inp => ?_).isOraclePPT
  unfold halfBlockRepeatNonceAdv
  cases q inp.1 <;> simp

private theorem halfBlock_encrypt_inj (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {n : ℕ} {b1 b2 : Bool} {k r r0 : List Bool} (hk : k.length = F.keyLen n) (hr : r.length = n)
    (hr0 : r0.length = n)
    (heq : F.encrypt n k (r ++ List.replicate n b1) =
      F.encrypt n k (r0 ++ List.replicate n b2)) :
    r ++ List.replicate n b1 = r0 ++ List.replicate n b2 := by
  have hl {r : List Bool} {b : Bool} (h : r.length = n) :
      (r ++ List.replicate n b).length = F.blockLen n := by
    simp only [List.length_append, List.length_replicate, hblock n, h]
    omega
  have hdec := congrArg (F.decrypt n k) heq
  rwa [F.decrypt_encrypt n k _ hk (hl hr), F.decrypt_encrypt n k _ hk (hl hr0)] at hdec

private theorem halfBlock_encrypt_false_ne_true (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} (hn : 1 ≤ n)
    {k r r0 : List Bool} (hk : k.length = F.keyLen n) (hr : r.length = n) (hr0 : r0.length = n) :
    F.encrypt n k (r ++ List.replicate n true) ≠ F.encrypt n k (r0 ++ List.replicate n false) := by
  intro heq
  have hdrop := congrArg (List.drop n) (halfBlock_encrypt_inj F hblock hk hr hr0 heq)
  rw [List.drop_left' hr, List.drop_left' hr0] at hdrop
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [List.replicate_succ, List.replicate_succ] at hdrop
  simp at hdrop

private theorem halfBlock_take_encrypt (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {n : ℕ} {k r msg : List Bool} (hk : k.length = F.keyLen n) (hr : r.length = n)
    (hmsg : msg.length = n) :
    List.take (2 * n) (F.encrypt n k (r ++ msg)) = F.encrypt n k (r ++ msg) :=
  List.take_of_length_le (by
    rw [F.length_encrypt n k _ hk (by simp [hblock n, hr, hmsg]; omega), hblock n])

private theorem runWith_repeatNonce_query (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {n : ℕ} {k : List Bool} (hk : k.length = F.keyLen n) (bit diffSecond : Bool)
    (qs : List (List Bool)) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k bit q s))
      (List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n diffSecond)) qs =
      (PMF.uniformOfFintype (Fin n → Bool)).map fun f =>
        let c := F.encrypt n k (List.ofFn f ++ List.replicate n (bit && diffSecond))
        (c, c :: qs) := by
  have hlen :
      (if diffSecond then List.replicate n true else List.replicate n false).length = n := by
    cases diffSecond <;> simp
  have hsel : (if bit then (if diffSecond then List.replicate n true else List.replicate n false)
      else List.replicate n false) = List.replicate n (bit && diffSecond) := by
    cases bit <;> cases diffSecond <;> rfl
  simp only [BlockCipher.halfBlockCipher, SymmetricCipher.ccaOracle, repeatNoncePair,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    hlen, hsel, List.length_replicate, beq_self_eq_true, Bool.and_self, Bool.false_eq_true,
    ↓reduceIte, BitString.eval_sampleList, BitString.uniformList, runWith_norm, pmf_norm,
    halfBlock_take_encrypt F hblock hk List.length_ofFn List.length_replicate]
  rfl

private theorem runWith_repeatNonce_ccaTrue_false (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} (hn : 1 ≤ n)
    {k r0 : List Bool} (hk : k.length = F.keyLen n) (hr0 : r0.length = n)
    (m : ℕ) (qs : List (List Bool)) :
    ∀ p ∈ (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k true q s))
        (repeatNonceLoop n (F.encrypt n k (r0 ++ List.replicate n false)) m false) qs).support,
      p.1 = false := by
  induction m generalizing qs with
  | zero =>
    intro p hp
    supp_cases hp [repeatNonceLoop, OracleComp.iterate_zero, runWith_norm]
    rfl
  | succ m ih =>
    intro p hp
    rw [repeatNonceLoop, OracleComp.iterate_succ_bind] at hp
    simp only [runWith_norm, runWith_repeatNonce_query F hblock hk true true,
      Bool.and_self, pmf_norm] at hp
    supp_cases hp with ⟨f, hp'⟩
    have hbeq : (F.encrypt n k (List.ofFn f ++ List.replicate n true) ==
        F.encrypt n k (r0 ++ List.replicate n false)) = false :=
      beq_false_of_ne (halfBlock_encrypt_false_ne_true F hblock hn hk List.length_ofFn hr0)
    simp only [hbeq, Bool.or_false] at hp'
    exact ih _ _ hp'

private theorem eval_ccaGame_halfBlockCipher_repeatNonceAdv_true
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q n) :
    ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) true n) =
      PMF.pure false := by
  cases hqm : q n with
  | zero => omega
  | succ m =>
    rw [SymmetricCipher.ccaGame, halfBlockRepeatNonceAdv, hqm,
      show (F.halfBlockCipher hblock).keyGen n = BitString.sampleList (F.keyLen n) from rfl]
    simp only [BitString.eval_sampleList, BitString.uniformList,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
    rw [runWith_repeatNonce_query F hblock List.length_ofFn true false]
    simp only [Bool.and_false, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun f0 _ =>
      (PMF.bind_congr_on_support _ _ _ fun p hp =>
        congrArg PMF.pure (runWith_repeatNonce_ccaTrue_false F hblock hn List.length_ofFn
          List.length_ofFn m _ p hp)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)

private theorem runWith_repeatNonce_ccaFalse_true (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} {k : List Bool} (hk : k.length = F.keyLen n)
    (c0 : List Bool) (m : ℕ) (qs : List (List Bool)) :
    ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n c0 m true) qs).map Prod.fst) false = 0 := by
  have hkeep : ∀ m qs p, p ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
      (repeatNonceLoop n c0 m true) qs).support → p.1 = true := by
    intro m
    induction m with
    | zero =>
      intro qs p hp
      supp_cases hp [repeatNonceLoop, OracleComp.iterate_zero, runWith_norm]
      rfl
    | succ m ih =>
      intro qs p hp
      rw [repeatNonceLoop, OracleComp.iterate_succ_bind] at hp
      simp only [runWith_norm, runWith_repeatNonce_query F hblock hk false true,
        Bool.false_and, Bool.true_or, pmf_norm] at hp
      supp_cases hp with ⟨_, hp'⟩
      exact ih _ _ hp'
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  supp_cases hmem with ⟨p, hp, hpf⟩
  exact Bool.false_ne_true (hpf.symm.trans (hkeep m qs p hp))

private theorem runWith_repeatNonce_ccaFalse_miss (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} {k : List Bool} (hk : k.length = F.keyLen n)
    (f0 : Fin n → Bool) (m : ℕ) (qs : List (List Bool)) :
    ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n (F.encrypt n k (List.ofFn f0 ++ List.replicate n false)) m false)
        qs).map Prod.fst) false =
      ((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m := by
  induction m generalizing qs with
  | zero => simp [repeatNonceLoop, OracleComp.iterate_zero, runWith_norm]
  | succ m ih =>
    let c0 := F.encrypt n k (List.ofFn f0 ++ List.replicate n false)
    have hiter : repeatNonceLoop n c0 (m + 1) false =
        (do
          let c ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n true)
          return false || (c == c0)) >>= repeatNonceLoop n c0 m :=
      OracleComp.iterate_succ_bind _ _ _
    change ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n c0 (m + 1) false) qs).map Prod.fst) false = _
    rw [hiter]
    simp only [runWith_norm, runWith_repeatNonce_query F hblock hk false true,
      Bool.false_and, Bool.false_or, pmf_norm, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f0)]
    have hhit : ((2 : ℝ≥0∞) ^ n)⁻¹ * ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n c0 m (c0 == c0)) (c0 :: qs)).map Prod.fst) false = 0 := by
      simp only [beq_self_eq_true, runWith_repeatNonce_ccaFalse_true F hblock hk c0 m, mul_zero]
    have hmiss : ∀ f ∈ Finset.univ.erase f0,
        ((2 : ℝ≥0∞) ^ n)⁻¹ * ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
          (repeatNonceLoop n c0 m (F.encrypt n k (List.ofFn f ++ List.replicate n false) ==
            c0)) (F.encrypt n k (List.ofFn f ++ List.replicate n false) :: qs)).map Prod.fst)
          false = ((2 : ℝ≥0∞) ^ n)⁻¹ * ((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m := by
      intro f hf
      have hne : F.encrypt n k (List.ofFn f ++ List.replicate n false) ≠ c0 := fun heq =>
        (Finset.mem_erase.mp hf).1 (List.ofFn_injective (List.append_cancel_right
          (halfBlock_encrypt_inj F hblock hk List.length_ofFn List.length_ofFn heq)))
      rw [beq_false_of_ne hne, ih]
    have hne : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    rw [hhit, zero_add, Finset.sum_congr rfl hmiss, ← Finset.sum_mul, pow_succ']
    congr 1
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ f0), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.natCast_sub (2 ^ n) 1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr hne),
      ENNReal.mul_inv_cancel hne (by finiteness), one_mul]
    simp [ENNReal.coe_sub, ENNReal.coe_inv (pow_ne_zero n two_ne_zero)]

private theorem eval_ccaGame_halfBlockCipher_repeatNonceAdv_false
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hq : 1 ≤ q n) :
    ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n) false =
      (((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) ^ (q n - 1) : ℝ≥0) : ℝ≥0∞) := by
  cases hqm : q n with
  | zero => omega
  | succ m =>
    rw [SymmetricCipher.ccaGame, halfBlockRepeatNonceAdv, hqm,
      show (F.halfBlockCipher hblock).keyGen n = BitString.sampleList (F.keyLen n) from rfl]
    simp only [Nat.add_sub_cancel, BitString.eval_sampleList, BitString.uniformList,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind, pmf_norm]
    refine Probability.PMF.bind_apply_of_forall _ fun k => ?_
    rw [runWith_repeatNonce_query F hblock List.length_ofFn false false]
    simp only [Bool.false_and, pmf_norm]
    refine Probability.PMF.bind_apply_of_forall _ fun f0 => ?_
    rw [ENNReal.coe_pow]
    exact runWith_repeatNonce_ccaFalse_miss F hblock List.length_ofFn f0 m _

/-- **Exact `q n`-query nonce-collision CCA2 advantage against `halfBlockCipher`:** for every
block cipher `F`, `1 ≤ n`, and `1 ≤ q n`, `halfBlockRepeatNonceAdv q` distinguishes `bit = false`
from `bit = true` with exact advantage `1 - (1 - 2⁻ⁿ) ^ (q n - 1)`. -/
theorem advantage_ccaGame_halfBlockCipher_repeatNonceAdv
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q n) :
    Game.advantage
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n))
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) true n)) =
      1 - (1 - ((2 : ℝ≥0) ^ n)⁻¹) ^ (q n - 1) := by
  rw [eval_ccaGame_halfBlockCipher_repeatNonceAdv_true F hblock q hn hq,
    Game.advantage_pure_false, eq_tsub_of_add_eq (Game.succProbability_add_failProbability _),
    Game.failProbability, eval_ccaGame_halfBlockCipher_repeatNonceAdv_false F hblock q hq,
    ENNReal.toNNReal_coe]

/-- At `q n = 2` (`1 ≤ n`), `halfBlockRepeatNonceAdv q` attains exact advantage `2⁻ⁿ`, proving
tightness of the leading `(Q.choose 2) * 2⁻ⁿ` term in
`halfBlockCipher_ideal_indistinguishableWithin`. -/
theorem halfBlockCipher_repeatNonce_twoQueries_eq
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hq : q n = 2) :
    Game.advantage
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n))
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) true n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [advantage_ccaGame_halfBlockCipher_repeatNonceAdv F hblock q hn (by omega), hq]
  have hle : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  simp [tsub_tsub_cancel_of_le hle]

end RepeatNonceAttack

end Cslib.Crypto
