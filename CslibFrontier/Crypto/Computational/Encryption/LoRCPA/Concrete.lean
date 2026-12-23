/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Multi-Query LoR-CPA Security and Query-Scaling Tightness

This module lifts the Theorem 11.1 hybrid reduction of
`CslibFrontier/Crypto/Computational/Encryption/LoRCPA/FromSingle.lean` ([BonehShoup2023],
§11.3.2, Theorem 11.1) to conditional concrete `Game.IndistinguishableWithin` step helpers, proves
unconditional `0`-query and `1`-query identities, and constructs an explicit `IsPPTOn`
partial-leakage encryption function `(leakyKeyGen, leakyBitEncrypt)` for `gameOn`/`lorGameOn`
(not a decryptable cipher) separating `1`-query semantic security (`≤ 2⁻ᵏ` against unbounded
single-challenge adversaries) from `q`-query LoR-CPA (`1 - (1 - 2⁻ᵏ)^q`).

## Model and scope (`#4088`, `#5285`, `#11120`)

* `lorCPA_indistinguishableWithin_of_cut_reduction_le` and
  `lorCPA_indistinguishableWithin_dyadic_of_reduction_le` are **conditional algebraic concrete
  hybrid step helpers** taking an explicit reduction-admissibility hypothesis (`hcut` / `hred`),
  with no encoded TM/Word-RAM running-time or `#5285` description-size certificate (`#4088`,
  `#5285`, `#5293`, `#11120`). In particular, under `#5285`, instantiating `WithinS` / `WithinL`
  with unbounded-description computational classes (such as `IsPPT`, `IsOraclePPT`,
  `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not by itself yield satisfiable
  computational bounds or an asymptotic adversary schedule.
* `eval_lorGameOn_zeroQueries`, `lorCPA_zeroQueries_indistinguishableWithin`,
  `advantage_lorGameOn_oneQuery_eq`, `leakyBitEncrypt_singleChallenge_indistinguishableWithin`,
  and `advantage_lorGame_leakyBitEncrypt_eq` are **unconditional** mathematical results (compose
  `advantage_lorGame_leakyBitEncrypt_eq` with `Game.IndistinguishableWithin.not_of_lt` to refute
  concrete bounds strictly below `1 - (1 - 2⁻ᵏ) ^ Q n`).

## Main definitions

* `Cslib.Crypto.Encryption.leakyKeyGen`, `Cslib.Crypto.Encryption.leakyBitEncrypt`: partial-leakage
  bit encryption function leaking `[b]` with probability `2⁻ᵏ` and `[]` otherwise.
* `Cslib.Crypto.Encryption.lorAnyLeakAdversary`: `q`-query OR-detector querying `(false, true)`.

## Main results

* `Cslib.Crypto.Encryption.eval_lorGameOn_zeroQueries`,
  `Cslib.Crypto.Encryption.lorCPA_zeroQueries_indistinguishableWithin`,
  `Cslib.Crypto.Encryption.advantage_lorGameOn_oneQuery_eq`: unconditional `0`- and `1`-query
  LoR-CPA identities.
* `Cslib.Crypto.Encryption.lorCPA_indistinguishableWithin_of_cut_reduction_le`,
  `Cslib.Crypto.Encryption.lorCPA_indistinguishableWithin_dyadic_of_reduction_le`: conditional
  Theorem 11.1 hybrid and dyadic reduction step helpers.
* `Cslib.Crypto.Encryption.isPPTOn_leakyBitEncrypt`,
  `Cslib.Crypto.Encryption.leakyBitEncrypt_singleChallenge_indistinguishableWithin`,
  `Cslib.Crypto.Encryption.lorAnyLeakAdversary_isPPT`,
  `Cslib.Crypto.Encryption.advantage_lorGame_leakyBitEncrypt_eq`: quantitative single-challenge vs.
  `q`-query LoR-CPA separation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.3.2, Theorem 11.1 (pp. 439–440).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Unconditional zero-query and single-query identities -/

section BaseQueryIdentities

/-- At any security parameter `n` with `Q n = 0`, `lorGameOn` evaluates identically under `bit =
false` and `bit = true` for every adversary. -/
theorem eval_lorGameOn_zeroQueries {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    {Q : ℕ → ℕ} {n : ℕ} (hQ : Q n = 0)
    (adversary : LoRAdversaryOf Msg) :
    ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n) =
      ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n) := by
  simp [lorGameOn, lorDistinguisherOn, lorRunOn, hQ]

/-- Whenever `Within n r adversary` enforces `Q n = 0`, `lorGameOn` is unconditionally
`0`-indistinguishable regardless of adversary runtime. -/
theorem lorCPA_zeroQueries_indistinguishableWithin {Msg : Type} {Resource : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ) (Within : ℕ → Resource → LoRAdversaryOf Msg → Prop)
    (hQ : ∀ n r adversary, Within n r adversary → Q n = 0) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
      (fun adversary n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n))
      Within (fun _ _ => 0) := by
  intro n r adversary hw
  dsimp only
  rw [eval_lorGameOn_zeroQueries valid keyGen encrypt (hQ n r adversary hw) adversary]
  simp only [Game.advantage_self, le_refl]

/-- At any security parameter `n` with `Q n = 1`, the `Q`-query LoR-CPA advantage equals the exact
single-challenge advantage of `lorToSingleAt ... 0`. -/
theorem advantage_lorGameOn_oneQuery_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    {Q : ℕ → ℕ} {n : ℕ} (hQ : Q n = 1)
    (adversary : LoRAdversaryOf Msg) :
    Game.advantage
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n)) =
      Game.advantage
        (ProbComp.eval
          (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary 0) false n))
        (ProbComp.eval
          (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary 0) true n)) := by
  have hgap := lorHybridGameOn_step_gap valid keyGen encrypt Q adversary 0 n
  rw [eval_lorHybridGameOn_zero, show (0 + 1 : ℕ) = Q n by omega,
    eval_lorHybridGameOn_of_le valid keyGen encrypt Q adversary le_rfl] at hgap
  exact NNReal.coe_injective (by simpa only [Game.coe_advantage] using congrArg abs hgap)

end BaseQueryIdentities

/-! ### Conditional Theorem 11.1 hybrid and dyadic concrete step helpers -/

section ConcreteHybridReductions

/-- Conditional concrete Theorem 11.1 step helper (cut-by-cut hybrid, `#4088`, `#5285`, `#11120`):
if `gameOn` is concretely `(WithinS, ε)`-indistinguishable and `WithinL n r adv` embeds every hybrid
cut `lorToSingleAt valid encrypt Q adv i` (`i < Q n`) into `WithinS n (mapRes n r i)`, then
`lorGameOn` has advantage at most `∑ i ∈ Finset.range (Q n), ε n (mapRes n r i)`. Under `#5285`,
instantiating `WithinS` or `WithinL` with unbounded-description computational classes (such as
`IsPPT`, `IsOraclePPT`, `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not yield
satisfiable computational bounds or an asymptotic adversary schedule. -/
theorem lorCPA_indistinguishableWithin_of_cut_reduction_le
    {Msg : Type} {ResourceS ResourceL : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ)
    {WithinS : ℕ → ResourceS → AdversaryOf Msg → Prop}
    {WithinL : ℕ → ResourceL → LoRAdversaryOf Msg → Prop}
    (mapRes : ℕ → ResourceL → ℕ → ResourceS)
    {ε : ℕ → ResourceS → ℝ≥0}
    (hcut : ∀ n r adv i, i < Q n → WithinL n r adv →
      WithinS n (mapRes n r i) (lorToSingleAt valid encrypt Q adv i))
    (hsingle : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv false n))
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv true n))
      WithinS ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv false n))
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv true n))
      WithinL (fun n r => ∑ i ∈ Finset.range (Q n), ε n (mapRes n r i)) := by
  have hhyb : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adv 0 n))
      (fun adv n => ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adv (Q n) n))
      WithinL (fun n r => ∑ i ∈ Finset.range (Q n), ε n (mapRes n r i)) := by
    refine Game.IndistinguishableWithin.hybrid
      (fun i adv n => ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adv i n))
      Q (stepErr := fun n r i => ε n (mapRes n r i)) fun n r i hi adv hw => ?_
    refine ((Game.advantage_eq_mul_of_sub_eq (c := 1) <| by
      simpa only [NNReal.coe_one, one_mul] using
        lorHybridGameOn_step_gap valid keyGen encrypt Q adv i n).trans (one_mul _)).trans_le ?_
    exact hsingle n (mapRes n r i) (lorToSingleAt valid encrypt Q adv i) (hcut n r adv i hi hw)
  intro n r adv hw
  simpa only [eval_lorHybridGameOn_zero,
    eval_lorHybridGameOn_of_le valid keyGen encrypt Q adv le_rfl] using hhyb n r adv hw

/-- Conditional concrete Theorem 11.1 step helper via the PPT-certified reduction `lorToSingle`
(`dyadicSize (Q n) * ε`, `#4088`, `#5285`, `#11120`). Under `#5285`, instantiating `WithinS` or
`WithinL` with unbounded-description computational classes (such as `IsPPT`, `IsOraclePPT`,
`Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not yield satisfiable computational
bounds or an asymptotic adversary schedule. -/
theorem lorCPA_indistinguishableWithin_dyadic_of_reduction_le
    {Msg : Type} {ResourceS ResourceL : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ)
    {WithinS : ℕ → ResourceS → AdversaryOf Msg → Prop}
    {WithinL : ℕ → ResourceL → LoRAdversaryOf Msg → Prop}
    (mapRes : ℕ → ResourceL → ResourceS)
    {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ n r adv, WithinL n r adv →
      WithinS n (mapRes n r) (lorToSingle valid encrypt Q adv))
    (hsingle : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv false n))
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv true n))
      WithinS ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv false n))
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv true n))
      WithinL (fun n r => dyadicSize (Q n) * ε n (mapRes n r)) := by
  intro n r adv hw
  rw [advantage_lorGameOn_eq]
  exact mul_le_mul_of_nonneg_left
    (hsingle n (mapRes n r) (lorToSingle valid encrypt Q adv) (hred n r adv hw)) zero_le

end ConcreteHybridReductions

/-! ### Unconditional `q`-query scaling separation via partial-leakage encryption -/

section LeakyBitSeparation

/-- Trivial public-key generator used for the unconditional partial-leakage `q`-query separation
counterexample (`pk = []`, `sk = []`). -/
@[expose] def leakyKeyGen : ℕ → ProbComp (List Bool × List Bool) :=
  fun _ => pure ([], [])

/-- Partial-leakage bit encryption: samples `k` uniform fair bits and leaks `[b]` with probability
`2⁻ᵏ` (when all `k` bits are `false`), otherwise returning `[]` (`1 - 2⁻ᵏ` mass). -/
@[expose] noncomputable def leakyBitEncrypt (k : ℕ) :
    ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => do
    let r ← BitString.sampleList k
    return if r == List.replicate k false then [b] else []

/-- Uniform strict PPT certificate for `leakyBitEncrypt k`. -/
theorem isPPTOn_leakyBitEncrypt (k : ℕ) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun p : ℕ × List Bool × Bool => leakyBitEncrypt k p.1 p.2.1 p.2.2) := by
  realize_ppt [leakyBitEncrypt]

private theorem eval_leakyBitEncrypt_eq_finFun (k : ℕ) (n : ℕ) (pk : List Bool) (b out : Bool)
    (next : List Bool → PMF Bool) :
    ((ProbComp.eval (leakyBitEncrypt k n pk b)).bind next) out =
      ((2 : ℝ≥0∞) ^ k)⁻¹ * (next [b]) out +
        ∑ _r ∈ Finset.univ.erase (fun _ : Fin k => false),
          ((2 : ℝ≥0∞) ^ k)⁻¹ * (next []) out := by
  let z0 : Fin k → Bool := fun _ => false
  rw [leakyBitEncrypt, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind,
    BitString.uniformList, PMF.map]
  simp only [ProbComp.eval_pure, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, tsum_fintype]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
  have h0 : List.ofFn z0 = List.replicate k false := by simp [z0]
  simp only [h0, beq_self_eq_true, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hne : r ≠ z0 := (Finset.mem_erase.mp hr).1
  have hneList : List.ofFn r ≠ List.replicate k false := fun heq =>
    hne (List.ofFn_injective (heq.trans h0.symm))
  simp [hneList]

/-- **Unconditional single-challenge upper bound for `leakyBitEncrypt k`:** every single-challenge
adversary (regardless of runtime) has distinguishing advantage at most `2⁻ᵏ`. -/
theorem leakyBitEncrypt_singleChallenge_indistinguishableWithin (k : ℕ)
    (valid : ℕ → List Bool → Bool → Bool → Bool) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid leakyKeyGen (leakyBitEncrypt k) adv false n))
      (fun adv n => ProbComp.eval (gameOn valid leakyKeyGen (leakyBitEncrypt k) adv true n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ((2 : ℝ≥0) ^ k)⁻¹) := by
  intro n _ adv _
  let eps : ℝ≥0 := ((2 : ℝ≥0) ^ k)⁻¹
  have heps : (eps : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    push_cast [eps]
    rfl
  simp only [gameOn, leakyKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun c => ?_
  by_cases hv : valid n [] c.msg₀ c.msg₁ = true
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]
    have hle_dir (b₁ b₂ : Bool) :
        ((ProbComp.eval (leakyBitEncrypt k n [] b₁)).bind
            fun ct => ProbComp.eval (adv.guess n c.state ct)) true ≤
          (eps : ℝ≥0∞) +
            ((ProbComp.eval (leakyBitEncrypt k n [] b₂)).bind
              fun ct => ProbComp.eval (adv.guess n c.state ct)) true := by
      rw [eval_leakyBitEncrypt_eq_finFun, eval_leakyBitEncrypt_eq_finFun, ← heps]
      have h1 : (eps : ℝ≥0∞) * (ProbComp.eval (adv.guess n c.state [b₁])) true ≤
          eps := mul_le_of_le_one_right (zero_le : (0 : ℝ≥0∞) ≤ eps) (PMF.coe_le_one _ _)
      calc (eps : ℝ≥0∞) * _ + ∑ r ∈ _, _
          ≤ (eps : ℝ≥0∞) + ∑ r ∈ _, _ := by
              gcongr
        _ ≤ (eps : ℝ≥0∞) + ((eps : ℝ≥0∞) * _ + ∑ r ∈ _, _) := by
            gcongr
            exact le_add_self
    exact NNReal.coe_le_coe.mp <| by
      simpa only [ProbComp.eval_bind, ENNReal.coe_toReal, eps, NNReal.coe_inv, NNReal.coe_pow,
        NNReal.coe_ofNat] using
        Game.advantage_le_of_apply_le (B := eps) (by simp [eps])
          ((hle_dir _ _).trans_eq (add_comm _ _)) ((hle_dir _ _).trans_eq (add_comm _ _))
  · simp [hv]

/-- Explicit `q`-query OR-detector for `leakyBitEncrypt k`: always queries `(false, true)` and
outputs `true` iff `[true]` appears in the ciphertext transcript. -/
@[expose] def lorAnyLeakAdversary : LoRAdversary where
  start _ _ := pure []
  query _ _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess _ _ tr := pure (tr.contains [true])

/-- Uniform strict PPT certificate for `lorAnyLeakAdversary`. -/
theorem lorAnyLeakAdversary_isPPT : LoRAdversaryOf.IsPPT encBool lorAnyLeakAdversary where
  start := by realize_ppt [lorAnyLeakAdversary]
  query := by realize_ppt [lorAnyLeakAdversary]
  guess := by realize_ppt [lorAnyLeakAdversary]
  state_growth := ⟨0, 0, 0, fun _ _ _ _ h => by
    supp_cases h [lorAnyLeakAdversary]
    simp⟩
  msg_length_le := ⟨0, (encProd encBool encBool (false, true)).length, 0, fun _ _ _ _ h => by
    supp_cases h [lorAnyLeakAdversary]
    simp [encMessagePair_apply]⟩

private theorem eval_lorRun_leaky_false (k n q : ℕ) (st : List Bool) (tr : List (List Bool))
    (htr : [true] ∉ tr) :
    ∀ p ∈ (ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] false q
      (st, tr))).support, [true] ∉ p.2 := by
  induction q generalizing st tr with
  | zero =>
    intro p hp
    supp_cases hp [lorRun, lorRunOn, OracleComp.iterate_zero]
    exact htr
  | succ q ih =>
    intro p hp
    supp_cases hp [lorRun, lorRunOn, OracleComp.iterate_succ] with ⟨mid, hmid, hstep⟩
    have hmidNo : [true] ∉ mid.2 := ih st tr htr mid hmid
    supp_cases hstep [lorStepOn, lorAnyLeakAdversary, Bool.false_eq_true, leakyBitEncrypt]
    split_ifs <;> simp [hmidNo]

private theorem mem_lorRun_leaky_true_of_mem (k n m : ℕ) (st : List Bool) (tr : List (List Bool))
    (htr : [true] ∈ tr) :
    ∀ y ∈ (ProbComp.eval
      (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true m (st, tr))).support,
      [true] ∈ y.2 := by
  induction m generalizing st tr with
  | zero =>
    intro y hy
    supp_cases hy [lorRun, lorRunOn, OracleComp.iterate_zero]
    exact htr
  | succ m ihm =>
    intro y hy
    supp_cases hy [lorRun, lorRunOn, OracleComp.iterate_succ] with ⟨mid, hmid, hst⟩
    have hmt := ihm st tr htr mid hmid
    supp_cases hst [lorStepOn, lorAnyLeakAdversary]
    exact List.mem_cons_of_mem _ hmt

private theorem lorRun_leaky_true_hit_eq_zero (k n q : ℕ) (tr : List (List Bool)) :
    ((ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q
      ([], [true] :: tr))).bind fun p => PMF.pure (p.2.contains [true])) false = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  supp_cases hmem with ⟨p, hp, hpf⟩
  have hpin := mem_lorRun_leaky_true_of_mem k n q [] ([true] :: tr) List.mem_cons_self p hp
  have hpin' : p.2.contains [true] = true := List.contains_iff_mem.mpr hpin
  rw [hpin'] at hpf
  cases hpf

private theorem eval_lorRun_leaky_true_miss (k n q : ℕ) (st : List Bool) (tr : List (List Bool))
    (htr : [true] ∉ tr) :
    ((ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q (st, tr))).bind
        fun p => PMF.pure (p.2.contains [true])) false =
      ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ q := by
  induction q generalizing st tr with
  | zero => simp [lorRun, lorRunOn, OracleComp.iterate_zero, htr]
  | succ q ih =>
    have hstep : lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true (q + 1) (st, tr) =
        lorStepOn (fun _ _ _ _ => true) (leakyBitEncrypt k) lorAnyLeakAdversary n [] true
          (st, tr) >>=
          lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q :=
      OracleComp.iterate_succ_bind _ _ _
    have hq : lorAnyLeakAdversary.query n st tr =
        pure { msg₀ := false, msg₁ := true, state := [] } := rfl
    rw [hstep, lorStepOn, hq]
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [eval_leakyBitEncrypt_eq_finFun, lorRun_leaky_true_hit_eq_zero, mul_zero, zero_add,
      ih [] ([] :: tr) (by simp [htr]), ← Finset.sum_mul]
    have htot : ((2 : ℝ≥0∞) ^ k)⁻¹ +
        ∑ _r ∈ Finset.univ.erase (fun _ : Fin k => false), ((2 : ℝ≥0∞) ^ k)⁻¹ = 1 := by
      simpa [PMF.uniformOfFintype_apply] using
        (Finset.add_sum_erase Finset.univ (PMF.uniformOfFintype (Fin k → Bool))
          (Finset.mem_univ (fun _ : Fin k => false))).trans
          ((tsum_fintype _).symm.trans (PMF.uniformOfFintype (Fin k → Bool)).tsum_coe)
    have hrest : ∑ _r ∈ Finset.univ.erase (fun _ : Fin k => false), ((2 : ℝ≥0∞) ^ k)⁻¹ =
        ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      have hne : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      simpa [ENNReal.coe_sub, ENNReal.coe_inv (pow_ne_zero k two_ne_zero)] using
        (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr hne)
          (htot.symm.trans (add_comm _ _))).symm
    rw [hrest, ← pow_succ']

/-- Exact `q`-query LoR-CPA advantage of `lorAnyLeakAdversary` against `leakyBitEncrypt k`:
`(Q n)` independent trials each succeed with probability `2⁻ᵏ`, yielding exact advantage
`1 - (1 - 2⁻ᵏ) ^ Q n`. -/
theorem advantage_lorGame_leakyBitEncrypt_eq (k : ℕ) (Q : ℕ → ℕ) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary false n))
        (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary true n)) =
      1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n := by
  let p0 : Game :=
    ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary false n)
  let p1 : Game :=
    ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary true n)
  have hp0 : p0 true = 0 := by
    change (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary
      false n)) true = 0
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    supp_cases hmem [lorGame, lorGameOn, leakyKeyGen, lorDistinguisherOn, lorAnyLeakAdversary,
      PMF.pure_bind] with ⟨fin, hfin, htrue⟩
    have hnot := eval_lorRun_leaky_false k n (Q n) [] [] (by simp) fin hfin
    exact hnot (List.contains_iff_mem.mp htrue.symm)
  have hp0_succ : p0.succProbability = 0 := by simp [Game.succProbability, hp0]
  have hp1_false : p1 false = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) ^ Q n : ℝ≥0) : ℝ≥0∞) := by
    change (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary
      true n)) false = _
    simpa [lorGame, lorGameOn, leakyKeyGen, lorDistinguisherOn, lorAnyLeakAdversary,
      ENNReal.coe_pow] using eval_lorRun_leaky_true_miss k n (Q n) [] [] (by simp)
  have hp1_fail : p1.failProbability = (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n := by
    rw [Game.failProbability, hp1_false, ENNReal.toNNReal_coe]
  have hp1_succ : p1.succProbability = 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n := by
    rw [← hp1_fail]
    exact eq_tsub_of_add_eq (Game.succProbability_add_failProbability p1)
  change Game.advantage p0 p1 = _
  rw [← NNReal.coe_inj, Game.coe_advantage, hp0_succ, hp1_succ, NNReal.coe_zero, zero_sub,
    abs_neg, abs_of_nonneg (NNReal.coe_nonneg _)]

end LeakyBitSeparation

end Cslib.Crypto.Encryption
