/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Fold
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete query-bounded RO-KDF bounds and candidate-scan sharpness attacks

This module packages the random-oracle key-derivation inequalities of
`CslibFrontier/Crypto/Computational/KeyDerivation/RandomOracle.lean` into query-only
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds, paired with an explicit `q`-query
uniform strict oracle-PPT distinguishing attack demonstrating sharpness of the `q`-query guessing
factor.

## Scope and model boundaries

* **Query-only concrete upper bounds.** `indistinguishableWithin_ro_of_listGuess`,
  `indistinguishableWithin_ro_of_guess`, `indistinguishableWithin_wordRO_of_listGuess`, and
  `indistinguishableWithin_wordRO_of_guess` use purely query-bounded predicates
  (`WithinROQueries`, `WithinWordROQueries`, `WithinListGuessLength`) wrapping
  `roAdvantage_le_listGuessAdvantage` and `roAdvantage_le_mul_guessAdvantage` without sampler or
  index-modulus slack. Do not place asymptotic `IsPPT`/`IsOraclePPT` inside pointwise `Within`
  (#5285); for asymptotic computational Theorem 8.10 over encoded families, use
  `SecretGuessHard.negligible_roAdvantage` in
  `CslibFrontier/Crypto/Computational/KeyDerivation/RandomOracle/Computational.lean`.
* **Matching `q`-query PPT sharpness attack.** `candScanWordDistinguisher` queries up to `q`
  candidate secret words (potentially adapted to leaked side information) and checks whether any
  oracle reply matches the challenge key. When computable in polynomial time
  (`isPPT_candScanWordDistinguisher`), it simultaneously witnesses uniform strict oracle-PPT
  admissibility and a `q`-query budget, achieving advantage at least
  `Pr[s ∈ candidates] * (1 - q / |T|)` (`roAdvantage_toRODistinguisher_candScan_ge`) and
  `(q / 2 ^ m) * (1 - q / 2 ^ outLen)` on prefix-leaked BitStrings
  (`roAdvantage_bitStringSuffix_candScan_ge`).

## Main definitions

* `Cslib.Crypto.KeyDerivation.WithinROQueries`,
  `Cslib.Crypto.KeyDerivation.WithinWordROQueries`,
  `Cslib.Crypto.KeyDerivation.WithinListGuessLength`: query-budget and output-length predicates
  for random-oracle KDF distinguishers and list guessers.
* `Cslib.Crypto.KeyDerivation.candScanWordDistinguisher`,
  `Cslib.Crypto.KeyDerivation.bitStringSuffixWordCandidates`: explicit `q`-query function-oracle
  scanning attack and its fixed-width prefix-leaked BitString candidate words.

## Main results

* `Cslib.Crypto.KeyDerivation.isQueryBounded_toRODistinguisher`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_ro_of_listGuess`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_ro_of_guess`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_wordRO_of_listGuess`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_wordRO_of_guess`: slack-free query-bounded
  `Game.IndistinguishableWithin` bounds for typed and function-oracle RO-KDF distinguishers.
* `Cslib.Crypto.KeyDerivation.isQueryBounded_candScanWordDistinguisher`,
  `Cslib.Crypto.KeyDerivation.isPPT_candScanWordDistinguisher`,
  `Cslib.Crypto.KeyDerivation.roAdvantage_toRODistinguisher_candScan_ge`: query bound, uniform
  strict oracle-PPT certificate, and concrete advantage lower bound for
  `candScanWordDistinguisher`.
* `Cslib.Crypto.KeyDerivation.isPPT_bitStringSuffix_candScan`,
  `Cslib.Crypto.KeyDerivation.roAdvantage_bitStringSuffix_candScan_ge`: certified `q`-query
  prefix-leaked BitString sharpness witness matching the `q / 2 ^ m` guessing bound.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.2 (Theorem 8.10, pp. 331–332).
-/

public section

open Cslib Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped ENNReal NNReal

namespace Cslib.Crypto.KeyDerivation

/-! ### 1. Query-only resource predicates and concrete KDF bounds -/

section ConcreteBounds

/-- Query-budget predicate for typed `RODistinguisher` families: at parameter `n`, every query
input `(x, t)` makes at most `q` random-oracle queries. -/
@[expose] def WithinROQueries {X S T : ℕ → Type}
    (n q : ℕ) (D : ∀ m, RODistinguisher (X m) (S m) (T m)) : Prop :=
  (D n).IsOracleQueryBounded q

/-- Query-budget predicate for function-oracle distinguishers: at parameter `n`, `D n x (encT n t)`
makes at most `q` oracle queries for every input `x : X n` and digest `t : T n`. -/
@[expose] def WithinWordROQueries {X T : ℕ → Type} (encT : ∀ n, T n ↪ List Bool)
    (n q : ℕ) (D : WordRODistinguisher X) : Prop :=
  ∀ x t, (D n x (encT n t)).IsQueryBounded q

/-- List-length resource predicate for `ListGuessFamilyAdversary`: every candidate list output at
parameter `n` has length at most `q`. -/
@[expose] def WithinListGuessLength {X S : ℕ → Type}
    (n q : ℕ) (B : ListGuessFamilyAdversary X S) : Prop :=
  ∀ x l, l ∈ (ProbComp.eval (B n x)).support → l.length ≤ q

/-- `toRODistinguisher decS encT D n` inherits `D`'s `q`-query bound under `WithinWordROQueries`,
as valid queries simulate to one typed query and malformed queries simulate to zero queries. -/
theorem isQueryBounded_toRODistinguisher {X S T : ℕ → Type}
    (decS : ∀ n, List Bool → Option (S n)) (encT : ∀ n, T n ↪ List Bool)
    {D : WordRODistinguisher X} {n q : ℕ} (hQ : WithinWordROQueries encT n q D) :
    WithinROQueries n q (toRODistinguisher decS encT D) := by
  intro x t
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) (hQ x t)
  cases decS n req.2
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · simpa [ProbOracleComp.IsQueryBounded] using ProbOracleComp.IsQueryBounded.query _

/-- Statistical / query-only list-guessing RO-KDF corollary lifting
`roAdvantage_le_listGuessAdvantage` (after [BonehShoup2023], Theorem 8.10, §8.10.2, pp. 331–332)
from list-guessing bounds against arbitrary unbounded guessers into a slack-free
`Game.IndistinguishableWithin` bound over `WithinROQueries`. -/
theorem indistinguishableWithin_ro_of_listGuess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εList : ℕ → ℕ → ℝ≥0}
    (hList : Game.SuccWithin
      (fun (B : ListGuessFamilyAdversary X S) n => listGuessOutput (sample n) (info n) (B n))
      WithinListGuessLength εList) :
    Game.IndistinguishableWithin
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roRealOutput (sample n) (info n) (D n))
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roIdealOutput (sample n) (info n) (D n))
      WithinROQueries εList := by
  intro n q D hQ
  exact (roAdvantage_le_listGuessAdvantage (sample n) (info n) (D n)).trans
    (hList n q (fun m => roToListGuess (D m))
      (fun x _ hl => length_le_of_mem_support_roToListGuess hQ x hl))

/-- Statistical / query-only singleton-guessing RO-KDF corollary lifting
`roAdvantage_le_mul_guessAdvantage` (after [BonehShoup2023], Theorem 8.10, §8.10.2, pp. 331–332)
from singleton-guessing bounds against arbitrary unbounded guessers into the slack-free
`Game.IndistinguishableWithin` bound `q * εGuess n ()` over `WithinROQueries`. -/
theorem indistinguishableWithin_ro_of_guess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εGuess : ℕ → Unit → ℝ≥0}
    (hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (fun _ (_ : Unit) _ => True) εGuess) :
    Game.IndistinguishableWithin
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roRealOutput (sample n) (info n) (D n))
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roIdealOutput (sample n) (info n) (D n))
      WithinROQueries (fun n q => q * εGuess n ()) := by
  intro n q D hQ
  have : ∀ m, Nonempty (S m) := fun m => ⟨(sample m).support_nonempty.choose⟩
  exact (roAdvantage_le_mul_guessAdvantage (sample n) (info n) hQ).trans
    (mul_le_mul_of_nonneg_left (hGuess n () (fun m => roToGuess q (D m)) trivial) zero_le)

/-- Statistical / query-only list-guessing function-oracle RO-KDF corollary (after [BonehShoup2023],
Theorem 8.10, §8.10.2, pp. 331–332): lifts `indistinguishableWithin_ro_of_listGuess` to
`toRODistinguisher decS encT` over `WithinWordROQueries encT`. -/
theorem indistinguishableWithin_wordRO_of_listGuess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (decS : ∀ n, List Bool → Option (S n)) (encT : ∀ n, T n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εList : ℕ → ℕ → ℝ≥0}
    (hList : Game.SuccWithin
      (fun (B : ListGuessFamilyAdversary X S) n => listGuessOutput (sample n) (info n) (B n))
      WithinListGuessLength εList) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (WithinWordROQueries encT) εList :=
  fun n q _ hQ => indistinguishableWithin_ro_of_listGuess sample info hList n q _
    (isQueryBounded_toRODistinguisher decS encT hQ)

/-- Statistical / query-only singleton-guessing function-oracle RO-KDF corollary (after
[BonehShoup2023], Theorem 8.10, §8.10.2, pp. 331–332): lifts `indistinguishableWithin_ro_of_guess`
to `toRODistinguisher decS encT` over `WithinWordROQueries encT`, yielding the slack-free bound
`q * εGuess n ()`. -/
theorem indistinguishableWithin_wordRO_of_guess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (decS : ∀ n, List Bool → Option (S n)) (encT : ∀ n, T n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εGuess : ℕ → Unit → ℝ≥0}
    (hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (fun _ (_ : Unit) _ => True) εGuess) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (WithinWordROQueries encT) (fun n q => q * εGuess n ()) :=
  fun n q _ hQ => indistinguishableWithin_ro_of_guess sample info hGuess n q _
    (isQueryBounded_toRODistinguisher decS encT hQ)

end ConcreteBounds

/-! ### 2. Concrete `q`-query PPT sharpness attack -/

section SharpnessAttack

/-- Function-oracle KDF distinguisher that queries each candidate secret word in
`candWords n (encX n x)` and outputs `true` iff any oracle reply equals the challenge key `z`. -/
def candScanWordDistinguisher {X : ℕ → Type}
    (candWords : ℕ → List Bool → List (List Bool)) (encX : ∀ n, X n ↪ List Bool) :
    WordRODistinguisher X :=
  fun n x z =>
    Prod.snd <$> (candWords n (encX n x)).foldlM
      (fun (acc : List Bool × Bool) (qWord : List Bool) =>
        (fun w => (acc.1, acc.2 || (w == acc.1))) <$>
          (List.take (acc.1.length + 1) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)))
      (z, false)

/-- `candScanWordDistinguisher` issues at most `(candWords n (encX n x)).length` external oracle
queries on `(n, x, z)`. -/
theorem isQueryBounded_candScanWordDistinguisher {X : ℕ → Type}
    (candWords : ℕ → List Bool → List (List Bool)) (encX : ∀ n, X n ↪ List Bool)
    (n : ℕ) (x : X n) (z : List Bool) :
    (candScanWordDistinguisher candWords encX n x z).IsQueryBounded
      (candWords n (encX n x)).length := by
  simpa [candScanWordDistinguisher, ProbOracleComp.IsQueryBounded] using
    OracleComp.IsCostBounded.foldlM (k := 1) (fun (st : List Bool × Bool) (qWord : List Bool) => by
      simpa [ProbOracleComp.IsQueryBounded] using
        ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), qWord)) (z, false) (candWords n (encX n x))

/-- Whenever `(n, xBits) ↦ candWords n xBits` is computable in polynomial time,
`candScanWordDistinguisher candWords encX` is uniform strict oracle-PPT (`IsPPT encX`). -/
theorem isPPT_candScanWordDistinguisher {X : ℕ → Type}
    (candWords : ℕ → List Bool → List (List Bool)) (encX : ∀ n, X n ↪ List Bool)
    (hcand : ComputableInPolyTime (fun p : ℕ × List Bool => candWords p.1 p.2)
      (encProd encUnary encBits) (encList encBits)) :
    (candScanWordDistinguisher candWords encX).IsPPT encX := by
  unfold WordRODistinguisher.IsPPT candScanWordDistinguisher
  refine (IsOraclePPTOn.foldlM_of_bounded_growth [] (by realize_ppt) (by realize_ppt)
    (step := _) (by realize_ppt [Function.uncurry]) (growth := 0) fun acc _ _ hnext => ?_).map
    (by realize_ppt)
  obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
  cases acc.2 <;> cases w == acc.1 <;> simp

private theorem eval_toRODistinguisher_candScan_foldlM {S T : Type}
    [DecidableEq T] (encS : S ↪ List Bool) (encT : T ↪ List Bool)
    (handler : Unit × List Bool → ProbOracleComp (fun _ : S => T) (List Bool))
    (hhandler : ∀ s, handler ((), encS s) = encT <$> ProbOracleComp.query s)
    (table : S → T) (t : T) (cands : List S) (init : Bool) :
    ProbComp.eval
      ((ProbOracleComp.simulate handler
        ((cands.map encS).foldlM
          (fun (acc : List Bool × Bool) (qWord : List Bool) =>
            (fun w => (acc.1, acc.2 || (w == acc.1))) <$>
              (List.take (acc.1.length + 1) <$>
                ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)))
          (encT t, init))).run
        fun q => pure (table q)) =
      PMF.pure (encT t, init || decide (∃ c ∈ cands, table c = t)) := by
  induction cands generalizing init with
  | nil => simp [ProbOracleComp.simulate_pure]
  | cons c cs ih =>
    simp only [List.map_cons, List.foldlM_cons, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, hhandler c,
      ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      List.take_length_succ_beq, encT.injective.eq_iff, ih]
    by_cases hct : table c = t <;> simp [hct, exists_eq_or_imp]

private theorem candScan_idealHit_toReal_le {S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] [DecidableEq T] (cands : List S) :
    (((uniformOfFintype (S → T)).bind fun table =>
      (uniformOfFintype T).bind fun t =>
        PMF.pure (decide (∃ c ∈ cands, table c = t))) true).toReal ≤
      (cands.length : ℝ) / Fintype.card T := by
  refine (ENNReal.toReal_mono (by simp)
    (Cslib.Probability.PMF.bind_apply_le_on_support (uniformOfFintype (S → T))
      (c := (cands.length : ℝ≥0∞) / Fintype.card T) fun table _ => ?_)).trans_eq (by simp)
  rw [Cslib.Probability.PMF.bind_pure_decide_apply_true,
    show {t : T | ∃ c ∈ cands, table c = t} = {t : T | t ∈ cands.map table} from
      Set.ext fun _ => by simp]
  simpa [List.length_map, div_eq_mul_inv] using
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le (cands.map table)

private theorem roRealOutput_candScan_apply_true {X S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] [DecidableEq T]
    (sample : PMF S) (info : S → X) (cands : X → List S) (D : RODistinguisher X S T)
    (hD : ∀ x t (table : S → T),
      ProbComp.eval ((D x t).run fun q => pure (table q)) =
        PMF.pure (decide (∃ c ∈ cands x, table c = t))) :
    roRealOutput sample info D true = ∑ s : S, sample s *
      if s ∈ cands (info s) then 1
      else ((uniformOfFintype (S → T)).bind fun table => (uniformOfFintype T).bind fun t =>
        PMF.pure (decide (∃ c ∈ cands (info s), table c = t))) true := by
  dsimp only [roRealOutput, realOutput]
  rw [PMF.bind_comm, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => congrArg (sample s * ·) ?_
  simp only [hD]
  split_ifs with hs
  · exact Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => by
      rw [decide_eq_true ⟨s, hs, rfl⟩, PMF.pure_apply_self]
  · rw [Cslib.Probability.PMF.bind_uniformOfFintype_update s, PMF.bind_comm]
    refine congrFun (congrArg DFunLike.coe <| PMF.bind_congr_on_support _ _ _ fun table _ =>
      PMF.bind_congr_on_support _ _ _ fun t _ => congrArg PMF.pure <| decide_eq_decide.mpr ?_) _
    exact exists_congr fun c => and_congr_right fun hc => by
      rw [Function.update_self, Function.update_of_ne fun (h : c = s) => hs (h ▸ hc)]

/-- **Sharpness lower bound for `candScanWordDistinguisher`**: if `candWords n (encX n x)` encodes
the candidate list `cands x` of length at most `q`, then `roAdvantage` under
`toRODistinguisher decS encT` is at least
`Pr_{s ← sample}[s ∈ cands (info s)] * (1 - q / |T n|)`. -/
theorem roAdvantage_toRODistinguisher_candScan_ge {X S T : ℕ → Type} {n q : ℕ}
    [Fintype (S n)] [DecidableEq (S n)] [Fintype (T n)] [Nonempty (T n)]
    {encX : ∀ m, X m ↪ List Bool} {encS : S n ↪ List Bool}
    {decS : ∀ m, List Bool → Option (S m)}
    (hdecS : ∀ s, decS n (encS s) = some s) (encT : ∀ m, T m ↪ List Bool)
    (sample : PMF (S n)) (info : S n → X n)
    (candWords : ℕ → List Bool → List (List Bool)) (cands : X n → List (S n))
    (hcands : ∀ x, candWords n (encX n x) = (cands x).map encS)
    (hlen : ∀ s ∈ sample.support, (cands (info s)).length ≤ q) :
    (sample.toOuterMeasure {s | s ∈ cands (info s)}).toReal *
        (1 - (q : ℝ) / Fintype.card (T n)) ≤
      (roAdvantage sample info
        (toRODistinguisher decS encT (candScanWordDistinguisher candWords encX) n) : ℝ) := by
  let := Classical.decEq (T n)
  let D := toRODistinguisher decS encT (candScanWordDistinguisher candWords encX) n
  have hD (x : X n) (t : T n) (table : S n → T n) :
      ProbComp.eval ((D x t).run fun k => pure (table k)) =
        PMF.pure (decide (∃ c ∈ cands x, table c = t)) := by
    simpa only [D, toRODistinguisher, candScanWordDistinguisher, hcands,
      ProbOracleComp.simulate_map, ProbOracleComp.run_map, ProbComp.eval_map, PMF.pure_map,
      Bool.false_or] using congrArg (PMF.map Prod.snd)
      (eval_toRODistinguisher_candScan_foldlM encS (encT n) _
        (fun s => by simp [hdecS s]) table t (cands x) false)
  rw [roAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  refine le_trans ?_ (le_abs_self _)
  rw [roRealOutput_candScan_apply_true sample info cands D hD,
    show roIdealOutput sample info D true = ∑ s : S n, sample s *
        ((uniformOfFintype (S n → T n)).bind fun table => (uniformOfFintype (T n)).bind fun t =>
          PMF.pure (decide (∃ c ∈ cands (info s), table c = t))) true by
      dsimp only [roIdealOutput, idealOutput]
      rw [PMF.bind_comm, PMF.bind_apply, tsum_fintype]
      simp [hD],
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
  ennreal_to_real
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ cands (info s)
  · simp only [Set.mem_ofPred_eq, hs, ↓reduceIte]
    rw [← mul_sub, mul_one]
    rcases eq_or_ne (sample s) 0 with h0 | h0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left (sub_le_sub_left
        ((candScan_idealHit_toReal_le (S := S n) (T := T n) _).trans ?_) 1) ENNReal.toReal_nonneg
      gcongr
      exact hlen s ((PMF.mem_support_iff _ _).mpr h0)
  · simp [hs]

/-- Word candidate list for `(k n + m n)`-bit secrets with leaked `k n`-bit prefix word `xBits`:
enumerates the `q n` candidate words `xBits ++ Cslib.BitString.lowBits (m n) i`. -/
def bitStringSuffixWordCandidates (m q : ℕ → ℕ) (n : ℕ) (xBits : List Bool) :
    List (List Bool) :=
  (List.range (q n)).map fun i => xBits ++ Cslib.BitString.lowBits (m n) i

/-- `bitStringSuffixWordCandidates m q n xBits` has exact length `q n`. -/
@[simp] theorem length_bitStringSuffixWordCandidates (m q : ℕ → ℕ) (n : ℕ) (xBits : List Bool) :
    (bitStringSuffixWordCandidates m q n xBits).length = q n := by
  simp [bitStringSuffixWordCandidates]

private def bitStringSuffixCandidates (k m q : ℕ → ℕ) (n : ℕ) (x : BitString (k n)) :
    List (BitString (k n + m n)) :=
  (List.range (q n)).map fun i =>
    Fin.append x (BitString.ofList (m n) (Cslib.BitString.lowBits (m n) i))

private theorem toOuterMeasure_bitStringSuffixCandidates {k m q : ℕ → ℕ} {n : ℕ}
    (hq : q n ≤ 2 ^ m n) :
    ((uniformOfFintype (BitString (k n + m n))).toOuterMeasure
      {s | s ∈ bitStringSuffixCandidates k m q n
        (Fin.take (k n) (Nat.le_add_right (k n) (m n)) s)}).toReal =
      (q n : ℝ) / 2 ^ m n := by
  let e := ((@Fin.appendEquiv Bool (k n) (m n)).symm.trans (Equiv.prodComm _ _)).trans
    (Equiv.prodCongr (BitString.equivFin (m n)) (Equiv.refl _))
  rw [show {s | s ∈ bitStringSuffixCandidates k m q n
        (Fin.take (k n) (Nat.le_add_right (k n) (m n)) s)} = {s | ((e s).1 : ℕ) < q n} from
      Set.ext fun s => by
        simp only [Set.mem_ofPred_eq, bitStringSuffixCandidates, List.mem_map, List.mem_range]
        refine ⟨fun ⟨i, hi, hs⟩ => by
            rw [← hs]
            simpa [e, Fin.append_right, -Cslib.BitString.equivFin_symm_apply,
              Cslib.BitString.lowBits_eq_ofFn_equivFin_symm (m n) ⟨i, hi.trans_le hq⟩,
              BitString.ofList_ofFn] using hi,
          fun hlt => ⟨((e s).1 : ℕ), hlt, ?_⟩⟩
        rw [Cslib.BitString.lowBits_eq_ofFn_equivFin_symm (m n) (e s).1, BitString.ofList_ofFn]
        simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.prodComm_apply,
          Prod.fst_swap, Fin.appendEquiv_symm_apply, Equiv.symm_apply_apply]
        exact BitString.append_fstBits_sndBits s,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e
      (fun j : Fin (2 ^ m n) => (j : ℕ) < q n),
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp [show (Finset.univ.filter fun j : Fin (2 ^ m n) => (j : ℕ) < q n) =
      Finset.univ.map (Fin.castLEEmb hq) from Finset.ext fun j => by
    simpa using ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩]

/-- Uniform strict oracle-PPT certificate for `candScanWordDistinguisher` on prefix-leaked
BitStrings whenever `m` and `q` are computable in polynomial time in unary. -/
theorem isPPT_bitStringSuffix_candScan {k m q : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary) :
    (candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
      (fun r => encBitString (k r))).IsPPT (fun r => encBitString (k r)) :=
  isPPT_candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
    (fun r => encBitString (k r)) (by realize_ppt [bitStringSuffixWordCandidates])

/-- **Prefix-leaked BitString `q`-query sharpness lower bound**: for `q n ≤ 2 ^ m n`,
`candScanWordDistinguisher (bitStringSuffixWordCandidates m q)` achieves `roAdvantage` at least
`((q n : ℝ) / 2 ^ m n) * (1 - (q n : ℝ) / 2 ^ outLen n)`, matching `q * 2⁻¹ ^ m n` up to
collision probability `q n / 2 ^ outLen n`. -/
theorem roAdvantage_bitStringSuffix_candScan_ge (k m outLen q : ℕ → ℕ) {n : ℕ}
    (hq : q n ≤ 2 ^ m n) :
    ((q n : ℝ) / 2 ^ m n) * (1 - (q n : ℝ) / 2 ^ outLen n) ≤
      (roAdvantage (uniformOfFintype (BitString (k n + m n)))
        (Fin.take (k n) (Nat.le_add_right (k n) (m n)))
        (toBitStringRODistinguisher (fun r => k r + m r) outLen
          (candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
            (fun r => encBitString (k r))) n) : ℝ) := by
  rw [← toOuterMeasure_bitStringSuffixCandidates hq]
  simpa [Fintype.card_bool] using roAdvantage_toRODistinguisher_candScan_ge
    (X := fun r => BitString (k r)) (S := fun r => BitString (k r + m r))
    (T := fun r => BitString (outLen r)) (encS := encBitString (k n + m n))
    (decS := fun r w => (OracleCodec.bitString (k r + m r)).decodeQuery ((), w))
    (fun s => by simp [OracleCodec.bitString, encBitString_apply])
    (fun r => encBitString (outLen r)) _ _ (bitStringSuffixWordCandidates m q)
    (bitStringSuffixCandidates k m q n)
    (fun x => by
      simp [bitStringSuffixWordCandidates, bitStringSuffixCandidates, encBitString_apply,
        List.ofFn_fin_append, BitString.ofFn_ofList (Cslib.BitString.length_lowBits _ _)])
    (q := q n) (fun _ _ => by simp [bitStringSuffixCandidates])

end SharpnessAttack

end Cslib.Crypto.KeyDerivation
