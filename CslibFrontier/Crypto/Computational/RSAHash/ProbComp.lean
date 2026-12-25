/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Retry
import CslibFrontier.Foundations.Analysis.ENNRealGeomSum
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Fair-coin base sampling for the RSA hash

`rsaHashSampleBase n pk` samples the RSA hash base `y` from fair coins in strict polynomial time:
it runs up to `n` independent trials of drawing `pk.N.size + n` fair bits reduced modulo `pk.N`
(`ProbComp.sampleModNat`), returning the first residue coprime to `pk.N` and falling back to `1` if
all `n` trials fail. Every supported output is a unit modulo `pk.N` (and strictly below `pk.N` when
`1 < pk.N`).

For every RSA modulus `N = p * q` of distinct primes `p` and `q`, Euler's totient satisfies
`φ(N) / N = (1 - 1 / p)(1 - 1 / q) ≥ 1 / 3` (attained at `p = 2, q = 3`). Replacing the `n`
modular draws by exact uniform draws in `ZMod N` costs at most
`n * N / 2 ^ (N.size + n) ≤ n / 2 ^ n` in total variation distance
(`closeTo_replicate_sampleModIndex`), and `n` independent uniform trials miss the units with
probability at most `(2 / 3) ^ n` (`OracleComp.evalWith_retry_some`, `CloseTo.of_one_sub_mul_le`),
yielding total variation distance at most `(2 / 3) ^ n + n / 2 ^ n` between
`rsaHashSampleBase n desc.publicKey` and a uniform unit in `(ZMod desc.modulus)ˣ`
(`closeTo_rsaHashSampleBase`).

Key setup (`rsaHashSetupProb`) and the Theorem 10.7 collision-resistance transfer under fair-coin
sampling live in `CslibFrontier/Crypto/Computational/RSAHash.lean`.

## Main definitions

* `Cslib.Crypto.rsaHashSampleBase`: strict-PPT fair-coin base sampler returning a residue coprime
  to `pk.N`.

## Main results

* `Cslib.Crypto.rsaHashSampleBase_zero`: zero trials fall back to `1`.
* `Cslib.Crypto.coprime_of_mem_support_rsaHashSampleBase`,
  `Cslib.Crypto.lt_of_mem_support_rsaHashSampleBase`,
  `Cslib.Crypto.mem_support_rsaHashSampleBase_of_coprime`: support and unit-residue guarantees.
* `Cslib.Crypto.isPPTOn_rsaHashSampleBase`: uniform strict-PPT certificate for fair-coin base
  sampling.
* `Cslib.Crypto.closeTo_rsaHashSampleBase`: `(2 / 3) ^ n + n / 2 ^ n` total-variation distance
  bound against exact uniform unit sampling modulo `desc.modulus`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.2, Theorem 10.7, pp. 415–417.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Strict-PPT fair-coin sampler for the RSA hash base `y` modulo `pk.N`: run `n` independent
trials drawing `pk.N.size + n` fair bits reduced modulo `pk.N`, returning the first residue coprime
to `pk.N` (or falling back to `1` if all `n` trials are non-units). -/
@[expose] noncomputable def rsaHashSampleBase (n : ℕ) (pk : RSAPublicKey) : ProbComp ℕ := do
  let found ← OracleComp.retry (fun p : ℕ × Bool => p.2 = true)
    ((fun r => (r, decide (Nat.Coprime r pk.N))) <$> ProbComp.sampleModNat (pk.N.size + n) pk.N) n
  return match found with
    | some p => p.1
    | none => 1

/-- Zero trials of `rsaHashSampleBase` fall back immediately to `1`. -/
@[simp] theorem rsaHashSampleBase_zero (pk : RSAPublicKey) :
    rsaHashSampleBase 0 pk = pure 1 := rfl

/-! ### Support guarantees and strict-PPT certificate -/

/-- Every supported output of `rsaHashSampleBase n pk` is coprime to `pk.N`. -/
theorem coprime_of_mem_support_rsaHashSampleBase {n : ℕ} {pk : RSAPublicKey} {y : ℕ}
    (hy : y ∈ (ProbComp.eval (rsaHashSampleBase n pk)).support) :
    Nat.Coprime y pk.N := by
  simp only [rsaHashSampleBase, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨found, hfound, rfl⟩ := hy
  cases found with
  | none => exact Nat.coprime_one_left pk.N
  | some p =>
    rw [ProbComp.support_eval] at hfound
    obtain ⟨hgood, hmem⟩ := OracleComp.mem_supportWith_retry hfound
    have hmem' : p ∈ (ProbComp.eval
        ((fun r => (r, decide (Nat.Coprime r pk.N))) <$>
          ProbComp.sampleModNat (pk.N.size + n) pk.N)).support := by
      rwa [ProbComp.support_eval]
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem'
    obtain ⟨r, _, hr⟩ := hmem'
    cases hr
    exact of_decide_eq_true hgood

/-- Whenever `1 < pk.N`, every supported output of `rsaHashSampleBase n pk` lies below `pk.N`. -/
theorem lt_of_mem_support_rsaHashSampleBase {n : ℕ} {pk : RSAPublicKey} {y : ℕ}
    (hN : 1 < pk.N) (hy : y ∈ (ProbComp.eval (rsaHashSampleBase n pk)).support) :
    y < pk.N := by
  simp only [rsaHashSampleBase, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨found, hfound, rfl⟩ := hy
  cases found with
  | none => exact hN
  | some p =>
    rw [ProbComp.support_eval] at hfound
    obtain ⟨_, hmem⟩ := OracleComp.mem_supportWith_retry hfound
    have hmem' : p ∈ (ProbComp.eval
        ((fun r => (r, decide (Nat.Coprime r pk.N))) <$>
          ProbComp.sampleModNat (pk.N.size + n) pk.N)).support := by
      rwa [ProbComp.support_eval]
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem'
    obtain ⟨r, hr, hpr⟩ := hmem'
    cases hpr
    exact ProbComp.lt_of_mem_support_sampleModNat (Nat.zero_lt_of_lt hN) hr

/-- For `0 < n`, every unit residue `y < pk.N` coprime to `pk.N` lies in the support of
`rsaHashSampleBase n pk`. -/
theorem mem_support_rsaHashSampleBase_of_coprime {n : ℕ} (hn : 0 < n) {pk : RSAPublicKey} {y : ℕ}
    (hy : y < pk.N) (hcop : Nat.Coprime y pk.N) :
    y ∈ (ProbComp.eval (rsaHashSampleBase n pk)).support := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [rsaHashSampleBase, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  refine ⟨some (y, true), ?_, rfl⟩
  rw [OracleComp.retry_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨(y, true), ?_, by simp⟩
  rw [ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨y, ?_, by simp [decide_eq_true hcop]⟩
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff]
  have hy2 : y < 2 ^ (pk.N.size + (k + 1)) :=
    (hy.trans (Nat.lt_size_self pk.N)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.le_add_right _ _))
  exact ⟨⟨y, hy2⟩, Probability.PMF.mem_support_uniformOfFintype _, Nat.mod_eq_of_lt hy⟩

/-- `rsaHashSampleBase` is uniformly strict PPT in `(1ⁿ, pk)` with binary natural output. -/
theorem isPPTOn_rsaHashSampleBase :
    IsPPTOn (encProd encUnary encRSAPublicKey) encNat
      (fun p : ℕ × RSAPublicKey => rsaHashSampleBase p.1 p.2) := by
  have _ : ComputableInPolyTime Nat.size encNat encUnary := ComputableInPolyTime.binary_size
  have hwidth : ComputableInPolyTime (fun p : ℕ × RSAPublicKey => p.2.N.size + p.1)
      (encProd encUnary encRSAPublicKey) encUnary := by
    realize_ppt
  have hsample : IsPPTOn (encProd encUnary encRSAPublicKey) encNat
      (fun p : ℕ × RSAPublicKey => ProbComp.sampleModNat (p.2.N.size + p.1) p.2.N) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  have _ := @ComputableInPolyTime.binary_gcd'
  have hattempt : IsPPTOn (encProd encUnary encRSAPublicKey) (encProd encNat encBool)
      (fun p : ℕ × RSAPublicKey =>
        (fun r => (r, decide (Nat.Coprime r p.2.N))) <$>
          ProbComp.sampleModNat (p.2.N.size + p.1) p.2.N) :=
    hsample.map_with (by realize_ppt [Nat.Coprime])
  have hretry := hattempt.retry (good := Prod.snd) (fuel := Prod.fst) (by realize_ppt)
    (by realize_ppt)
  refine (hretry.map (f := fun found : Option (ℕ × Bool) =>
      match found with | some p => p.1 | none => 1) (by realize_ppt)).congr fun p => ?_
  simp only [rsaHashSampleBase, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, Function.comp_def]

/-! ### Statistical closeness to ideal uniform unit sampling -/

/-- For distinct primes `p` and `q`, Euler's totient satisfies `p * q ≤ 3 * φ(p * q)` (attained at
`p = 2, q = 3`). -/
private theorem mul_le_three_mul_totient {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p * q ≤ 3 * (p * q).totient := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
    Nat.totient_prime hq]
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases hp2.eq_or_lt with rfl | hp3
  · omega
  · rcases hq2.eq_or_lt with rfl | hq3
    · omega
    · zify [hp.one_le, hq.one_le] at hp3 hq3 ⊢
      nlinarith

/-- For distinct primes `p` and `q`, the non-unit fraction `1 - φ(p * q) / (p * q)` is at most
`2 / 3`. -/
private theorem one_sub_totient_mul_inv_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    1 - ((p * q).totient : ℝ≥0∞) * ((p * q : ℕ) : ℝ≥0∞)⁻¹ ≤ 2 / 3 := by
  have h3 : ((p * q : ℕ) : ℝ≥0∞) ≤ 3 * ((p * q).totient : ℝ≥0∞) := by
    exact_mod_cast mul_le_three_mul_totient hp hq hpq
  have hdiv : (1 : ℝ≥0∞) / 3 ≤ ((p * q).totient : ℝ≥0∞) * ((p * q : ℕ) : ℝ≥0∞)⁻¹ :=
    calc (1 : ℝ≥0∞) / 3 = (3 : ℝ≥0∞)⁻¹ * (((p * q : ℕ) : ℝ≥0∞) * ((p * q : ℕ) : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (mul_pos hp.pos hq.pos).ne')
              (ENNReal.natCast_ne_top _), mul_one, one_div]
      _ ≤ (3 : ℝ≥0∞)⁻¹ * (3 * ((p * q).totient : ℝ≥0∞) * ((p * q : ℕ) : ℝ≥0∞)⁻¹) := by gcongr
      _ = ((p * q).totient : ℝ≥0∞) * ((p * q : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by finiteness),
              one_mul]
  rw [show (2 : ℝ≥0∞) / 3 = 1 - 1 / 3 from (ENNReal.sub_eq_of_eq_add (by finiteness)
    (by rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by finiteness)])).symm]
  exact tsub_le_tsub_left hdiv 1

/-- Under one ideal uniform draw in `ZMod N`, the coprimality check passes with mass `φ(N) / N`. -/
private theorem eval_idealAttempt_good (N : ℕ) [NeZero N] :
    (ProbComp.eval ((fun r => (r, decide (Nat.Coprime r N))) <$>
        (ZMod.val <$> ProbComp.uniform (ZMod N)))).toOuterMeasure {p : ℕ × Bool | p.2 = true} =
      (N.totient : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : (Finset.univ.filter fun x : ZMod N => x.val.Coprime N).card = N.totient := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (ZMod.unitsEquivCoprime.trans
      (Equiv.subtypeEquivRight fun x => by simp)), ZMod.card_units_eq_totient]
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    show ZMod.val ⁻¹' ((fun r => (r, decide (r.Coprime N))) ⁻¹' {p : ℕ × Bool | p.2 = true}) =
      {x : ZMod N | x.val.Coprime N} from Set.ext fun _ => by simp,
    Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq, hcard, ZMod.card]

/-- Under one ideal uniform draw in `ZMod N`, each unit `u` is returned as `(u.val, true)` with
mass `N⁻¹`. -/
private theorem eval_idealAttempt_unit (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ProbComp.eval ((fun r => (r, decide (Nat.Coprime r N))) <$>
        (ZMod.val <$> ProbComp.uniform (ZMod N))) ((u : ZMod N).val, true) =
      (N : ℝ≥0∞)⁻¹ := by
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp,
    ← decide_eq_true (ZMod.val_coe_unit_coprime u)]
  exact (Probability.PMF.map_apply_of_injective _
    (f := (fun r => (r, decide (r.Coprime N))) ∘ ZMod.val)
    (fun _ _ h => ZMod.val_injective N (congrArg Prod.fst h)) (u : ZMod N)).trans
    (by rw [Probability.PMF.uniformOfFintype_apply, ZMod.card])

/-- Running `OracleComp.retry` for `k` attempts and taking `fallback` on failure has the same law
as drawing `k` independent samples via `OracleComp.replicate` and taking the first passing entry. -/
private theorem eval_retry_eq_replicate_firstSuccess (attempt : ProbComp ℕ) (good : ℕ → Bool)
    (fallback k : ℕ) :
    ProbComp.eval (do
      let found ← OracleComp.retry (fun p : ℕ × Bool => p.2 = true)
        ((fun r => (r, good r)) <$> attempt) k
      return match found with | some p => p.1 | none => fallback) =
    (ProbComp.eval (OracleComp.replicate k attempt)).map
      (fun xs => firstSuccess fallback (xs.map fun r => if good r then some r else none)) := by
  induction k with
  | zero =>
    simp [OracleComp.retry_zero, OracleComp.replicate, firstSuccess_nil, pmf_norm]
  | succ k ih =>
    simp only [OracleComp.retry_succ, OracleComp.replicate_succ, pmf_norm]
    congr 1 with r : 1
    by_cases hg : good r
    · simp only [hg, ↓reduceIte, List.map_cons, firstSuccess_cons, Option.getD_some, PMF.map,
        PMF.bind_const, pmf_norm]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, List.map_cons, firstSuccess_cons,
        Option.getD_none]
      simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] using ih

/-- **Total-variation distance bound for fair-coin base sampling:** on every valid `RSADesc`,
`rsaHashSampleBase n desc.publicKey` is within `(2 / 3) ^ n + n / 2 ^ n` of the exact uniform unit
residue law modulo `desc.modulus`. -/
theorem closeTo_rsaHashSampleBase (desc : RSADesc) (n : ℕ) :
    CloseTo (ProbComp.eval (rsaHashSampleBase n desc.publicKey))
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map
        fun y : (ZMod desc.modulus)ˣ => (y : ZMod desc.modulus).val)
      ((2 / 3 : ℝ≥0) ^ n + (n : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  let N := desc.modulus
  have : Fact (1 < N) := ⟨desc.modulus_gt_one⟩
  let sel : List ℕ → ℕ := fun xs =>
    firstSuccess 1 (xs.map fun r => if decide (Nat.Coprime r N) = true then some r else none)
  have hmod : CloseTo
      (((PMF.uniformOfFintype (Fin n → ZMod N)).map fun v => List.ofFn fun j => (v j).val).map sel)
      (ProbComp.eval (rsaHashSampleBase n desc.publicKey)) ((n : ℝ≥0∞) / 2 ^ n) := by
    rw [rsaHashSampleBase, eval_retry_eq_replicate_firstSuccess]
    have hrep := ProbComp.closeTo_replicate_sampleModIndex n (N.size + n) N
    rw [ProbComp.sampleModIndex_eq_sampleModNat _ desc.modulus_pos] at hrep
    refine (hrep.map sel).mono ?_
    rw [pow_add, mul_comm (2 ^ N.size), ← ENNReal.mul_div_mul_right (n : ℝ≥0∞) (2 ^ n)
      (show (2 : ℝ≥0∞) ^ N.size ≠ 0 by positivity) (by finiteness)]
    exact ENNReal.div_le_div_right
      (mul_le_mul_right (by exact_mod_cast (Nat.lt_size_self N).le) _) _
  let att : ProbComp (ℕ × Bool) :=
    (fun r => (r, decide (Nat.Coprime r N))) <$> (ZMod.val <$> ProbComp.uniform (ZMod N))
  let q : ℝ≥0∞ := (ProbComp.eval att).toOuterMeasure {p : ℕ × Bool | ¬ p.2 = true}
  have hq_le : q ≤ 2 / 3 := by
    rw [show q = (ProbComp.eval att).toOuterMeasure {p : ℕ × Bool | p.2 = true}ᶜ from rfl,
      Probability.PMF.toOuterMeasure_compl, eval_idealAttempt_good]
    exact one_sub_totient_mul_inv_le desc.hp desc.hq desc.hpq
  have hideal : CloseTo
      (((PMF.uniformOfFintype (Fin n → ZMod N)).map fun v => List.ofFn fun j => (v j).val).map sel)
      ((PMF.uniformOfFintype (ZMod N)ˣ).map fun y : (ZMod N)ˣ => (y : ZMod N).val)
      ((2 / 3 : ℝ≥0∞) ^ n) := by
    rw [← ProbComp.eval_replicate_of_uniform n (ZMod.val <$> ProbComp.uniform (ZMod N)) ZMod.val
        (by rw [ProbComp.eval_map, ProbComp.eval_uniform]),
      ← eval_retry_eq_replicate_firstSuccess]
    refine CloseTo.of_one_sub_mul_le fun y => ?_
    by_cases hy : ∃ u : (ZMod N)ˣ, (u : ZMod N).val = y
    · obtain ⟨u, rfl⟩ := hy
      have h1q : 1 - q = (N.totient : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
        rw [← eval_idealAttempt_good N, ← Probability.PMF.toOuterMeasure_compl]
        exact congrArg _ (Set.ext fun _ => by simp)
      refine (mul_le_mul_left (tsub_le_tsub_left (pow_le_pow_left hq_le n) 1) _).trans ?_
      rw [Probability.PMF.map_apply_of_injective _ (f := fun y : (ZMod N)ˣ => (y : ZMod N).val)
          (fun _ _ h => Units.ext (ZMod.val_injective N h)) u,
        Probability.PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient,
        ← Cslib.ForMathlib.ENNReal.one_sub_mul_geom_sum
          (hq_le.trans (ENNReal.div_le_of_le_mul (by norm_num))) n,
        h1q, mul_right_comm, mul_right_comm _ (N : ℝ≥0∞)⁻¹,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr desc.modulus_pos).ne')
          (ENNReal.natCast_ne_top _), one_mul, ProbComp.eval_bind]
      refine le_trans (le_of_eq ?_) (Probability.PMF.le_map_apply
        (ProbComp.eval (OracleComp.retry (fun p : ℕ × Bool => p.2 = true) att n))
        (fun found : Option (ℕ × Bool) => match found with | some p => p.1 | none => 1)
        (some ((u : ZMod N).val, true)))
      rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_some, ite_eq_left rfl,
        ← ProbComp.eval_eq_evalWith, eval_idealAttempt_unit]
    · rw [Probability.PMF.map_apply_eq_zero_of_forall_ne _ (b := y) fun u _ h => hy ⟨u, h⟩,
        mul_zero]
      exact zero_le
  refine (hmod.symm.trans hideal).mono (le_of_eq ?_)
  rw [add_comm, ENNReal.coe_add, ENNReal.coe_div (by positivity), ENNReal.coe_natCast,
    ENNReal.coe_pow]
  norm_num

end Cslib.Crypto
