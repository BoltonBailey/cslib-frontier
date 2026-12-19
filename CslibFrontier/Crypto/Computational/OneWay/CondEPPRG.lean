/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Regularity
public import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Hybrid
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.NatLog

/-!
# Conditional Entropy-Preserving Pseudorandom Generators from One-Way Functions

This module formalizes conditional entropy-preserving pseudorandom generators
($\mu$-condEP-PRGs) and their construction from one-way functions following
[Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020]. All section,
definition, theorem, lemma, and page locators follow the full version `arXiv:2009.11514v1`
(and ECCC TR20-052): Section 5 (Definition 5.1, §5.1, p. 11; Lemma 5.1, §5.3, p. 14; Lemma 5.2,
§5.3, p. 15; Theorem 5.5, §5.3, p. 15) and Appendix A (printed pp. 21–23, PDF pp. 22–24).

Regularity buckets (`CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Regularity`) are
re-exported publicly; internal generator, leftover-hash, and Goldreich–Levin hybrid scaffolding
lives in `CondEPPRG.LeftoverHash` and `CondEPPRG.Hybrid`.

## Main definitions

* `Cslib.Crypto.condEPPRGRealGame`, `Cslib.Crypto.condEPPRGIdealGame`: conditional real and ideal
  distinguishing experiments built from `Cslib.Crypto.distinguishingGame`.
* `Cslib.Crypto.CondEPPRG`: $(\mu, \gamma)$-conditional entropy-preserving pseudorandom generator
  with entropy-loss constant $\alpha$
  ([Liu and Pass, Definition 5.1, §5.1, p. 11 of arXiv:2009.11514v1][LiuPass2020]).

## Main results

* `Cslib.Crypto.OneWay.exists_condEPPRG`: every one-way function yields a
  $(1 / n^\delta, \gamma)$-condEP-PRG for any prescribed stretch factor $\gamma$ and polynomial
  security exponent $\delta$
  ([Liu and Pass, Theorem 5.5, §5.3, p. 15 of arXiv:2009.11514v1][LiuPass2020]).

## References

* [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Section 5 and Appendix A).
-/

public section

namespace Cslib.Crypto

open Probability Probability.PMF BitString Filter Turing.MultiTapeTM CondEPPRGInternal
open scoped NNReal ENNReal Cslib.Crypto.CondEPPRGInternal.GenCfg

/-! ### Definition 5.1: Conditional entropy-preserving PRG -/

/-- Conditional real experiment for generator `G` sampled over nonempty seed sets `E n`, built
from `Cslib.Crypto.distinguishingGame`. -/
@[expose] noncomputable def condEPPRGRealGame (G : List Bool → List Bool)
    (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty)
    (adversary : Distinguisher) (n : ℕ) : Game :=
  distinguishingGame (((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G) (adversary n)

/-- Ideal uniform experiment for a conditional PRG with log-stretch `γ`, built from
`Cslib.Crypto.distinguishingGame`. -/
@[expose] noncomputable def condEPPRGIdealGame (γ : ℕ) (adversary : Distinguisher)
    (n : ℕ) : Game :=
  distinguishingGame (BitString.uniformList (n + γ * Nat.log 2 n)) (adversary n)

/-- **[Liu and Pass, Definition 5.1, §5.1, p. 11 of arXiv:2009.11514v1][LiuPass2020]: Conditional
entropy-preserving pseudorandom generator ($\mu$-condEP-PRG).**
A deterministic polynomial-time function $G : \{0, 1\}^* \to \{0, 1\}^*$ is a
$(\mu, \gamma)$-condEP-PRG with entropy-loss constant $\alpha$ if:
1. $G$ is computable in polynomial time (`ComputableInPolyTime G encBits encBits`),
2. $G$ stretches every $n$-bit seed $z \in \{0, 1\}^n$ to length
   $n + \gamma \lfloor \log_2 n \rfloor$,
3. there exists a sequence of nonempty conditioning events $E_n \subseteq \{0, 1\}^n$ such that:
   - **(Conditional pseudorandomness):** For every uniform strict PPT distinguisher $\mathcal{A}$,
     eventually in $n$, the distinguishing advantage between $G(U_n \mid E_n)$ and
     $U_{n + \gamma \lfloor \log_2 n \rfloor}$ is at most $\mu(n)$ (`≤ μ n`; note that
     [LiuPass2020], Definition 2.6, p. 9 writes strict `< μ(n)`),
   - **(Conditional entropy preservation):** Eventually in $n$, the Shannon entropy of
     $G(U_n \mid E_n)$ (base 2) is at least $n - \alpha \lfloor \log_2 n \rfloor$.

Deviations from Definition 5.1: `γ` and `α` are natural numbers with `Nat.log 2 n` (`⌊log₂ n⌋`) in
place of real constants and `log n`; `α` is an explicit parameter of `CondEPPRG` rather than
existentially quantified; `E n` is explicitly required to be nonempty; distinguishers are uniform
strict PPT (`IsPPT encBool`) rather than general PPT machines clocked only in `1^n`; and the
distinguishing bound uses `≤ μ n` instead of `< μ(n)`. -/
@[expose] def CondEPPRG (G : List Bool → List Bool) (μ : ℕ → ℝ) (γ α : ℕ) : Prop :=
  ComputableInPolyTime G encBits encBits ∧
  (∀ z : List Bool, (G z).length = z.length + γ * Nat.log 2 z.length) ∧
  ∃ (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty),
    (∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∀ᶠ n : ℕ in atTop,
        (Game.advantage (condEPPRGRealGame G E hE adversary n)
          (condEPPRGIdealGame γ adversary n) : ℝ) ≤ μ n) ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤
        PMF.entropy ((PMF.uniformOfFinset (E n) (hE n)).map fun x =>
          BitString.ofList (n + γ * Nat.log 2 n) (G (List.ofFn x))))

/-! ### Asymptotic parameter bounds and Theorem 5.5 -/

private theorem pow_le_two_pow_two_mul_log (B : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    k ^ B ≤ 2 ^ (2 * B * Nat.log 2 k) := by
  have hlog : 1 ≤ Nat.log 2 k := by nat_log
  have : (Nat.log 2 k + 1) * B ≤ 2 * B * Nat.log 2 k := by nlinarith
  nat_log

private theorem eventually_coreSeedLen_succ_le_pow (cfg : GenCfg) {c_i d_i : ℕ}
    (himg : ∀ k, cfg.imgLen k ≤ c_i * (k + 1) ^ d_i) :
    ∀ᶠ k : ℕ in atTop, cfg.coreSeedLen (k + 1) ≤ k ^ (d_i + 4) := by
  filter_upwards [eventually_ge_atTop (max 8 (c_i * 2 ^ d_i + 2 * cfg.d + cfg.γCore + 4))] with
    k hk
  have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : c_i * 2 ^ d_i + 2 * cfg.d + cfg.γCore + 4 ≤ k := le_trans (le_max_right _ _) hk
  have hlog := Nat.log_le_self 2 (k + 1)
  have himg_k1 : cfg.imgLen (k + 1) ≤ k ^ (d_i + 1) := by
    have h1 := (himg (k + 1)).trans (Nat.mul_le_mul_left c_i
      (Nat.pow_le_pow_left (by omega : k + 2 ≤ 2 * k) d_i))
    rw [mul_pow, ← mul_assoc] at h1
    exact h1.trans ((Nat.mul_le_mul_right _ (by omega)).trans_eq (pow_succ' k d_i).symm)
  have hh2 : cfg.h2Rows (k + 1) ≤ 2 * k ^ 2 := by
    have := Nat.mul_le_mul_left cfg.d hlog
    have := Nat.mul_le_mul_left cfg.γCore hlog
    have hlin : cfg.h2Rows (k + 1) ≤ (2 * cfg.d + cfg.γCore + 3) * (k + 1) := by
      rw [show (2 * cfg.d + cfg.γCore + 3) * (k + 1) =
        2 * (cfg.d * (k + 1)) + cfg.γCore * (k + 1) + 3 * (k + 1) by ring]
      grind
    exact hlin.trans <|
      (Nat.mul_le_mul (by omega : 2 * cfg.d + cfg.γCore + 3 ≤ k)
        (by omega : k + 1 ≤ 2 * k)).trans_eq (by ring)
  have : k + 1 ≤ 2 * k := by omega
  have : regWidth (k + 1) + (k + 1) ≤ k ^ 2 := by
    unfold regWidth
    nlinarith
  have : regWidth (k + 1) + (k + 1) ≤ k ^ (d_i + 3) := by nat_log
  have : (k + 1) * cfg.imgLen (k + 1) ≤ 2 * k ^ (d_i + 3) := by nat_log
  have : cfg.h2Rows (k + 1) * (k + 1) ≤ 4 * k ^ (d_i + 3) :=
    (by nlinarith : cfg.h2Rows (k + 1) * (k + 1) ≤ 4 * k ^ 3).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold GenCfg.coreSeedLen
  rw [pow_succ']
  nlinarith

private theorem sqrt_lhl_err_le {E δ k n : ℕ} (hk : 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E) :
    Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (2 * (E * (2 * δ + 4) + 4) * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := by
  have hnat : 2 * (k + 1) * (16 * n ^ (2 * δ + 4)) ≤
      2 ^ (2 * (E * (2 * δ + 4) + 4) * Nat.log 2 k) := by
    have : 2 * (k + 1) ≤ k ^ 2 := by nlinarith
    have : 16 ≤ k ^ 2 := by nlinarith
    have : 2 * (k + 1) * (16 * n ^ (2 * δ + 4)) ≤ k ^ (E * (2 * δ + 4) + 4) := by nat_log
    exact this.trans (by simpa only [mul_assoc] using pow_le_two_pow_two_mul_log _ (by omega))
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (4 * (n : ℝ) ^ (δ + 2)) ^ 2 = 16 * (n : ℝ) ^ (2 * δ + 4) by ring]
  exact_mod_cast hnat

private theorem inv_term_le (cfg : GenCfg) {E δ k n m csSucc : ℕ} {succProb : ℝ}
    (hk : 2 * cfg.d + cfg.γCore + 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E)
    (hcs : csSucc ≤ k ^ E) (hm : m ≤ cfg.mMax k)
    (hsucc : succProb ≤ 1 / ((k + 1 : ℝ) ^ (2 * cfg.d + cfg.γCore + E * δ + E + 10))) :
    (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) * (dyadicSize csSucc : ℝ) *
      (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) * succProb ≤ 1 / (4 * (n : ℝ) ^ δ) := by
  let D_inv := 2 * cfg.d + cfg.γCore + E * δ + E + 10
  have hm' : m ≤ (2 * cfg.d + cfg.γCore + 1) * Nat.log 2 k + 1 := by
    rw [show (2 * cfg.d + cfg.γCore + 1) * Nat.log 2 k =
      2 * (cfg.d * Nat.log 2 k) + cfg.γCore * Nat.log 2 k + Nat.log 2 k by ring]
    grind
  have : 2 ^ (m + 1) ≤ k ^ (2 * cfg.d + cfg.γCore + 2) := by
    have : 2 ^ (m + 1) ≤ 4 * 2 ^ ((2 * cfg.d + cfg.γCore + 1) * Nat.log 2 k) := by nat_log
    have : 2 ^ ((2 * cfg.d + cfg.γCore + 1) * Nat.log 2 k) ≤ k ^ (2 * cfg.d + cfg.γCore + 1) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
    nat_log
  have : dyadicSize m ≤ k ^ 3 := by
    have := dyadicSize_le m
    have := Nat.mul_le_mul_left (2 * cfg.d + cfg.γCore + 1) (Nat.log_le_self 2 k)
    have : dyadicSize m ≤ k * k * k := by nlinarith
    nat_log
  have : dyadicSize csSucc ≤ k ^ (E + 1) := by
    have := dyadicSize_le csSucc
    have := Nat.one_le_pow E k (by omega)
    have : dyadicSize csSucc ≤ 4 * k ^ E := by omega
    nat_log
  have : dyadicSize (k + 1) ≤ k ^ 2 := (dyadicSize_le _).trans (by nlinarith)
  have : 4 * (k + 1) ≤ k ^ 2 := by nlinarith
  have hP : (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) * (dyadicSize csSucc : ℝ) *
      (dyadicSize (k + 1) : ℝ) * (4 * (k + 1 : ℝ)) * (n : ℝ) ^ δ ≤ (k + 1 : ℝ) ^ D_inv := by
    exact_mod_cast (by
      dsimp only [D_inv]
      nat_log : _ ≤ k ^ D_inv).trans (Nat.pow_le_pow_left (by omega) D_inv)
  refine (mul_le_mul_of_nonneg_left hsucc (by positivity)).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hnonneg : (0 : ℝ) ≤ (k + 1 : ℝ) ^ D_inv := by positivity
  linarith [show (1 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) * (dyadicSize csSucc : ℝ) *
      (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) * (4 * (n : ℝ) ^ δ) =
      (1 / 2) * ((2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) * (dyadicSize csSucc : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (4 * (k + 1 : ℝ)) * (n : ℝ) ^ δ) by ring]

private theorem fullGen_condSeedSet_advantage_le (ic : InvCfg)
    (himgLen : ∀ x, (ic.g x).length = ic.imgLen x.length) (E δ : ℕ)
    (hd : ic.d = 2 * (E * (2 * δ + 4) + 4)) (hγCore : ic.γCore = ic.γ * (2 * E))
    (hdeg : ic.deg = E * (δ + 2) + 2)
    (r : ∀ k, Fin (k + 1)) (hS : ∀ k, (ic.bucket (r k)).Nonempty)
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (ic.bucket (r k)).card)
    (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      ic.cEval * ((encProd encUnary encBits a).length + 1) ^ ic.dEval ≤ length →
      ProbComp.eval (adversary a.1 a.2) = (BitString.uniformList length).map (ic.evaluate a))
    {n : ℕ} (hn0 : ic.coreSeedLen 0 ≤ n)
    (hk_min : 2 * ic.d + ic.γCore + ic.γ + 8 ≤ ic.param n)
    (hk_2d : 2 * (ic.d * Nat.log 2 (ic.param n)) ≤ ic.param n)
    (hgap : (r (ic.param n)).val + ic.d * Nat.log 2 (ic.param n) ≤ ic.param n)
    (hcs_pow : ic.coreSeedLen (ic.param n + 1) ≤ ic.param n ^ E)
    (hinv_le : (Game.succProbability (ProbComp.eval (inversionGame ic.g ic.condInverter
        (ic.param n))) : ℝ) ≤
      1 / ((ic.param n + 1 : ℝ) ^ (2 * ic.d + ic.γCore + E * δ + E + 10))) :
    (Game.advantage
      (condEPPRGRealGame ic.fullGen (ic.condSeedSet r) (ic.condSeedSet_nonempty r hS) adversary n)
      (condEPPRGIdealGame ic.γ adversary n) : ℝ) ≤ 1 / (n : ℝ) ^ δ := by
  simp only [condEPPRGRealGame, condEPPRGIdealGame, distinguishingGame_eq_bind,
    PMF.monad_bind_eq_bind]
  set k := ic.param n
  have hfits : ic.coreSeedLen k ≤ n := by grind
  have hn_le_pow : n ≤ k ^ E := by grind
  have hk_lt_n : k < n := by grind
  have hn_pos : 1 ≤ n := by grind
  have hm_le_mMax : ic.mActual k n ≤ ic.mMax k := by
    have hlog := (Nat.log_mono_right (hn_le_pow.trans
      (pow_le_two_pow_two_mul_log E (by omega)))).trans_eq (Nat.log_pow Nat.one_lt_two _)
    have := Nat.mul_le_mul_left ic.γ hlog
    rw [← Nat.mul_assoc, ← hγCore] at this
    grind
  have hm_le_n2 : ic.mActual k n ≤ n ^ 2 := by
    have := Nat.mul_le_mul_left ic.γ (Nat.log_le_self 2 n)
    have : ic.mActual k n ≤ (ic.γ + 1) * n := by
      rw [show (ic.γ + 1) * n = ic.γ * n + n by ring]
      grind
    nlinarith
  have hdist := ic.dist_condSeedSet_uniform_le r hS adversary hlaw hfits hk_2d hgap
    (by grind) himgLen (hdense k)
  have hlhl_err : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (ic.d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := hd ▸ sqrt_lhl_err_le (δ := δ) (by omega) hn_pos hn_le_pow
  have hterm1 : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (ic.d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) :=
    hlhl_err.trans <| one_div_le_one_div_of_le (by positivity) <| mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_le_pow_right hn_pos (Nat.le_add_right δ 2)) (by norm_num)
  have hterm2 : (ic.mActual k n : ℝ) / (2 * (GoldreichLevin.precision ic.deg k : ℝ)) ≤
      1 / (4 * (n : ℝ) ^ δ) := by
    have hprec := GoldreichLevin.precision_pos ic.deg k
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, hdeg]
    have : 4 ≤ k ^ 2 := by nlinarith
    have : E * (δ + 2) = E * δ + E * 2 := Nat.mul_add E δ 2
    have hnat : 4 * n ^ δ * ic.mActual k n ≤ k ^ (E * (δ + 2) + 2) := by nat_log
    exact_mod_cast hnat.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.le_mul_of_pos_left _ two_pos))
  have hterm3 : (ic.mActual k n : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (ic.d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := by
    have hs := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith : (1 : ℝ) ≤ 2 * (k + 1 : ℝ)) (by positivity))).trans hlhl_err
    refine (mul_le_mul (by exact_mod_cast hm_le_n2 : (ic.mActual k n : ℝ) ≤ (n : ℝ) ^ 2) hs
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add (n : ℝ) δ 2]
    field_simp
  have hterm4 := inv_term_le ic.toGenCfg (by omega) hn_pos hn_le_pow hcs_pow hm_le_mMax hinv_le
  dsimp only [k] at hdist hterm1 hterm2 hterm3 hterm4
  linarith only [hdist, hterm1, hterm2, hterm3, hterm4,
    show 4 * (1 / (4 * (n : ℝ) ^ δ)) = 1 / (n : ℝ) ^ δ by ring]

/-- **[Liu and Pass, Theorem 5.5, §5.3, p. 15 of arXiv:2009.11514v1][LiuPass2020]: Every one-way
function yields a conditional entropy-preserving pseudorandom generator.**
For every one-way function $f : \{0, 1\}^* \to \{0, 1\}^*$ and every prescribed polynomial
security exponent $\delta \in \mathbb{N}$ and stretch constant $\gamma \in \mathbb{N}$, there
exist a deterministic polynomial-time generator $G : \{0, 1\}^* \to \{0, 1\}^*$ and an
entropy-loss constant $\alpha \in \mathbb{N}$ such that $G$ is a $(1 / n^\delta, \gamma)$-condEP-PRG
with entropy loss $\alpha$. -/
theorem OneWay.exists_condEPPRG {f : List Bool → List Bool} (hf : OneWay f) (δ γ : ℕ) :
    ∃ (G : List Bool → List Bool) (α : ℕ),
      CondEPPRG G (fun n => 1 / (n : ℝ) ^ δ) γ α := by
  obtain ⟨g, imgLen, hg, himgLen, himgLen_poly⟩ := hf.exists_fixedOutputLength
  obtain ⟨c_i, d_i, himg_raw⟩ := hg.polyTime.polyBounded_length.exists_le
  let E := d_i + 4
  let cfg : GenCfg := ⟨g, imgLen, 2 * (E * (2 * δ + 4) + 4), γ * (2 * E), γ⟩
  let r (k : ℕ) : Fin (k + 1) := (exists_regularity_bucket (cfg.fn k)).choose
  have hS k := (exists_regularity_bucket (cfg.fn k)).choose_spec.1
  have hdense k := (exists_regularity_bucket (cfg.fn k)).choose_spec.2.1
  have hparam_tendsto := GeneratorReindex.parameter_tendsto cfg.coreSeedLen
  have hev_k_base : ∀ᶠ k : ℕ in atTop,
      (2 * cfg.d + cfg.γCore + cfg.γ + 8 ≤ k) ∧ (2 * (cfg.d * Nat.log 2 k) ≤ k) ∧
      ((r k).val + cfg.d * Nat.log 2 k ≤ k) ∧ (cfg.coreSeedLen (k + 1) ≤ k ^ E) := by
    filter_upwards [eventually_ge_atTop (2 * cfg.d + cfg.γCore + cfg.γ + 8),
      Nat.eventually_add_mul_log_le 0 (2 * cfg.d) Nat.one_lt_two,
      eventually_regularity_gap hg himgLen r hdense cfg.d,
      eventually_coreSeedLen_succ_le_pow cfg fun k => by
        simpa only [encBits_apply, himgLen, List.length_replicate] using
          himg_raw (List.replicate k false)] with k hk1 hk2 hk3 hk4
    exact ⟨hk1, by simpa only [Nat.zero_add, Nat.mul_assoc] using hk2, hk3, hk4⟩
  refine ⟨cfg.fullGen, 2 * cfg.d + 4, cfg.computableInPolyTime_fullGen hg.polyTime himgLen_poly,
    cfg.length_fullGen, cfg.condSeedSet r, cfg.condSeedSet_nonempty r hS, ?_, ?_⟩
  · intro adversary hadv
    obtain ⟨cEval, dEval, evaluate, hevaluate, -, hlaw⟩ := hadv.exists_total_seeded_evaluator
    let ic : InvCfg := ⟨cfg, evaluate, cEval, dEval, E * (δ + 2) + 2⟩
    have hinv_neg := (hg.inversion_negligible _
      (ic.isPPT_condInverter hg.polyTime himgLen_poly hevaluate)).eventually_le_inv_polynomial
        (p := fun k => (k + 1) ^ (2 * cfg.d + cfg.γCore + E * δ + E + 10))
        (by fun_prop) (fun k => by positivity)
    filter_upwards [eventually_ge_atTop (cfg.coreSeedLen 0),
      hparam_tendsto.eventually (hev_k_base.and hinv_neg)] with
      n hn0 ⟨⟨hk_min, hk_2d, hgap, hcs_pow⟩, hinv_le⟩
    exact fullGen_condSeedSet_advantage_le ic himgLen E δ rfl rfl rfl r hS hdense adversary hlaw
      hn0 hk_min hk_2d hgap hcs_pow
      (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hinv_le)
  · filter_upwards [eventually_ge_atTop (cfg.coreSeedLen 0),
      Nat.eventually_le_log 1 Nat.one_lt_two,
      hparam_tendsto.eventually hev_k_base] with
      n hn0 hlog_n1 ⟨hk_min, hk_2d, hgap, hcs_pow⟩
    set k := cfg.param n
    have hk8 : 8 ≤ k := le_trans (by omega) hk_min
    have hfits : cfg.coreSeedLen k ≤ n := by grind
    have ⟨hn_le_pow, hk_lt_n, hn_pos⟩ : n ≤ k ^ E ∧ k < n ∧ 1 ≤ n := ⟨by grind, by grind, by grind⟩
    have hloss := cfg.lhlLoss_lt hfits (by omega) hk_2d
    have hlhl_pos : 0 < cfg.lhlPrefixLen k n := Nat.sub_pos_of_lt hloss
    have hlog_kn := Nat.log_mono_right (b := 2) hk_lt_n.le
    have hloss_le : ((2 * (cfg.d * Nat.log 2 k) + Nat.log 2 k + 1 : ℕ) : ℝ) + 2 ≤
        ((2 * cfg.d + 4 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) := by
      exact_mod_cast (by nlinarith :
        2 * (cfg.d * Nat.log 2 k) + Nat.log 2 k + 1 + 2 ≤ (2 * cfg.d + 4) * Nat.log 2 n)
    refine le_trans ?_ (cfg.entropy_fullGen_condSeedSet_ge r hS hfits (by omega) hk_2d himgLen <|
      (cfg.dist_coreLHLDist_unifCoreDist_le_of_gap (r k) (hS k) (hdense k) hgap).trans <|
        (sqrt_lhl_err_le (δ := δ) hk8 hn_pos hn_le_pow).trans <|
          one_div_le_one_div_of_le (by positivity) <| by
            exact_mod_cast ((Nat.pow_le_pow_left (Nat.sub_le n _) 2).trans
              (Nat.pow_le_pow_right hn_pos (Nat.le_add_left 2 δ))).trans (by omega :
                n ^ (δ + 2) ≤ 4 * n ^ (δ + 2)))
    unfold GenCfg.lhlPrefixLen
    rw [Nat.cast_sub hloss.le]
    linarith

end Cslib.Crypto
