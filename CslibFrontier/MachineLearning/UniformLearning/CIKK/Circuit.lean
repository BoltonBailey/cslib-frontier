/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.Learner
public import CslibFrontier.MachineLearning.UniformLearning.NonadaptiveCircuit
import CslibFrontier.Computability.Circuit.Boolean.AtLeast
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Complexity
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.GLAmpDecode
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
import CslibFrontier.MachineLearning.UniformLearning.CIKK.Complexity

/-!
# Non-Adaptive Circuit Size Bounds for the CIKK Learner

This module establishes non-adaptive De Morgan circuit bounds (`QueryLearner.HasCircuit`) for the
three stages of the library's `p = 2` CIKK learner (`nwLearner`, `ampLearner`, and
`QueryLearner.bestOf`), yielding a closed-form non-adaptive query and circuit-size bound for
`cikkLearner` (`Cslib.MachineLearning.UniformLearning.hasCircuit_cikkLearner_two_pow`). Together
with `QueryLearner.HasCircuit.exists_oracleCircuit`, this gives per-seed non-adaptive oracle
circuits in the sense of [Chen et al., Definition 3, p. 12]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020] as a step toward the CIKK learning-from-natural-
proofs theorem [Carmosino, Impagliazzo, Kabanets and Kolokolova, Theorem 5.1, p. 10:19]
[CarmosinoImpagliazzoKabanetsKolokolova2016] (tracked on
[#4634](https://github.com/cslib-community/cslib-frontier/issues/4634) and
[#798](https://github.com/cslib-community/cslib-frontier/issues/798)).

This is a circuit-size step for `cikkLearner`, not Theorem 5.1 itself or a uniform running-time
certificate. Model boundaries and open gaps:
* **Per seed.** As in `QueryLearner.HasCircuit`, the circuit may depend on the learner's seed,
  which is fixed first.
* **Evaluation, not description.** The circuit computes the hypothesis at `x` from the query
  answers and `x`, rather than outputting a description of a hypothesis circuit.
* **De Morgan size only.** Size is measured in De Morgan gates (`Circuits.complexity`) with this
  library's constants (not tight; the threshold-comparison selection circuit gives an `(h + 1) ^ 5`
  confidence factor). Circuit depth and uniform running time (`IsOraclePPTOn`) are not certified
  (open on [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
  [#4634](https://github.com/cslib-community/cslib-frontier/issues/4634)).
* **Single slice, `p = 2`.** `cikkLearner` takes a test on `2 ^ ℓ` bits for `p = 2` rather than a
  natural property family (open on
  [#4635](https://github.com/cslib-community/cslib-frontier/issues/4635)).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.ampCircuitBound`: explicit circuit size bound for
  `ampLearner`.
* `Cslib.MachineLearning.UniformLearning.bestOfCircuitBound`: explicit circuit size bound for
  `QueryLearner.bestOf`.

## Main results

* `Cslib.MachineLearning.UniformLearning.hasCircuit_nwLearner`: `nwLearner` has a small
  non-adaptive circuit.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_ampLearner`: `ampLearner` preserves
  `QueryLearner.HasCircuit`.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_bestOf`: `QueryLearner.bestOf` preserves
  `QueryLearner.HasCircuit`.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_cikkLearner_two_pow`: closed-form non-adaptive
  query and circuit size bound for `cikkLearner`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets and A. Kolokolova,
  *Learning Algorithms from Natural Proofs*][CarmosinoImpagliazzoKabanetsKolokolova2016]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal and R. Santhanam,
  *Beyond Natural Proofs: Hardness Magnification and Locality*]
  [ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.DirectProduct
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson Cslib.MachineLearning.UniformLearning
open Finset

/-! ### Stage 1: `nwLearner` has a small non-adaptive circuit -/

/-- **Non-adaptive circuit bound for `nwLearner`**: on every trial `t`, the Nisan–Wigderson
reconstruction queries at most `m * 2 ^ a` fixed points and computes its hypothesis from the
answers and input with a De Morgan circuit of size at most
`complexity(test) + m * (2 ^ a * (2 * a + 3) + 1) + 1`. -/
theorem hasCircuit_nwLearner {ℓ n a m : ℕ} (D : Design ℓ n a m) (test : BooleanFunction m) :
    (nwLearner D test).HasCircuit (m * 2 ^ a)
      (complexity interpretation (single test) + m * (2 ^ a * (2 * a + 3) + 1) + 1) := by
  intro t
  have hlen := length_trialPoints_le D t
  obtain ⟨F, hF_comp, hF_eval⟩ := complexity_trialGuess_answers_le D test t hlen
  let pts : Fin (m * 2 ^ a) → BitString n := fun i =>
    if hi : i.val < (trialPoints D t).length then (trialPoints D t)[i.val] else fun _ => false
  refine ⟨pts, F, hF_comp, fun f x => ?_⟩
  rw [eval_nwLearner]
  refine hF_eval f (fun i => f (pts i)) (fun i hi => ?_) x
  simp [pts, hi]

/-! ### Stage 2: `ampLearner` preserves `HasCircuit` -/

/-- Explicit circuit size bound for `ampLearner A s m K` given `A.HasCircuit q S`. -/
@[expose] def ampCircuitBound (k q S s m K : ℕ) : ℕ :=
  m * (s + 1) *
    (2 * ((2 ^ K - 1) * (q * (4 * k + 1) + S + 1) +
      (4 + 2 * (2 ^ K - 1) * (2 ^ K + 1))) + 10) + 1

/-- Circuit complexity of computing the inner product `v ⬝ᵥ mask` of a `k`-bit subvector of an
`N`-bit input against a fixed `mask : BitString k`. -/
private theorem complexity_dotProduct_const_le {N k : ℕ} (idx : Fin k → Fin N)
    (mask : BitString k) :
    complexity interpretation
        (single fun w : BitString N => (fun r => w (idx r)) ⬝ᵥ mask) ≤ 4 * k + 1 := by
  classical
  let active : Finset (Fin k) := Finset.univ.filter fun r => mask r = true
  have hsyn := Synthesis.sum (s := inputs N) active (fun r w => w (idx r)) (fun _ => 0)
    fun r _ => Synthesis.of_mem ⟨idx r, rfl⟩
  have hfun : (fun w : BitString N => ∑ r ∈ active, w (idx r)) =
      fun w => (fun r => w (idx r)) ⬝ᵥ mask := by
    funext w
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => mask r = true)]
    have h0 : ∑ r ∈ Finset.univ.filter (fun r => ¬(mask r = true)), w (idx r) * mask r = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hf : mask r = false := Bool.eq_false_iff.2 (Finset.mem_filter.1 hr).2
        rw [hf]
        cases w (idx r) <;> rfl
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have ht : mask r = true := (Finset.mem_filter.1 hr).2
    rw [ht]
    cases w (idx r) <;> rfl
  rw [hfun] at hsyn
  refine hsyn.complexity_le.trans ?_
  simp only [zero_add, Finset.sum_const, smul_eq_mul]
  have hcard : #active ≤ k := (Finset.card_le_univ active).trans_eq (Fintype.card_fin k)
  omega

/-- **Non-adaptive circuit preservation for `ampLearner`**: if `A` has a non-adaptive circuit of
size `S` making `q` queries to `glAmp f k`, then `ampLearner A s m K` has a non-adaptive circuit
of size `ampCircuitBound k q S s m K` making `q * k` queries to `f`. -/
theorem hasCircuit_ampLearner {n k q S s m K : ℕ} {Ω : Type*}
    {A : QueryLearner (Fin (k * n + k)) Ω} (hA : A.HasCircuit q S) :
    (ampLearner A s m K).HasCircuit (q * k) (ampCircuitBound k q S s m K) := by
  rintro ⟨ω, ⟨masks, guess⟩, P, b₀, v⟩
  obtain ⟨ptsA, FA, hFA_comp, hFA_eval⟩ := hA ω
  let pts : Fin (q * k) → BitString n := fun p =>
    let ij := finProdFinEquiv.symm p
    BitString.block (fun a => ptsA ij.1 (Fin.castAdd k a)) ij.2
  let ansMap (w : BitString (q * k)) : BitString q := fun i =>
    (fun r : Fin k => w (finProdFinEquiv (i, r))) ⬝ᵥ
      (fun r : Fin k => ptsA i (Fin.natAdd (k * n) r))
  have hansMap_eval (f : BooleanFunction n) (i : Fin q) :
      ansMap (fun p => f (pts p)) i = glAmp f k (ptsA i) := by
    simp only [ansMap, pts, glAmp, Equiv.symm_apply_apply]
  have hansMap_comp : complexity interpretation ansMap ≤ q * (4 * k + 1) := by
    refine (complexity_pi_le (I := interpretation) (fun i w => ansMap w i)).trans ?_
    calc ∑ i : Fin q, complexity interpretation (single fun w => ansMap w i)
        ≤ ∑ _i : Fin q, (4 * k + 1) :=
          Finset.sum_le_sum fun i _ =>
            complexity_dotProduct_const_le (fun r => finProdFinEquiv (i, r)) _
      _ = q * (4 * k + 1) := by simp
  let Fgl : BooleanFunction (q * k + (k * n + k)) := fun wy =>
    FA (Fin.append (ansMap (fun p => wy (Fin.castAdd (k * n + k) p)))
      (fun a => wy (Fin.natAdd (q * k) a)))
  have hFgl_comp : complexity interpretation (single Fgl) ≤ q * (4 * k + 1) + S := by
    have hcomp_eq : single Fgl = single FA ∘ fun wy : BitString (q * k + (k * n + k)) =>
        Fin.append (ansMap (fun p => wy (Fin.castAdd (k * n + k) p)))
          (fun a => wy (Fin.natAdd (q * k) a)) := rfl
    rw [hcomp_eq]
    refine (complexity_comp_le (I := interpretation) _ _).trans ?_
    have hleft : complexity interpretation (fun wy : BitString (q * k + (k * n + k)) =>
        ansMap (fun p => wy (Fin.castAdd (k * n + k) p))) ≤ q * (4 * k + 1) := by
      have h1 := complexity_comp_le (I := interpretation)
        (fun wy : BitString (q * k + (k * n + k)) => wy ∘ Fin.castAdd (k * n + k)) ansMap
      rw [complexity_wiring, zero_add] at h1
      exact h1.trans hansMap_comp
    have hright : complexity interpretation (fun wy : BitString (q * k + (k * n + k)) =>
        fun a : Fin (k * n + k) => wy (Fin.natAdd (q * k) a)) = 0 :=
      complexity_wiring (Fin.natAdd (q * k))
    have happ := complexity_append_le (I := interpretation)
      (fun wy : BitString (q * k + (k * n + k)) =>
        ansMap (fun p => wy (Fin.castAdd (k * n + k) p)))
      (fun wy : BitString (q * k + (k * n + k)) =>
        fun a : Fin (k * n + k) => wy (Fin.natAdd (q * k) a))
    rw [hright, add_zero] at happ
    exact Nat.add_le_add (happ.trans hleft) hFA_comp
  let C' (w : BitString (q * k)) (y : Fin k → BitString n) : BitString k :=
    glAmpCandidate (fun u => Fgl (Fin.append w u)) masks guess y
  have hC'_comp : ∀ j : Fin k,
      complexity interpretation (single fun wy : BitString (q * k + k * n) =>
        C' (fun i => wy (Fin.castAdd (k * n) i))
          (BitString.block fun i => wy (Fin.natAdd (q * k) i)) j) ≤
      (2 ^ K - 1) * (q * (4 * k + 1) + S + 1) + (4 + 2 * (2 ^ K - 1) * (2 ^ K + 1)) := fun j =>
    complexity_glAmpCandidate_answers_apply_le hFgl_comp masks guess j
  let Famp : BooleanFunction (q * k + n) := fun wx =>
    dpDecode (C' fun i => wx (Fin.castAdd n i)) false (P : Finset (Fin k)) b₀ v
      fun i => wx (Fin.natAdd (q * k) i)
  have hFamp_comp : complexity interpretation (single Famp) ≤ ampCircuitBound k q S s m K := by
    have hP : #(P : Finset (Fin k)) = s := (Finset.mem_powersetCard.1 P.property).2
    have h := complexity_dpDecode_answers_le C' false (P : Finset (Fin k)) b₀ v hC'_comp
    rw [hP] at h
    exact h
  refine ⟨pts, Famp, hFamp_comp, fun f x => ?_⟩
  rw [eval_ampLearner]
  have hpred : (A ω).eval (glAmp f k) = fun u => Fgl (Fin.append (fun p => f (pts p)) u) := by
    funext u
    rw [hFA_eval]
    simp only [Fgl, Fin.append_left, Fin.append_right]
    congr 1
    funext idx
    refine Fin.addCases (fun i => ?_) (fun a => ?_) idx
    · simp only [Fin.append_left, hansMap_eval]
    · simp only [Fin.append_right]
  simp only [Famp, C', Fin.append_left, Fin.append_right, hpred]

/-! ### Stage 3: `QueryLearner.bestOf` preserves `HasCircuit` -/

/-- Explicit circuit size bound for `QueryLearner.bestOf A k t` given `A.HasCircuit q S`. -/
@[expose] def bestOfCircuitBound (k t S : ℕ) : ℕ :=
  let cThr := t * (S + 7) + (2 + t * (2 * (t + 2)))
  let cLe := (t + 1) * (2 * cThr + 3) + 1
  let cWin := k * (cLe + 2) + 1
  k * (cWin + S + 2) + 1

/-- **Non-adaptive circuit preservation for `QueryLearner.bestOf`**: if `A` has a non-adaptive
circuit of size `S` making `q` queries, then `QueryLearner.bestOf A k t` has a non-adaptive circuit
of size `bestOfCircuitBound k t S` making `k * q + t` queries. -/
theorem hasCircuit_bestOf {n q S k t : ℕ} [NeZero k] {Ω : Type*} {A : QueryLearner (Fin n) Ω}
    (hA : A.HasCircuit q S) :
    (QueryLearner.bestOf A k t).HasCircuit (k * q + t) (bestOfCircuitBound k t S) := by
  rintro ⟨ω, sample⟩
  choose ptsA FA hFA_comp hFA_eval using fun j : Fin k => hA (ω j)
  let pts : Fin (k * q + t) → BitString n :=
    Fin.append (fun p => ptsA (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) sample
  let evalRun (j : Fin k) : BooleanFunction ((k * q + t) + n) := fun zx =>
    FA j (Fin.append (fun a => zx (Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a)))))
      (fun b => zx (Fin.natAdd (k * q + t) b)))
  have hevalRun_comp (j : Fin k) : complexity interpretation (single (evalRun j)) ≤ S := by
    let wire : Fin (q + n) → Fin ((k * q + t) + n) :=
      Fin.append (fun a => Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a))))
        (Fin.natAdd (k * q + t))
    have heq : single (evalRun j) = single (FA j) ∘ fun zx => zx ∘ wire := by
      funext zx o
      fin_cases o
      simp only [single, Function.comp_apply, evalRun]
      congr 1
      funext u
      refine Fin.addCases (fun a => by simp [wire]) (fun b => by simp [wire]) u
    rw [heq]
    refine (complexity_comp_le (I := interpretation) _ _).trans ?_
    rw [complexity_wiring, zero_add]
    exact hFA_comp j
  let evalAt (j : Fin k) (i : Fin t) : BooleanFunction ((k * q + t) + n) := fun zx =>
    FA j (Fin.append (fun a => zx (Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a)))))
      (sample i))
  have hevalAt_comp (j : Fin k) (i : Fin t) :
      complexity interpretation (single (evalAt j i)) ≤ S + 2 := by
    let ρ : Fin (q + n) → Fin ((k * q + t) + n) ⊕ Bool :=
      Fin.append (fun a => .inl (Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a)))))
        (fun b => .inr (sample i b))
    have heq : evalAt j i = fun zx => FA j (substitute ρ zx) := by
      funext zx
      simp only [evalAt]
      congr 1
      funext u
      refine Fin.addCases (fun a => by simp [ρ, substitute]) (fun b => by simp [ρ, substitute]) u
    rw [heq]
    exact (complexity_substitute_le ρ (FA j)).trans (Nat.add_le_add_right (hFA_comp j) 2)
  let eqBit (j : Fin k) (i : Fin t) : BooleanFunction ((k * q + t) + n) := fun zx =>
    !(evalAt j i zx ^^ zx (Fin.castAdd n (Fin.natAdd (k * q) i)))
  have heqBit_comp (j : Fin k) (i : Fin t) :
      complexity interpretation (single (eqBit j i)) ≤ S + 7 := by
    have hproj : complexity interpretation
        (single fun zx : BitString ((k * q + t) + n) =>
          zx (Fin.castAdd n (Fin.natAdd (k * q) i))) = 0 := by
      have heq : (single fun zx : BitString ((k * q + t) + n) =>
          zx (Fin.castAdd n (Fin.natAdd (k * q) i))) =
          fun zx => zx ∘ fun _ : Fin 1 => Fin.castAdd n (Fin.natAdd (k * q) i) := by
        funext zx o; fin_cases o; rfl
      rw [heq, complexity_wiring]
    have hxor := complexity_xor_le (evalAt j i)
      (fun zx => zx (Fin.castAdd n (Fin.natAdd (k * q) i)))
    rw [hproj, add_zero] at hxor
    calc complexity interpretation (single (eqBit j i))
        ≤ complexity interpretation
            (single fun zx => evalAt j i zx ^^ zx (Fin.castAdd n (Fin.natAdd (k * q) i))) + 1 :=
          complexity_not_le _
      _ ≤ (complexity interpretation (single (evalAt j i)) + 4) + 1 :=
          Nat.add_le_add_right hxor 1
      _ ≤ (S + 2 + 4) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (hevalAt_comp j i) 4) 1
      _ = S + 7 := by ring
  let cThr := t * (S + 7) + (2 + t * (2 * (t + 2)))
  let thr (j : Fin k) (r : Fin (t + 1)) : BooleanFunction ((k * q + t) + n) := fun zx =>
    threshold t r.val fun i => eqBit j i zx
  have hthr_comp (j : Fin k) (r : Fin (t + 1)) :
      complexity interpretation (single (thr j r)) ≤ cThr :=
    complexity_threshold_pi_le_of_le (fun i => eqBit j i) (heqBit_comp j)
  let cLe := (t + 1) * (2 * cThr + 3) + 1
  let leCnt (j₁ j₂ : Fin k) : BooleanFunction ((k * q + t) + n) := fun zx =>
    decide (∀ r ∈ (Finset.univ : Finset (Fin (t + 1))), (!thr j₁ r zx || thr j₂ r zx) = true)
  have hleCnt_comp (j₁ j₂ : Fin k) :
      complexity interpretation (single (leCnt j₁ j₂)) ≤ cLe := by
    have h := complexity_decide_forall_mem_le (Finset.univ : Finset (Fin (t + 1)))
      (fun r zx => !thr j₁ r zx || thr j₂ r zx) (c := 2 * cThr + 2) fun r _ =>
      calc complexity interpretation (single fun zx => !thr j₁ r zx || thr j₂ r zx)
          ≤ complexity interpretation (single fun zx => !thr j₁ r zx) +
              complexity interpretation (single (thr j₂ r)) + 1 :=
            complexity_or_le (fun zx => !thr j₁ r zx) (thr j₂ r)
        _ ≤ (complexity interpretation (single (thr j₁ r)) + 1) +
              complexity interpretation (single (thr j₂ r)) + 1 := by
            gcongr; exact complexity_not_le (thr j₁ r)
        _ ≤ (cThr + 1) + cThr + 1 := by
            gcongr
            · exact hthr_comp j₁ r
            · exact hthr_comp j₂ r
        _ = 2 * cThr + 2 := by ring
    have h' : complexity interpretation (single (leCnt j₁ j₂)) ≤
        (t + 1) * (2 * cThr + 2 + 1) + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact h'
  let cWin := k * (cLe + 2) + 1
  let isWin (j : Fin k) : BooleanFunction ((k * q + t) + n) := fun zx =>
    decide (∀ j' ∈ (Finset.univ : Finset (Fin k)),
      (if j'.val < j.val then !leCnt j j' zx else leCnt j' j zx) = true)
  have hisWin_comp (j : Fin k) : complexity interpretation (single (isWin j)) ≤ cWin := by
    have h := complexity_decide_forall_mem_le (Finset.univ : Finset (Fin k))
      (fun j' zx => if j'.val < j.val then !leCnt j j' zx else leCnt j' j zx) (c := cLe + 1)
      fun j' _ => by
        split_ifs
        · exact (complexity_not_le (leCnt j j')).trans (Nat.add_le_add_right (hleCnt_comp j j') 1)
        · exact (hleCnt_comp j' j).trans (Nat.le_succ _)
    have h' : complexity interpretation (single (isWin j)) ≤ k * (cLe + 1 + 1) + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact h'
  let Fbest : BooleanFunction ((k * q + t) + n) := fun zx =>
    decide (∃ j ∈ (Finset.univ : Finset (Fin k)), (isWin j zx && evalRun j zx) = true)
  have hFbest_comp : complexity interpretation (single Fbest) ≤ bestOfCircuitBound k t S := by
    have h := complexity_decide_exists_mem_le (Finset.univ : Finset (Fin k))
      (fun j zx => isWin j zx && evalRun j zx) (c := cWin + S + 1) fun j _ =>
      calc complexity interpretation (single fun zx => isWin j zx && evalRun j zx)
          ≤ complexity interpretation (single (isWin j)) +
              complexity interpretation (single (evalRun j)) + 1 :=
            complexity_and_le (isWin j) (evalRun j)
        _ ≤ cWin + S + 1 := by
            gcongr
            · exact hisWin_comp j
            · exact hevalRun_comp j
    have h' : complexity interpretation (single Fbest) ≤ k * (cWin + S + 1 + 1) + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact h'
  refine ⟨pts, Fbest, hFbest_comp, fun f x => ?_⟩
  rw [QueryLearner.eval_bestOf]
  set zx : BitString ((k * q + t) + n) := Fin.append (fun p => f (pts p)) x
  let hs : Fin k → BooleanFunction n := fun j => (A (ω j)).eval f
  have hevalRun_val (j : Fin k) : evalRun j zx = hs j x := by
    simp only [evalRun, zx, hs, hFA_eval, Fin.append_left, Fin.append_right]
    congr 1
    funext u
    refine Fin.addCases (fun a => ?_) (fun b => ?_) u
    · simp only [Fin.append_left, pts, Equiv.symm_apply_apply]
    · simp only [Fin.append_right]
  have hevalAt_val (j : Fin k) (i : Fin t) : evalAt j i zx = hs j (sample i) := by
    simp only [evalAt, zx, hs, hFA_eval, Fin.append_left]
    congr 1
    funext u
    refine Fin.addCases (fun a => ?_) (fun b => ?_) u
    · simp only [Fin.append_left, pts, Equiv.symm_apply_apply]
    · simp only [Fin.append_right]
  have heqBit_val (j : Fin k) (i : Fin t) :
      eqBit j i zx = decide (hs j (sample i) = f (sample i)) := by
    simp only [eqBit, hevalAt_val, zx, Fin.append_left, pts, Fin.append_right]
    cases hs j (sample i) <;> cases f (sample i) <;> rfl
  have hthr_val (j : Fin k) (r : Fin (t + 1)) :
      thr j r zx = true ↔ r.val ≤ QueryLearner.agreeCount f (hs j) sample := by
    simp only [thr, threshold_eq_true_iff, BitString.weight, heqBit_val,
      QueryLearner.agreeCount_eq_card, decide_eq_true_eq]
  have hleCnt_val (j₁ j₂ : Fin k) :
      leCnt j₁ j₂ zx = true ↔
        QueryLearner.agreeCount f (hs j₁) sample ≤ QueryLearner.agreeCount f (hs j₂) sample := by
    simp only [leCnt, decide_eq_true_eq, Finset.mem_univ, forall_const, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hthr_val]
    constructor
    · intro hall
      have hle_t : QueryLearner.agreeCount f (hs j₁) sample ≤ t :=
        QueryLearner.agreeCount_le f (hs j₁) sample
      have h := hall ⟨QueryLearner.agreeCount f (hs j₁) sample, Nat.lt_succ_of_le hle_t⟩
      rcases h with hnot | hok
      · exact absurd le_rfl hnot
      · exact hok
    · intro hle r
      by_cases hr : r.val ≤ QueryLearner.agreeCount f (hs j₁) sample
      · exact Or.inr (hr.trans hle)
      · exact Or.inl hr
  have hisWin_val (j : Fin k) :
      isWin j zx = true ↔ QueryLearner.selectBest f hs sample = j := by
    rw [QueryLearner.selectBest_eq_iff]
    simp only [isWin, decide_eq_true_eq, Finset.mem_univ, forall_const]
    refine forall_congr' fun j' => ?_
    split_ifs
    · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hleCnt_val, not_le]
    · exact hleCnt_val j' j
  rw [Bool.eq_iff_iff]
  simp only [Fbest, decide_eq_true_eq, Finset.mem_univ, true_and, Bool.and_eq_true,
    hisWin_val, hevalRun_val]
  constructor
  · intro h
    exact ⟨QueryLearner.selectBest f hs sample, rfl, h⟩
  · rintro ⟨j, rfl, hj⟩
    exact hj

/-! ### Stage 4: Closed-form non-adaptive circuit bound for `cikkLearner` -/

private theorem bestOfCircuitBound_poly_le (R T S : ℕ) :
    bestOfCircuitBound R T S ≤ 16 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10) := by
  simp only [bestOfCircuitBound]
  set cThr := T * (S + 7) + (2 + T * (2 * (T + 2)))
  have hcThr : cThr ≤ 2 * (T + 2) ^ 2 * (S + 10) := by
    have h1 : T * (S + 7) ≤ (T + 2) ^ 2 * (S + 10) :=
      calc T * (S + 7) ≤ (T + 2) * (S + 10) := by gcongr <;> omega
        _ ≤ (T + 2) * (T + 2) * (S + 10) := by
            have : 1 ≤ T + 2 := by omega
            have := Nat.mul_le_mul_left (T + 2) this
            exact Nat.mul_le_mul_right (S + 10) (by rw [mul_one] at this; exact this)
        _ = (T + 2) ^ 2 * (S + 10) := by ring
    have h2 : 2 + T * (2 * (T + 2)) ≤ (T + 2) ^ 2 * (S + 10) :=
      calc 2 + T * (2 * (T + 2)) ≤ 2 * (T + 2) ^ 2 := by
            have : 2 * (T + 2) ^ 2 = 2 * T * T + 8 * T + 8 := by ring
            have : 2 + T * (2 * (T + 2)) = 2 * T * T + 4 * T + 2 := by ring
            omega
        _ ≤ (T + 2) ^ 2 * (S + 10) := by
            rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    calc cThr = T * (S + 7) + (2 + T * (2 * (T + 2))) := rfl
      _ ≤ (T + 2) ^ 2 * (S + 10) + (T + 2) ^ 2 * (S + 10) := Nat.add_le_add h1 h2
      _ = 2 * (T + 2) ^ 2 * (S + 10) := by ring
  set cLe := (T + 1) * (2 * cThr + 3) + 1
  have hbase : 1 ≤ (T + 2) ^ 2 * (S + 10) := Nat.mul_pos (by positivity) (by omega)
  have hcLe : cLe ≤ 5 * (T + 2) ^ 3 * (S + 10) := by
    have h3 : 3 ≤ (T + 2) ^ 2 * (S + 10) := by
      have : 4 ≤ (T + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ T + 2) 2
      exact (by omega : 3 ≤ 4 * 1).trans (Nat.mul_le_mul this (by omega))
    have hin : 2 * cThr + 3 ≤ 5 * (T + 2) ^ 2 * (S + 10) :=
      calc 2 * cThr + 3
          ≤ 2 * (2 * (T + 2) ^ 2 * (S + 10)) + (T + 2) ^ 2 * (S + 10) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hcThr) h3
        _ = 5 * (T + 2) ^ 2 * (S + 10) := by ring
    calc cLe = (T + 1) * (2 * cThr + 3) + 1 := rfl
      _ ≤ (T + 1) * (5 * (T + 2) ^ 2 * (S + 10)) + 5 * (T + 2) ^ 2 * (S + 10) :=
          Nat.add_le_add (Nat.mul_le_mul_left (T + 1) hin) (by omega)
      _ = 5 * (T + 2) ^ 3 * (S + 10) := by ring
  set cWin := R * (cLe + 2) + 1
  have hbase3 : 2 ≤ (T + 2) ^ 3 * (S + 10) := by
    have : 2 ≤ (T + 2) ^ 3 := (by norm_num : 2 ≤ 2 ^ 3).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ T + 2) 3)
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hcWin : cWin ≤ 6 * (R + 1) * (T + 2) ^ 3 * (S + 10) := by
    have hin : cLe + 2 ≤ 6 * (T + 2) ^ 3 * (S + 10) :=
      calc cLe + 2 ≤ 5 * (T + 2) ^ 3 * (S + 10) + (T + 2) ^ 3 * (S + 10) :=
            Nat.add_le_add hcLe hbase3
        _ = 6 * (T + 2) ^ 3 * (S + 10) := by ring
    calc cWin = R * (cLe + 2) + 1 := rfl
      _ ≤ R * (6 * (T + 2) ^ 3 * (S + 10)) + 6 * (T + 2) ^ 3 * (S + 10) :=
          Nat.add_le_add (Nat.mul_le_mul_left R hin) (by omega)
      _ = 6 * (R + 1) * (T + 2) ^ 3 * (S + 10) := by ring
  have hS2 : S + 2 ≤ (R + 1) * (T + 2) ^ 3 * (S + 10) := by
    have h1 : 1 ≤ (R + 1) * (T + 2) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    calc S + 2 ≤ 1 * (S + 10) := by omega
      _ ≤ (R + 1) * (T + 2) ^ 3 * (S + 10) := Nat.mul_le_mul_right (S + 10) h1
  have hsum : cWin + S + 2 ≤ 7 * (R + 1) * (T + 2) ^ 3 * (S + 10) :=
    calc cWin + S + 2 = cWin + (S + 2) := by ring
      _ ≤ 6 * (R + 1) * (T + 2) ^ 3 * (S + 10) + (R + 1) * (T + 2) ^ 3 * (S + 10) :=
          Nat.add_le_add hcWin hS2
      _ = 7 * (R + 1) * (T + 2) ^ 3 * (S + 10) := by ring
  calc R * (cWin + S + 2) + 1
      ≤ R * (7 * (R + 1) * (T + 2) ^ 3 * (S + 10)) +
          7 * (R + 1) * (T + 2) ^ 3 * (S + 10) :=
        Nat.add_le_add (Nat.mul_le_mul_left R hsum) (by omega)
    _ = 7 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10) := by ring
    _ ≤ 16 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10) := by gcongr; omega

/-- A per-seed non-adaptive circuit-size step toward the CIKK learner
[Carmosino, Impagliazzo, Kabanets and Kolokolova, Theorem 5.1, p. 10:19]
[CarmosinoImpagliazzoKabanetsKolokolova2016] in the circuit-learner model of
[Chen et al., Definition 3, p. 12][ChenHiraharaOliveiraPichRajgopalSanthanam2020], not Theorem 5.1
itself. For all `n, ℓ, e, g, h` and `test : BitString (2 ^ ℓ) → Bool`, `cikkLearner n ℓ e g h test`
has a per-seed non-adaptive De Morgan evaluation circuit making
`(h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59)` queries with size at most
`(h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (complexity(test) + 1)`.

Circuit depth, description output, and uniform running time (`IsOraclePPTOn`) are not certified
(open on [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
[#4634](https://github.com/cslib-community/cslib-frontier/issues/4634)). -/
theorem hasCircuit_cikkLearner_two_pow (n ℓ e g h : ℕ) (test : BitString (2 ^ ℓ) → Bool) :
    (cikkLearner n ℓ e g h test).HasCircuit
      ((h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59))
      ((h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) *
        (complexity interpretation (single test) + 1)) := by
  rw [cikkLearner_def]
  set c := complexity interpretation (single test)
  let hnw := hasCircuit_nwLearner
    (Design.binaryPolynomial (cikkK e g * n + cikkK e g) ℓ) (fun y => !test y)
  let hamp := hasCircuit_ampLearner (s := cikkFixed e g) (m := cikkTrials e g) (K := cikkMasks e g)
    hnw
  let hbest := hasCircuit_bestOf (k := cikkRuns e g h) (t := cikkSamples e g h) hamp
  refine (hbest.pad (cikkQueries_le_two_pow ℓ e g h)).mono ?_
  set S_nw := complexity interpretation (single fun y : BitString (2 ^ ℓ) => !test y) +
    2 ^ ℓ * (2 ^ (ℓ - 1) * (2 * (ℓ - 1) + 3) + 1) + 1
  set q_nw := 2 ^ ℓ * 2 ^ (ℓ - 1)
  set S_amp :=
    ampCircuitBound (cikkK e g) q_nw S_nw (cikkFixed e g) (cikkTrials e g) (cikkMasks e g)
  have hS_nw : S_nw ≤ 2 ^ (3 * ℓ + 4) * (c + 1) := by
    have hnot : complexity interpretation (single fun y : BitString (2 ^ ℓ) => !test y) ≤ c + 1 :=
      complexity_not_le test
    have hnwT := nwTerm_le ℓ
    have h2 : c + 2 ≤ 2 ^ (3 * ℓ + 3) * (c + 1) := by
      have : 2 ≤ 2 ^ (3 * ℓ + 3) :=
        calc 2 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (3 * ℓ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have h3 : 2 ^ (3 * ℓ + 3) ≤ 2 ^ (3 * ℓ + 3) * (c + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
    calc S_nw ≤ (c + 1) + 2 ^ (3 * ℓ + 3) + 1 := by
          dsimp only [S_nw]; exact Nat.add_le_add_right (Nat.add_le_add hnot hnwT) 1
      _ = (c + 2) + 2 ^ (3 * ℓ + 3) := by ring
      _ ≤ 2 ^ (3 * ℓ + 3) * (c + 1) + 2 ^ (3 * ℓ + 3) * (c + 1) := Nat.add_le_add h2 h3
      _ = 2 ^ (3 * ℓ + 4) * (c + 1) := by ring
  have hQ_gl : q_nw * (4 * cikkK e g + 1) + S_nw + 1 ≤
      2 ^ (g + 2 * e + 3 * ℓ + 20) * (c + 1) := by
    have hq_le : q_nw ≤ 2 ^ (2 * ℓ) := by
      simp only [q_nw, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hK_le := cikkK_le_two_pow e g
    have h4K : 4 * cikkK e g + 1 ≤ 2 ^ (2 * e + g + 18) := by
      have h1 : 1 ≤ 2 ^ (2 * e + g + 15) := Nat.one_le_two_pow
      calc 4 * cikkK e g + 1 ≤ 4 * 2 ^ (2 * e + g + 15) + 2 ^ (2 * e + g + 15) :=
            Nat.add_le_add (Nat.mul_le_mul_left 4 hK_le) h1
        _ ≤ 8 * 2 ^ (2 * e + g + 15) := by omega
        _ = 2 ^ (2 * e + g + 18) := by ring
    have hterm1 : q_nw * (4 * cikkK e g + 1) ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) := by
      calc q_nw * (4 * cikkK e g + 1)
          ≤ 2 ^ (2 * ℓ) * 2 ^ (2 * e + g + 18) := Nat.mul_le_mul hq_le h4K
        _ = 2 ^ (g + 2 * e + 2 * ℓ + 18) := by ring
        _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
    have hterm2 : S_nw + 1 ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) := by
      have hpow : 2 ^ (3 * ℓ + 4) ≤ 2 ^ (g + 2 * e + 3 * ℓ + 17) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 1 ≤ 2 ^ (g + 2 * e + 3 * ℓ + 17) * (c + 1) :=
        Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos c)
      calc S_nw + 1 ≤ 2 ^ (3 * ℓ + 4) * (c + 1) + 1 := Nat.add_le_add_right hS_nw 1
        _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 17) * (c + 1) + 2 ^ (g + 2 * e + 3 * ℓ + 17) * (c + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right (c + 1) hpow) h1
        _ = 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) := by ring
    calc q_nw * (4 * cikkK e g + 1) + S_nw + 1
        = q_nw * (4 * cikkK e g + 1) + (S_nw + 1) := by ring
      _ ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) + 2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1) :=
          Nat.add_le_add hterm1 hterm2
      _ ≤ 4 * (2 ^ (g + 2 * e + 3 * ℓ + 18) * (c + 1)) := by omega
      _ = 2 ^ (g + 2 * e + 3 * ℓ + 20) * (c + 1) := by ring
  have hS_amp : S_amp ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) := by
    set B := 2 ^ cikkMasks e g
    have hB_le : B ≤ 2 ^ (3 * g + 2 * e + 17) :=
      Nat.pow_le_pow_right (by norm_num) (cikkMasks_le e g)
    have hB1 : 1 ≤ B := Nat.one_le_two_pow
    set X := q_nw * (4 * cikkK e g + 1) + S_nw + 1
    have hX1 : 1 ≤ X := Nat.succ_pos _
    have hInner : 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10 ≤ 32 * B ^ 2 * X := by
      have hBsub : B - 1 ≤ B := Nat.sub_le B 1
      have hBsq : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
      have h1 : (B - 1) * X ≤ B ^ 2 * X := Nat.mul_le_mul_right X (hBsub.trans hBsq)
      have h2 : (B - 1) * (B + 1) ≤ 2 * B ^ 2 := by nlinarith
      have h3 : B ^ 2 ≤ B ^ 2 * X := Nat.le_mul_of_pos_right _ hX1
      nlinarith
    have hInner' : 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10 ≤
        2 ^ (7 * g + 6 * e + 3 * ℓ + 59) * (c + 1) := by
      have hB2 : B ^ 2 ≤ 2 ^ (6 * g + 4 * e + 34) :=
        calc B ^ 2 ≤ (2 ^ (3 * g + 2 * e + 17)) ^ 2 := Nat.pow_le_pow_left hB_le 2
          _ = 2 ^ (6 * g + 4 * e + 34) := by ring
      calc 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10
          ≤ 32 * B ^ 2 * X := hInner
        _ ≤ 32 * 2 ^ (6 * g + 4 * e + 34) * (2 ^ (g + 2 * e + 3 * ℓ + 20) * (c + 1)) := by gcongr
        _ = 2 ^ (7 * g + 6 * e + 3 * ℓ + 59) * (c + 1) := by ring
    have hTF : cikkTrials e g * (cikkFixed e g + 1) ≤ 2 ^ (5 * g + 5 * e + 39) :=
      calc cikkTrials e g * (cikkFixed e g + 1)
          ≤ 2 ^ (4 * g + 3 * e + 26) * 2 ^ (g + 2 * e + 13) :=
            Nat.mul_le_mul (cikkTrials_le_two_pow e g) (cikkFixed_succ_le_two_pow e g)
        _ = 2 ^ (5 * g + 5 * e + 39) := by ring
    have hmain : cikkTrials e g * (cikkFixed e g + 1) *
        (2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10) ≤
        2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) :=
      calc _ ≤ 2 ^ (5 * g + 5 * e + 39) * (2 ^ (7 * g + 6 * e + 3 * ℓ + 59) * (c + 1)) :=
            Nat.mul_le_mul hTF hInner'
        _ = 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) := by ring
    have h1 : 1 ≤ 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos c)
    calc S_amp = cikkTrials e g * (cikkFixed e g + 1) *
            (2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10) + 1 := rfl
      _ ≤ 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) +
            2 ^ (12 * g + 11 * e + 3 * ℓ + 98) * (c + 1) := Nat.add_le_add hmain h1
      _ = 2 ^ (12 * g + 11 * e + 3 * ℓ + 99) * (c + 1) := by ring
      _ ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) :=
          Nat.mul_le_mul_right (c + 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  set R := cikkRuns e g h
  set T := cikkSamples e g h
  have hR_le : R ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 43) := cikkRuns_le e g h
  have hT_le : T ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) := cikkSamples_le_two_pow e g h
  have hR1 : R + 1 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 44) := by
    have h1 : 1 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 43) :=
      Nat.mul_pos (Nat.succ_pos h) (Nat.two_pow_pos _)
    calc R + 1 ≤ (h + 1) * 2 ^ (9 * g + 4 * e + 43) + (h + 1) * 2 ^ (9 * g + 4 * e + 43) :=
          Nat.add_le_add hR_le h1
      _ = (h + 1) * 2 ^ (9 * g + 4 * e + 44) := by ring
  have hT2 : T + 2 ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 50) := by
    have h1 : 2 ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (9 * g + 6 * e + 49) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) := Nat.le_mul_of_pos_left _ (Nat.succ_pos h)
    calc T + 2 ≤ (h + 1) * 2 ^ (9 * g + 6 * e + 49) + (h + 1) * 2 ^ (9 * g + 6 * e + 49) :=
          Nat.add_le_add hT_le h1
      _ = (h + 1) * 2 ^ (9 * g + 6 * e + 50) := by ring
  have hS10 : S_amp + 10 ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 102) * (c + 1) := by
    have h1 : 10 ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) :=
      calc 10 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos c)
    calc S_amp + 10
        ≤ 2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) +
            2 ^ (13 * g + 12 * e + 3 * ℓ + 101) * (c + 1) := Nat.add_le_add hS_amp h1
      _ = 2 ^ (13 * g + 12 * e + 3 * ℓ + 102) * (c + 1) := by ring
  have hfact : ∀ a b d : ℕ,
      16 * ((h + 1) * a) ^ 2 * ((h + 1) * b) ^ 3 * (d * (c + 1)) =
        (h + 1) ^ 5 * (2 ^ 4 * a ^ 2 * b ^ 3 * d) * (c + 1) := fun a b d => by ring
  have hpow_comb : ∀ a b d : ℕ,
      2 ^ 4 * (2 ^ a) ^ 2 * (2 ^ b) ^ 3 * 2 ^ d = 2 ^ (4 + 2 * a + 3 * b + d) := fun a b d => by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  refine (bestOfCircuitBound_poly_le R T S_amp).trans ?_
  calc 16 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S_amp + 10)
      ≤ 16 * ((h + 1) * 2 ^ (9 * g + 4 * e + 44)) ^ 2 *
          ((h + 1) * 2 ^ (9 * g + 6 * e + 50)) ^ 3 *
          (2 ^ (13 * g + 12 * e + 3 * ℓ + 102) * (c + 1)) := by gcongr
    _ = (h + 1) ^ 5 *
          (2 ^ 4 * (2 ^ (9 * g + 4 * e + 44)) ^ 2 * (2 ^ (9 * g + 6 * e + 50)) ^ 3 *
            2 ^ (13 * g + 12 * e + 3 * ℓ + 102)) * (c + 1) := hfact _ _ _
    _ = (h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (c + 1) := by
          rw [hpow_comb, show 4 + 2 * (9 * g + 4 * e + 44) + 3 * (9 * g + 6 * e + 50) +
            (13 * g + 12 * e + 3 * ℓ + 102) = 58 * g + 38 * e + 3 * ℓ + 344 by omega]

end Cslib.MachineLearning.UniformLearning
