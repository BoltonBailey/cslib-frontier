/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Coding.Concatenation
import CslibFrontier.Probability.Coding.RandomCoding
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Estimator

/-!
# Gallager's coding theorem

Fix a channel `W` from a finite input alphabet `X` to a finite output alphabet `Y`, a distribution
`P` on `X` and `ρ ∈ [0, 1]`, and write `G = ∑_y (∑_x P(x) W(y | x) ^ (1 / (1 + ρ))) ^ (1 + ρ)`.
For every `M ≤ |X|` there is an injective code of `M` codewords whose maximum-likelihood decoders,
with any tie-breaking, have error probability at most `4 (M - 1) ^ ρ G` for *every* message
[Roth2006], Theorem 4.22 (p. 144).

The proof expurgates Gallager's random coding bound (Theorem 4.21,
`Cslib.Code.sum_prod_toOuterMeasure_le_gallager`). A random encoder on `2 (M - 1)` messages has
average competitor probability at most `(2M - 3) ^ ρ G`. Some instance then has at least `M`
messages whose competitor probability is at most twice that average, and these messages form the
code.

For `n` uses of a memoryless channel with input law `Pⁿ`, `G` factors as `G₁ ^ n`. Writing
`G₁ = q ^ (-E_S(ρ, P))` and `M - 1 < q ^ (nR)` gives Roth's `4 q ^ (-n (E_S(ρ, P) - ρ R))`, and
maximizing over `ρ` and `P` gives his `4 q ^ (-n E_S(R))`.

## Main results

* `Cslib.Code.sum_pi_toOuterMeasure_exists_le_le_gallager`: Gallager's bound for the event that
  another message is at least as likely.
* `Cslib.Code.sum_sum_pi_mul_rpow_rpow`: Gallager's function of a memoryless channel factors.
* `Cslib.Code.exists_injective_toOuterMeasure_exists_le_le_four_mul_gallager`: the same bound for
  the event that another codeword is at least as likely.
* `Cslib.Code.exists_injective_toOuterMeasure_le_four_mul_gallager`: Gallager's coding theorem,
  [Roth2006], Theorem 4.22, for any finite channel.
* `Cslib.Code.exists_injective_memorylessError_le_four_mul_gallager`: the same for `n` uses of a
  memoryless channel.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Notes on Chapter 4][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Real

/-- **Expurgation**, the counting step in the proof of [Roth2006], Theorem 4.22 (p. 144). Let `p`
be a distribution on encoders `ε` and `f ε u ≥ 0` a cost for each of `2m` messages `u`, with
expected total cost `A`. Some encoder has more than `m` messages of cost at most `A / m`, stated as
`f ε u · m ≤ A`, that is, at most twice the average cost per message. An encoder whose total cost
is at most `A` exists by averaging, and it cannot have `m` messages above `A / m`. -/
private theorem exists_lt_card_filter_mul_le_expect {E U : Type*} [Fintype E] [Fintype U]
    (p : PMF E) (f : E → U → ℝ) (hf0 : ∀ ε u, 0 ≤ f ε u) {m : ℕ} (hm : 0 < m)
    (hU : Fintype.card U = 2 * m) :
    ∃ ε, m < #{u | f ε u * m ≤ Cslib.Probability.PMF.expect p fun ε => ∑ u, f ε u} := by
  classical
  obtain ⟨ε, -, hε⟩ := Cslib.Probability.PMF.exists_mem_support_le_expect p fun ε => ∑ u, f ε u
  set A := Cslib.Probability.PMF.expect p fun ε => ∑ u, f ε u
  refine ⟨ε, ?_⟩
  by_contra! h
  have hc := card_filter_add_card_filter_not (s := univ) (fun u => f ε u * m ≤ A)
  rw [card_univ, hU] at hc
  simp only [not_le] at hc
  set bad := ({u | A < f ε u * m} : Finset U)
  have h1 : (#bad : ℝ) * A < (∑ u ∈ bad, f ε u) * m := by
    rw [sum_mul]
    exact card_mul_lt_sum (card_pos.1 (by omega)) fun u hu => (mem_filter.1 hu).2
  have h2 : ∑ u ∈ bad, f ε u ≤ ∑ u, f ε u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hf0 ε u
  have hm' : (m : ℝ) ≤ #bad := by exact_mod_cast (by omega : m ≤ #bad)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hA0 : 0 ≤ A := le_trans (sum_nonneg fun u _ => hf0 ε u) hε
  nlinarith [mul_le_mul_of_nonneg_right hm' hA0, mul_le_mul_of_nonneg_right h2 hm0.le]

/-- **Gallager's function of a memoryless channel factors over the uses.** For `n` independent
uses of a channel `W` with i.i.d. input law `P`, the sum
`∑_y (∑_x Pⁿ(x) Wⁿ(y | x) ^ σ) ^ τ` over words is the single-use sum raised to the `n`-th power.
With `σ = 1 / (1 + ρ)` and `τ = 1 + ρ`, this is the factorization behind Roth's exponent
`E_S(ρ, P)` in (4.28) of [Roth2006]. -/
theorem sum_sum_pi_mul_rpow_rpow {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [Fintype Y] (W : X → PMF Y) (P : PMF X) (σ τ : ℝ) :
    ∑ y : ι → Y, (∑ x : ι → X, (Cslib.Probability.PMF.pi (fun _ => P) x).toReal *
        (Cslib.Probability.PMF.pi (W ∘ x) y).toReal ^ σ) ^ τ =
      (∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ σ) ^ τ) ^ Fintype.card ι := by
  have hW (x : ι → X) (y : ι → Y) : (Cslib.Probability.PMF.pi (W ∘ x) y).toReal ^ σ =
      ∏ i, (W (x i) (y i)).toReal ^ σ := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
      Real.finsetProd_rpow _ _ fun i _ => ENNReal.toReal_nonneg]
    rfl
  have hin (y : ι → Y) : ∑ x : ι → X, (Cslib.Probability.PMF.pi (fun _ => P) x).toReal *
      (Cslib.Probability.PMF.pi (W ∘ x) y).toReal ^ σ =
      ∏ i, ∑ a, (P a).toReal * (W a (y i)).toReal ^ σ := by
    simp_rw [hW]
    exact Cslib.Probability.PMF.sum_pi_mul_prod (fun _ : ι => P) fun i a => (W a (y i)).toReal ^ σ
  simp_rw [hin]
  rw [← card_univ, ← prod_const, Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.finsetProd_rpow _ _ fun i _ => sum_nonneg fun a _ =>
    mul_nonneg ENNReal.toReal_nonneg (rpow_nonneg ENNReal.toReal_nonneg _)]

/-- **Gallager's bound for the competitor event.** With a random encoder as in
`Cslib.Code.sum_prod_toOuterMeasure_le_gallager`, the probability, averaged over the encoder,
that some other message `v` has `W(y | ε v) ≥ W(y | ε u)` when `u` is sent is at most
`(|U| - 1) ^ ρ ∑_y (∑_x P(x) W(y | x) ^ (1 / (1 + ρ))) ^ (1 + ρ)`. This event contains the
error event of every maximum-likelihood decoder. The proof applies Theorem 4.21 of [Roth2006]
to a maximum-likelihood decoder that breaks every tie against `u`. -/
theorem sum_pi_toOuterMeasure_exists_le_le_gallager {X Y U : Type*} [Fintype X] [Fintype Y]
    [Fintype U] [DecidableEq U] (W : X → PMF Y) (P : PMF X) (u : U) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ∑ ε : U → X, (Cslib.Probability.PMF.pi (fun _ : U => P) ε).toReal *
        ((W (ε u)).toOuterMeasure {y | ∃ v ≠ u, W (ε u) y ≤ W (ε v) y}).toReal ≤
      ((Fintype.card U : ℝ) - 1) ^ ρ *
        ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  classical
  rcases (univ.erase u).eq_empty_or_nonempty with he | hne
  · have hU : Fintype.card U = 1 := by
      rw [← card_univ, ← card_erase_add_one (mem_univ u), he, card_empty]
    have hset (ε : U → X) : {y | ∃ v ≠ u, W (ε u) y ≤ W (ε v) y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro v hv
      simpa [he] using mem_erase.2 ⟨hv, mem_univ v⟩
    simp only [hset, PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero,
      ENNReal.toReal_zero, mul_zero, sum_const_zero]
    exact mul_nonneg (rpow_nonneg (by simp [hU]) _) (sum_nonneg fun y _ =>
      rpow_nonneg (sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
        (rpow_nonneg ENNReal.toReal_nonneg _)) _)
  -- A maximum-likelihood decoder that breaks every tie against `u`.
  choose best hbest hmax using fun (ε : U → X) (y : Y) =>
    exists_max_image (univ.erase u) (fun v => W (ε v) y) hne
  let D (ε : U → X) (y : Y) : U := if ∃ v ≠ u, W (ε u) y ≤ W (ε v) y then best ε y else u
  have hD (ε : U → X) (y : Y) (v : U) : W (ε v) y ≤ W (ε (D ε y)) y := by
    by_cases hb : ∃ v ≠ u, W (ε u) y ≤ W (ε v) y
    · simp only [D, hb, ite_true]
      by_cases hv : v = u
      · obtain ⟨w, hw, hle⟩ := hb
        exact hv ▸ hle.trans (hmax ε y w (mem_erase.2 ⟨hw, mem_univ w⟩))
      · exact hmax ε y v (mem_erase.2 ⟨hv, mem_univ v⟩)
    · simp only [D, hb, ite_false]
      push Not at hb
      by_cases hv : v = u
      · rw [hv]
      · exact (hb v hv).le
  have hset (ε : U → X) : {y | ∃ v ≠ u, W (ε u) y ≤ W (ε v) y} = {y | D ε y ≠ u} := by
    ext y
    by_cases hb : ∃ v ≠ u, W (ε u) y ≤ W (ε v) y
    · simp only [Set.mem_ofPred_eq, hb, D, ite_true, ne_eq, true_iff]
      exact (mem_erase.1 (hbest ε y)).1
    · simp only [Set.mem_ofPred_eq, hb, D, ite_false, ne_eq, not_true_eq_false]
  simp_rw [hset]
  exact sum_prod_toOuterMeasure_le_gallager W P D hD u hρ0 hρ1

/-- The expected sum of competitor probabilities of a random encoder on `2m` messages is at most
`m · 4 m ^ ρ G`, by Gallager's bound for each message. -/
private theorem sum_pi_sum_toOuterMeasure_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → PMF Y) (P : PMF X) {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∑ ε : Fin (2 * m) → X, (Cslib.Probability.PMF.pi (fun _ => P) ε).toReal *
        ∑ u, ((W (ε u)).toOuterMeasure {y | ∃ v ≠ u, W (ε u) y ≤ W (ε v) y}).toReal ≤
      m * (4 * (m : ℝ) ^ ρ *
        ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)) := by
  set G := ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)
  have hG : 0 ≤ G := sum_nonneg fun y _ => rpow_nonneg (sum_nonneg fun x _ =>
    mul_nonneg ENNReal.toReal_nonneg (rpow_nonneg ENNReal.toReal_nonneg _)) _
  simp_rw [mul_sum]
  rw [sum_comm]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : ((2 * m : ℕ) : ℝ) - 1 ≤ 2 * m := by push_cast; linarith
  calc _ ≤ ∑ _u : Fin (2 * m), (((2 * m : ℕ) : ℝ) - 1) ^ ρ * G := sum_le_sum fun u _ =>
        (sum_pi_toOuterMeasure_exists_le_le_gallager W P u hρ0 hρ1).trans_eq
          (by rw [Fintype.card_fin])
    _ ≤ ∑ _u : Fin (2 * m), 2 * (m : ℝ) ^ ρ * G := by
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ hG
        calc _ ≤ (2 * (m : ℝ)) ^ ρ := rpow_le_rpow (by push_cast; linarith) h2 hρ0
          _ = 2 ^ ρ * (m : ℝ) ^ ρ := mul_rpow (by norm_num) (Nat.cast_nonneg _)
          _ ≤ 2 * (m : ℝ) ^ ρ := mul_le_mul_of_nonneg_right
              (by simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hρ1)
              (rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Restricting an encoder to a set of `M` messages whose competitor probabilities are below `1`
gives an injective code of `M` codewords with the same bound. -/
private theorem exists_injective_restrict_of_lt_one {X Y : Type*} {N M : ℕ} (W : X → PMF Y)
    (ε : Fin N → X) {U0 : Finset (Fin N)} (hU0 : #U0 = M) {B : ℝ} (hB : B < 1)
    (hf : ∀ u ∈ U0, ((W (ε u)).toOuterMeasure {y | ∃ v ≠ u, W (ε u) y ≤ W (ε v) y}).toReal ≤ B) :
    ∃ e : Fin M → X, Function.Injective e ∧
      ∀ u, ((W (e u)).toOuterMeasure {y | ∃ v ≠ u, W (e u) y ≤ W (e v) y}).toReal ≤ B := by
  let φ : Fin M ≃ U0 := (U0.equivFinOfCardEq hU0).symm
  refine ⟨fun a => ε (φ a), fun a b hab => ?_, fun u => ?_⟩
  · -- Two messages with one codeword would make the competitor event certain.
    by_contra hne
    have hne' : (φ a : Fin N) ≠ φ b := fun h => hne (φ.injective (Subtype.ext h))
    have hset : {y | ∃ v ≠ (φ a : Fin N), W (ε (φ a)) y ≤ W (ε v) y} = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨φ b, hne'.symm, (congrArg (W · y) hab).le⟩
    have := hf _ (φ a).property
    rw [hset, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _),
      ENNReal.toReal_one] at this
    linarith
  · refine le_trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun y hy => ?_)) (hf _ (φ u).property)
    obtain ⟨v, hv, hle⟩ := hy
    exact ⟨(φ v : Fin N), fun h => hv (φ.injective (Subtype.ext h)), hle⟩

/-- **Gallager's coding theorem, competitor form.** Let `W` be a channel from a finite input set `X`
to a finite output set `Y`, `P` a distribution on `X`, `ρ ∈ [0, 1]` and `M ≤ |X|`. Some injective
code `e` of `M` codewords has, for every message `u`, probability at most
`4 (M - 1) ^ ρ ∑_y (∑_x P(x) W(y | x) ^ (1 / (1 + ρ))) ^ (1 + ρ)` that another codeword is at least
as likely as `e u` given the output. This event contains the error event of every
maximum-likelihood decoder (`Cslib.Code.exists_injective_toOuterMeasure_le_four_mul_gallager`).
The proof is Roth's for [Roth2006], Theorem 4.22 (p. 144). -/
theorem exists_injective_toOuterMeasure_exists_le_le_four_mul_gallager {X Y : Type*} [Fintype X]
    [Fintype Y] (W : X → PMF Y) (P : PMF X) {M : ℕ} (hM : M ≤ Fintype.card X) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ e : Fin M → X, Function.Injective e ∧ ∀ u,
      ((W (e u)).toOuterMeasure {y | ∃ v ≠ u, W (e u) y ≤ W (e v) y}).toReal ≤
        4 * ((M : ℝ) - 1) ^ ρ *
          ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  classical
  set G := ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)
  have hG : 0 ≤ G := sum_nonneg fun y _ => rpow_nonneg (sum_nonneg fun x _ =>
    mul_nonneg ENNReal.toReal_nonneg (rpow_nonneg ENNReal.toReal_nonneg _)) _
  set emb : Fin M ↪ X := (Fin.castLEEmb hM).trans (Fintype.equivFin X).symm.toEmbedding
  -- With bound at least `1`, or at most one message, any injective code works.
  by_cases htriv : M ≤ 1 ∨ 1 ≤ 4 * ((M : ℝ) - 1) ^ ρ * G
  · refine ⟨emb, emb.injective, fun u => ?_⟩
    rcases htriv with h1 | h1
    · have hM1 : M = 1 := le_antisymm h1 (Nat.one_le_iff_ne_zero.2 fun h => (h ▸ u).elim0)
      subst hM1
      have hset : {y | ∃ v ≠ u, W (emb u) y ≤ W (emb v) y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y ⟨v, hv, _⟩ => hv (Subsingleton.elim v u)
      rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (by norm_num) _)) hG
    · exact (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _).trans h1
  push Not at htriv
  obtain ⟨hM2, hB⟩ := htriv
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hm : 0 < m := by omega
  have hmR : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  rw [hmR] at hB ⊢
  -- The random encoder on `2m` messages, and its competitor probabilities.
  let f (ε : Fin (2 * m) → X) (u : Fin (2 * m)) : ℝ :=
    ((W (ε u)).toOuterMeasure {y | ∃ v ≠ u, W (ε u) y ≤ W (ε v) y}).toReal
  have hA : Cslib.Probability.PMF.expect (Cslib.Probability.PMF.pi fun _ => P)
      (fun ε => ∑ u, f ε u) ≤ m * (4 * (m : ℝ) ^ ρ * G) :=
    sum_pi_sum_toOuterMeasure_le W P hm hρ0 hρ1
  obtain ⟨ε0, hε0⟩ := exists_lt_card_filter_mul_le_expect (Cslib.Probability.PMF.pi fun _ => P) f
    (fun _ _ => ENNReal.toReal_nonneg) hm (Fintype.card_fin _)
  obtain ⟨U0, hU0s, hU0c⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hε0)
  have hfB (u : Fin (2 * m)) (hu : u ∈ U0) : f ε0 u ≤ 4 * (m : ℝ) ^ ρ * G := by
    have h1 := (mem_filter.1 (hU0s hu)).2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith
  exact exists_injective_restrict_of_lt_one W ε0 hU0c (by linarith) hfB

/-- **Gallager's coding theorem** [Roth2006], Theorem 4.22 (p. 144). Let `W` be a channel from a
finite input set `X` to a finite output set `Y`, `P` a distribution on `X`, `ρ ∈ [0, 1]` and
`M ≤ |X|`. Some injective code `e` of `M` codewords has, for every maximum-likelihood decoder `D`
(any tie-breaking) and every message `u`, error probability at most
`4 (M - 1) ^ ρ ∑_y (∑_x P(x) W(y | x) ^ (1 / (1 + ρ))) ^ (1 + ρ)`.

Roth states it for `n` uses of a memoryless channel at rate `R`
(`Cslib.Code.exists_injective_memorylessError_le_four_mul_gallager`). His bound
`4 q ^ (-n E_S(R))` follows from this one at the maximizing `ρ` and `P`, using
`M - 1 < q ^ (nR)`; those steps are not formalized here. -/
theorem exists_injective_toOuterMeasure_le_four_mul_gallager {X Y : Type*} [Fintype X]
    [Fintype Y] (W : X → PMF Y) (P : PMF X) {M : ℕ} (hM : M ≤ Fintype.card X) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ e : Fin M → X, Function.Injective e ∧ ∀ D : Y → Fin M,
      (∀ y v, W (e v) y ≤ W (e (D y)) y) → ∀ u, ((W (e u)).toOuterMeasure {y | D y ≠ u}).toReal ≤
        4 * ((M : ℝ) - 1) ^ ρ *
          ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  obtain ⟨e, he, hb⟩ :=
    exists_injective_toOuterMeasure_exists_le_le_four_mul_gallager W P hM hρ0 hρ1
  refine ⟨e, he, fun D hD u => le_trans ?_ (hb u)⟩
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun y hy => ⟨D y, hy, hD y u⟩)

/-- **Gallager's coding theorem for a memoryless channel** [Roth2006], Theorem 4.22 (p. 144).
For `n` uses of a channel `W : F → PMF Φ`, an input law `P` on `F`, `ρ ∈ [0, 1]` and
`M ≤ |F| ^ n`, some injective code `e : Fin M → Fⁿ` has, for every maximum-likelihood decoder `D`
and every message `u`, decoding error at most `4 (M - 1) ^ ρ G ^ n`, where
`G = ∑_y (∑_x P(x) W(y | x) ^ (1 / (1 + ρ))) ^ (1 + ρ)`.

With `G = q ^ (-E_S(ρ, P))` and `M - 1 < q ^ (nR)` the bound is below
`4 q ^ (-n (E_S(ρ, P) - ρ R))`. Maximizing over `ρ` and `P` gives Roth's `4 q ^ (-n E_S(R))`.
Applying this with `M = ⌈q ^ (nR)⌉` needs `M ≤ q ^ n`, which holds since `R < cap(S) ≤ 1`. These
steps are not formalized here. -/
theorem exists_injective_memorylessError_le_four_mul_gallager {F Φ : Type*} [Fintype F]
    [Fintype Φ] (W : F → PMF Φ) (P : PMF F) (n : ℕ) {M : ℕ} (hM : M ≤ Fintype.card F ^ n)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ e : Fin M → Fin n → F, Function.Injective e ∧ ∀ D : (Fin n → Φ) → Fin M,
      (∀ y v, Cslib.Probability.PMF.pi (W ∘ e v) y ≤
        Cslib.Probability.PMF.pi (W ∘ e (D y)) y) → ∀ u, memorylessError W (e u) D u ≤
        4 * ((M : ℝ) - 1) ^ ρ *
          (∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)) ^ n := by
  have h := exists_injective_toOuterMeasure_le_four_mul_gallager
    (fun x : Fin n → F => Cslib.Probability.PMF.pi (W ∘ x))
    (Cslib.Probability.PMF.pi fun _ : Fin n => P) (by simpa using hM) hρ0 hρ1
  rw [sum_sum_pi_mul_rpow_rpow, Fintype.card_fin] at h
  exact h

end Cslib.Code
