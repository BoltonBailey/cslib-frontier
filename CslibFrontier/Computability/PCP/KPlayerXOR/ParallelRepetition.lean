/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding.OrderedContradiction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding
import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing
import CslibFrontier.Probability.Product.Event

/-!
# Parallel Repetition for `k`-Player XOR Games over `𝔽_p`

This module completes the proof of the exponential parallel repetition theorem for `k`-player XOR
games over prime fields `𝔽_p` ([Braverman and Minzer, §1.2 Theorem 1.3][BravermanMinzer2026],
`arXiv:2610.30455` / ECCC TR26-285), assembling `Basic.lean`, `CommutingEmbedding.lean`, and
`Gluing.lean`:

1. **Full commuting-embedding / ordered-contradiction equivalence
   ([Braverman and Minzer, §2.2 Lemma 2.3][BravermanMinzer2026]):**
   `GeneralizedXORGame.isEmpty_commutingEmbedding_of_orderedContradiction` and
   `GeneralizedXORGame.no_commutingEmbedding_iff_exists_orderedContradiction` complete the converse
   direction to `exists_orderedContradiction_of_no_commutingEmbedding`. As in
   `OrderedContradiction.lean`, `CommutingEmbedding` quantifies over invertible linear operators
   `V ≃ₗ[ℂ] V` on arbitrary complex vector spaces `V` rather than Hilbert-space unitaries
   ([BravermanMinzer2026, Def. 1.6]); this algebraically strengthens
   `isEmpty_commutingEmbedding_of_orderedContradiction` and
   `no_commutingEmbedding_blr_of_value_lt_one` (leaving Theorem 1.3 unaffected), while making the
   forward implication of Lemma 2.3 assume a stronger non-existence hypothesis.
2. **Support-restricted tensor-bias decay
   ([Braverman and Minzer, §3.3 Lemma 3.5][BravermanMinzer2026]):**
   combining `Gluing.exists_tensorBias_decay_of_orderedContradiction` with
   `Basic.norm_tensorBias_le_of_support` yields exponential decay of `‖Φ.tensorBias a F‖` in the
   number of nonzero coordinates of `a : Fin n → ZMod p`.
3. **Fourier averaging to exponential parallel-repetition decay
   ([Braverman and Minzer, §4 Claim 4.1][BravermanMinzer2026]):**
   `GeneralizedXORGame.powValue_le_of_tensorBias_decay` averages the Fourier expansion
   `Basic.powWinProb_eq_sum_tensorBias` to deduce
   `Φ.powValue n ≤ ((1 + (p - 1) * ρ) / p) ^ n`, establishing
   `GeneralizedXORGame.exists_powValue_le_pow_of_orderedContradiction`.
4. **Main parallel repetition theorem
   ([Braverman and Minzer, §1.2 Theorem 1.3 and Abstract][BravermanMinzer2026]):**
   combining the BLR-trick monotonicity `powValue_le_powValue_blr` (Claim 4.2),
   `no_commutingEmbedding_blr_of_value_lt_one` (Lemma 1.7), and the `0`-player exact repetition
   identity proves unconditional exponential decay
   `val(Ψ^{⊗n}) ≤ (1 - ε)^n`, the `2^{-c n}` bound, and
   `Tendsto (fun n => Ψ.powValue n) atTop (nhds 0)` for every `GeneralizedXORGame` and
   `KPlayerXORGame` over `𝔽_p` with `val(Ψ) < 1`, together with a compatibility corollary for
   binary `TwoProverGame.xorGame`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_iff_exists_orderedContradiction`:
  exact equivalence between having no commuting embedding and admitting an ordered contradiction
  ([BravermanMinzer2026, §2.2 Lemma 2.3]).
* `Cslib.PCP.GeneralizedXORGame.exists_tensorBias_le_pow_of_orderedContradiction`:
  exponential decay of `tensorBias` in the number of nonzero character coordinates
  ([BravermanMinzer2026, §3.3 Lemma 3.5]).
* `Cslib.PCP.GeneralizedXORGame.powValue_le_of_tensorBias_decay` and
  `Cslib.PCP.GeneralizedXORGame.exists_powValue_le_pow_of_orderedContradiction`:
  Fourier summation to exponential `powValue` decay ([BravermanMinzer2026, §4 Claim 4.1]).
* `Cslib.PCP.GeneralizedXORGame.exists_powValue_le_pow_of_value_lt_one`:
  exponential parallel repetition for all finite generalized XOR games over `𝔽_p`.
* `Cslib.PCP.KPlayerXORGame.exists_powValue_le_pow_of_value_lt_one`:
  **Braverman–Minzer Theorem 1.3** — if a `k`-player XOR game `Ψ` over `𝔽_p` has `Ψ.value < 1`,
  then there exists `ε ∈ (0, 1]` such that `Ψ.powValue n ≤ (1 - ε) ^ n` for all `n : ℕ`.
* `Cslib.PCP.KPlayerXORGame.exists_powValue_le_two_rpow_neg_of_value_lt_one` and
  `Cslib.PCP.KPlayerXORGame.tendsto_powValue_zero_of_value_lt_one`:
  `2^{-c n}` decay rate and asymptotic vanishing of `Ψ.powValue n`.
* `Cslib.PCP.KPlayerXORGame.exists_pow_value_le_pow_of_xorGame_value_lt_one`:
  compatibility corollary for `TwoProverGame.xorGame`.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP

open Finset Filter Real

namespace GeneralizedXORGame

/-! ### Converse of Lemma 2.3: ordered contradictions obstruct commuting embeddings -/

section OrderedContradictionObstructs

variable {p : ℕ} [NeZero p] {N : ℕ} {P : Type*} [Fintype P] {Q : P → Type*}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem commutingEmbedding_eigen_inv {Φ : GeneralizedXORGame p P Q}
    (E : CommutingEmbedding Φ V) {q : (∀ i : P, Q i) × ZMod p} (hq : q ∈ Φ.dist.support) :
    (Finset.univ.noncommProd (fun i : P => (E.op i (q.fst i))⁻¹)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left.inv_right)) E.state =
      ZMod.stdAddChar (-q.snd) • E.state := by
  let Ppos := Finset.univ.noncommProd (fun i : P => E.op i (q.fst i))
    (fun i _ j _ hij => E.commute i j hij _ _)
  have hmul1 : Ppos * Finset.univ.noncommProd (fun i : P => (E.op i (q.fst i))⁻¹)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left.inv_right) = 1 := by
    have hm := Finset.noncommProd_mul_distrib (s := Finset.univ)
      (f := fun i : P => E.op i (q.fst i)) (g := fun i : P => (E.op i (q.fst i))⁻¹)
      (fun i _ j _ hij => E.commute i j hij _ _)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left.inv_right)
      (fun i _ j _ hij => (E.commute i j hij _ _).inv_left)
    exact hm.symm.trans <| (Finset.noncommProd_congr rfl (fun i _ => mul_inv_cancel _) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _))
  apply Ppos.injective
  rw [← mul_apply_eq_comp, hmul1, one_apply_eq_self, map_smul, E.eigen q hq, smul_smul,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul]

/-- An ordered contradiction rules out any commuting embedding over any complex vector space
([Braverman and Minzer, §2.2 Lemma 2.3][BravermanMinzer2026]). Because `CommutingEmbedding` allows
arbitrary invertible complex linear operators `V ≃ₗ[ℂ] V` rather than only Hilbert-space unitaries
([BravermanMinzer2026, Def. 1.6]), this algebraic converse is strictly stronger than the unitary
form. -/
theorem isEmpty_commutingEmbedding_of_orderedContradiction
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    IsEmpty (CommutingEmbedding Φ V) := by
  refine ⟨fun E => ?_⟩
  let opS (i : P) (r : Fin N) : V ≃ₗ[ℂ] V :=
    cond (R.sign r) (E.op i ((R.challenge r).fst i)) (E.op i ((R.challenge r).fst i))⁻¹
  have hcomm {i j : P} (hij : i ≠ j) (r s : Fin N) : Commute (opS i r) (opS j s) := by
    have h := E.commute i j hij ((R.challenge r).fst i) ((R.challenge s).fst j)
    dsimp only [opS]
    cases R.sign r <;> cases R.sign s
    · exact h.inv_left.inv_right
    · exact h.inv_left
    · exact h.inv_right
    · exact h
  have hcomm_list {i j : P} (hij : i ≠ j) (l₁ l₂ : List (Fin N)) :
      Commute (l₁.map (opS i)).prod (l₂.map (opS j)).prod :=
    Commute.list_prod_left _ _ fun _ ha => Commute.list_prod_right _ _ fun _ hb => by
      rcases List.mem_map.mp ha with ⟨r, -, rfl⟩
      rcases List.mem_map.mp hb with ⟨s, -, rfl⟩
      exact hcomm hij r s
  let sT (r : Fin N) : ZMod p := if R.sign r then (R.challenge r).snd else -(R.challenge r).snd
  let M (r : Fin N) : V ≃ₗ[ℂ] V :=
    Finset.univ.noncommProd (fun i : P => opS i r) (fun _ _ _ _ hij => hcomm hij r r)
  have hM_eigen (r : Fin N) : M r E.state = ZMod.stdAddChar (sT r) • E.state := by
    cases hsr : R.sign r
    · simpa only [M, opS, sT, hsr, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] using
        commutingEmbedding_eigen_inv E (R.mem_support r)
    · simpa only [M, opS, sT, hsr, Bool.cond_true, ↓reduceIte] using E.eigen _ (R.mem_support r)
  let prodL (l : List (Fin N)) : V ≃ₗ[ℂ] V :=
    Finset.univ.noncommProd (fun i : P => (l.map (opS i)).prod)
      (fun _ _ _ _ hij => hcomm_list hij l l)
  have hprod (l : List (Fin N)) :
      prodL l E.state = ZMod.stdAddChar (l.map sT).sum • E.state := by
    induction l with
    | nil =>
      simp only [prodL, List.map_nil, List.prod_nil, List.sum_nil, AddChar.map_zero_eq_one,
        one_smul]
      rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ => rfl), one_pow, one_apply_eq_self]
    | cons r l ih =>
      have hsplit : prodL (r :: l) = M r * prodL l :=
        (Finset.noncommProd_congr rfl (fun _ _ => rfl) _).trans <|
          Finset.noncommProd_mul_distrib (f := fun i => opS i r)
            (g := fun i => (l.map (opS i)).prod) (fun _ _ _ _ hij => hcomm hij r r)
            (fun _ _ _ _ hij => hcomm_list hij l l)
            (fun _ _ _ _ hij => by simpa using hcomm_list hij l [r])
      rw [hsplit, mul_apply_eq_comp, ih, map_smul, hM_eigen r, smul_smul, ← AddChar.map_add_eq_mul,
        add_comm, List.map_cons, List.sum_cons]
  have hplayer_one (i : P) : ((List.finRange N).map (opS i)).prod = 1 := by
    simpa only [FreeGroup.lift_mk, List.ofFn_eq_map, List.map_map, Function.comp_def, map_one] using
      congrArg (FreeGroup.lift (E.op i)) (R.word_eq_one i)
  have hall_one : prodL (List.finRange N) = 1 :=
    (Finset.noncommProd_congr rfl (fun i _ => hplayer_one i) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _))
  have heq := hprod (List.finRange N)
  rw [hall_one, one_apply_eq_self, ← List.ofFn_eq_map, List.sum_ofFn] at heq
  have hsub : (ZMod.stdAddChar (∑ r : Fin N, sT r) - 1) • E.state = 0 := by
    rw [sub_smul, one_smul, ← heq, sub_self]
  exact R.target_ne_zero (ZMod.injective_stdAddChar <| (sub_eq_zero.mp <|
    (smul_eq_zero.mp hsub).resolve_right E.state_ne_zero).trans (AddChar.map_zero_eq_one _).symm)

end OrderedContradictionObstructs

/-- Exact characterization of games without commuting embeddings
([Braverman and Minzer, §2.2 Lemma 2.3][BravermanMinzer2026]): a generalized XOR game `Φ` over
`𝔽_p` has no commuting embedding over any complex vector space if and only if `Φ` admits a
finite-length ordered contradiction. Note that `CommutingEmbedding` quantifies over invertible
linear operators `V ≃ₗ[ℂ] V` on arbitrary complex vector spaces `V` rather than unitaries on a
complex Hilbert space ([BravermanMinzer2026, Def. 1.6]), so the forward direction assumes absence
of all invertible-operator commuting embeddings (which is supplied for `Φ.blr` by
`no_commutingEmbedding_blr_of_value_lt_one`). -/
theorem no_commutingEmbedding_iff_exists_orderedContradiction.{u, v} {p : ℕ} [Fact p.Prime]
    {P : Type u} [Fintype P] {Q : P → Type v} (Φ : GeneralizedXORGame p P Q) :
    (∀ (V : Type (max u v)) [AddCommGroup V] [Module ℂ V],
      IsEmpty (CommutingEmbedding Φ V)) ↔
    ∃ N : ℕ, Nonempty (OrderedContradiction Φ N) :=
  ⟨Φ.exists_orderedContradiction_of_no_commutingEmbedding,
    fun ⟨_, ⟨R⟩⟩ _ _ _ => Φ.isEmpty_commutingEmbedding_of_orderedContradiction R⟩

/-! ### Support-restricted tensor-bias decay (Lemma 3.5) and Fourier averaging (Claim 4.1) -/

/-- Tensorized Cauchy–Schwarz decay with explicit support-size threshold `d`
([Braverman and Minzer, §3.3 Lemma 3.5][BravermanMinzer2026]): if `Φ` has an ordered contradiction
of length `N` on a nonempty player set `P`, then there exists `ε ∈ (0, 1]` such that
`‖Φ.tensorBias a F‖ ≤ (1 - ε) ^ d` whenever `a : Fin n → ZMod p` has at least `d` nonzero
coordinates and `F` is `1`-bounded. -/
theorem exists_tensorBias_le_pow_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type*} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (n d : ℕ) (a : Fin n → ZMod p),
        d ≤ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card →
        ∀ (F : ∀ i : P, (Fin n → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
          ‖Φ.tensorBias a F‖ ≤ (1 - ε) ^ d := by
  obtain ⟨ρ, hρ_nn, hρ_lt, hdecay⟩ := exists_tensorBias_decay_of_orderedContradiction Φ R
  refine ⟨1 - ρ, sub_pos.mpr hρ_lt, sub_le_self 1 hρ_nn, fun n d a hd F hF => ?_⟩
  rw [sub_sub_cancel]
  refine (Φ.norm_tensorBias_le_of_support a F hF fun G hG => ?_).trans
    (pow_le_pow_of_le_one hρ_nn hρ_lt.le hd)
  have hcard : Fintype.card {r : Fin n // a r ≠ 0} =
      (Finset.univ.filter fun r : Fin n => a r ≠ 0).card := Fintype.card_subtype _
  rw [← hcard]
  exact hdecay {r : Fin n // a r ≠ 0} (fun r => a r.val) (fun r => r.property) G hG

private theorem sum_pow_card_ne_zero {p : ℕ} [NeZero p] (n : ℕ) (ρ : ℝ) :
    (∑ a : Fin n → ZMod p, ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card) =
      (1 + ((p : ℝ) - 1) * ρ) ^ n := by
  have hterm (a : Fin n → ZMod p) :
      ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card =
        ∏ r : Fin n, if a r = 0 then (1 : ℝ) else ρ := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (c : ZMod p) => if c = 0 then (1 : ℝ) else ρ)]
  have hsingle : (∑ c : ZMod p, if c = 0 then (1 : ℝ) else ρ) = 1 + ((p : ℝ) - 1) * ρ := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      Finset.filter_eq', ite_eq_left (Finset.mem_univ (0 : ZMod p)), Finset.card_singleton,
      Nat.cast_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, Nat.cast_sub (NeZero.one_le), Nat.cast_one]
  simp_rw [hsingle]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Fourier averaging bound** ([Braverman and Minzer, §4 Claim 4.1][BravermanMinzer2026]):
if every `n`-fold character tensor bias of `Φ` decays as `ρ ^ |supp(a)|`, then
`Φ.powValue n ≤ ((1 + (p - 1) * ρ) / p) ^ n`. -/
theorem powValue_le_of_tensorBias_decay {p : ℕ} [NeZero p]
    {P : Type*} [Fintype P] [DecidableEq P] {Q : P → Type*} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) {ρ : ℝ} (n : ℕ)
    (hbias : ∀ (a : Fin n → ZMod p) (F : ∀ i : P, (Fin n → Q i) → ℂ),
      (∀ i x, ‖F i x‖ ≤ 1) →
      ‖Φ.tensorBias a F‖ ≤ ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card) :
    Φ.powValue n ≤ ((1 + ((p : ℝ) - 1) * ρ) / (p : ℝ)) ^ n := by
  have : Nonempty (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) := ⟨fun _ _ _ => 0⟩
  rw [powValue_eq]
  refine ciSup_le fun f => ?_
  have hF (a : Fin n → ZMod p) (i : P) (x : Fin n → Q i) :
      ‖∏ r : Fin n, ZMod.stdAddChar (a r * f i x r)‖ ≤ 1 := by
    rw [norm_prod]
    exact (Finset.prod_eq_one fun r _ => AddChar.norm_apply _ _).le
  have hnorm_win : Φ.powWinProb n f =
      ((p : ℝ) ^ n)⁻¹ *
        ‖∑ a : Fin n → ZMod p,
          Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r))‖ := by
    have h := congrArg norm (Φ.powWinProb_eq_sum_tensorBias n f)
    rw [Complex.norm_real, Real.norm_of_nonneg (Φ.powWinProb_nonneg n f), norm_mul, norm_inv,
      norm_pow, Complex.norm_natCast] at h
    exact h
  have hinv_nn : 0 ≤ ((p : ℝ) ^ n)⁻¹ := by positivity
  calc Φ.powWinProb n f
      = ((p : ℝ) ^ n)⁻¹ *
          ‖∑ a : Fin n → ZMod p,
            Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r))‖ :=
        hnorm_win
    _ ≤ ((p : ℝ) ^ n)⁻¹ *
          ∑ a : Fin n → ZMod p,
            ‖Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hinv_nn
    _ ≤ ((p : ℝ) ^ n)⁻¹ *
          ∑ a : Fin n → ZMod p, ρ ^ (Finset.univ.filter fun r : Fin n => a r ≠ 0).card :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => hbias a _ (hF a)) hinv_nn
    _ = ((p : ℝ) ^ n)⁻¹ * (1 + ((p : ℝ) - 1) * ρ) ^ n := by rw [sum_pow_card_ne_zero n ρ]
    _ = ((1 + ((p : ℝ) - 1) * ρ) / (p : ℝ)) ^ n := by rw [div_pow, div_eq_inv_mul]

private theorem powValue_eq_value_pow_of_isEmpty {p : ℕ} [NeZero p]
    {P : Type*} [Fintype P] [IsEmpty P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) :
    Φ.powValue n = Φ.value ^ n := by
  let E : Set ((∀ i : P, Q i) × ZMod p) := {q | (0 : ZMod p) = q.snd}
  have hval : Φ.value = (Φ.dist.toOuterMeasure E).toReal := by
    have : Nonempty (∀ i : P, Q i → ZMod p) := ⟨fun i => isEmptyElim i⟩
    have hwin (f : ∀ i : P, Q i → ZMod p) : Φ.winProb f = (Φ.dist.toOuterMeasure E).toReal := by
      simp only [winProb_eq, Fintype.sum_empty, E]
    simp only [value_eq, hwin, ciSup_const]
  have hpow (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
      Φ.powWinProb n f = Φ.value ^ n := by
    rw [powWinProb_eq]
    have hset : {q : Fin n → (∀ i : P, Q i) × ZMod p |
        ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd} =
        {q | ∀ r : Fin n, q r ∈ E} := by
      ext q
      simp only [Set.mem_ofPred_eq, Fintype.sum_empty, E]
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_pi_forall, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, hval]
  have : Nonempty (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) := ⟨fun i => isEmptyElim i⟩
  simp only [powValue_eq, hpow, ciSup_const]

/-- Any finite generalized XOR game over `𝔽_p` admitting an ordered contradiction has
exponentially decaying parallel repetition value
([Braverman and Minzer, §4 Claim 4.1][BravermanMinzer2026]). -/
theorem exists_powValue_le_pow_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type*} [Fintype P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Φ.powValue n ≤ (1 - ε) ^ n := by
  classical
  rcases isEmpty_or_nonempty P with hEmp | hNe
  · have hne_snd : ∃ r : Fin N, (R.challenge r).snd ≠ 0 := by
      by_contra hall
      push Not at hall
      exact R.target_ne_zero (Finset.sum_eq_zero fun r _ => by simp [hall r])
    obtain ⟨r, hr⟩ := hne_snd
    have hval : Φ.value < 1 := Φ.value_lt_one_iff.mpr fun _ =>
      ⟨R.challenge r, R.mem_support r, by simpa [Fintype.sum_empty] using hr.symm⟩
    refine ⟨1 - Φ.value, sub_pos.mpr hval, sub_le_self 1 Φ.value_nonneg, fun n => ?_⟩
    rw [sub_sub_cancel, Φ.powValue_eq_value_pow_of_isEmpty n]
  · have (i : P) : Fintype (Q i) := Fintype.ofFinite (Q i)
    obtain ⟨ε₀, hε₀_pos, hε₀_le, hdecay⟩ := exists_tensorBias_le_pow_of_orderedContradiction Φ R
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    let ρ : ℝ := 1 - ε₀
    let ρ' : ℝ := (1 + ((p : ℝ) - 1) * ρ) / (p : ℝ)
    have hρ'_nn : 0 ≤ ρ' := div_nonneg (by nlinarith) hp_pos.le
    have hρ'_lt : ρ' < 1 := (div_lt_one hp_pos).mpr (by nlinarith)
    refine ⟨1 - ρ', sub_pos.mpr hρ'_lt, sub_le_self 1 hρ'_nn, fun n => ?_⟩
    rw [sub_sub_cancel]
    exact Φ.powValue_le_of_tensorBias_decay n fun a F hF => hdecay n _ a le_rfl F hF

/-! ### Full parallel repetition theorem for generalized XOR games -/

/-- **Exponential parallel repetition for generalized XOR games over `𝔽_p`**
([Braverman and Minzer, §1.2 Theorem 1.3 and §4][BravermanMinzer2026]): for any finite player set
`P` (including `P` empty), finite question alphabets `Q`, and prime modulus `p`, if `Φ.value < 1`
then there exists `ε ∈ (0, 1]` depending only on `Φ` such that `Φ.powValue n ≤ (1 - ε) ^ n` for
all `n : ℕ`. -/
theorem exists_powValue_le_pow_of_value_lt_one.{u, v} {p : ℕ} [Fact p.Prime]
    {P : Type u} [Fintype P] {Q : P → Type v} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Φ.powValue n ≤ (1 - ε) ^ n := by
  classical
  obtain ⟨N, ⟨R⟩⟩ := Φ.blr.exists_orderedContradiction_of_no_commutingEmbedding fun _ _ _ =>
    Φ.no_commutingEmbedding_blr_of_value_lt_one hval
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ := Φ.blr.exists_powValue_le_pow_of_orderedContradiction R
  exact ⟨ε, hε_pos, hε_le, fun n => (Φ.powValue_le_powValue_blr n).trans (hdecay n)⟩

/-- Base-`2` exponential decay form of parallel repetition for generalized XOR games over `𝔽_p`
([Braverman and Minzer, Abstract and §1.2 Theorem 1.3][BravermanMinzer2026]): if `Φ.value < 1`,
then there exists `c > 0` such that `Φ.powValue n ≤ 2 ^ (-c * n)` for all `n : ℕ`. -/
theorem exists_powValue_le_two_rpow_neg_of_value_lt_one {p : ℕ} [Fact p.Prime]
    {P : Type*} [Fintype P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Φ.powValue n ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ := Φ.exists_powValue_le_pow_of_value_lt_one hval
  let ρ : ℝ := max (1 - ε) (1 / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ_lt : ρ < 1 := max_lt (by linarith) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
  let c : ℝ := -(Real.log ρ) / Real.log 2
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hlogρ_neg) hlog2_pos
  refine ⟨c, hc_pos, fun n => ?_⟩
  have hstep1 : Φ.powValue n ≤ ρ ^ n :=
    (hdecay n).trans (pow_le_pow_left₀ (by linarith) (le_max_left _ _) n)
  have hpow_eq : ρ ^ n = (2 : ℝ) ^ (-c * (n : ℝ)) := by
    rw [← Real.rpow_natCast ρ n, Real.rpow_def_of_pos hρ_pos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [c]
    field_simp [hlog2_pos.ne']
  exact hpow_eq ▸ hstep1

/-- Asymptotic vanishing of `Φ.powValue n` as `n → ∞` whenever `Φ.value < 1`. -/
theorem tendsto_powValue_zero_of_value_lt_one {p : ℕ} [Fact p.Prime]
    {P : Type*} [Fintype P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1) :
    Tendsto (fun n => Φ.powValue n) atTop (nhds 0) := by
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ := Φ.exists_powValue_le_pow_of_value_lt_one hval
  exact squeeze_zero Φ.powValue_nonneg hdecay
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))

end GeneralizedXORGame

/-! ### Top-level parallel repetition theorems for `k`-player XOR games over `𝔽_p` -/

namespace KPlayerXORGame

/-- **Parallel repetition for `k`-player XOR games over `𝔽_p`**
([Braverman and Minzer, §1.2 Theorem 1.3][BravermanMinzer2026]): if a `k`-player XOR game `Ψ` over
a prime field `𝔽_p` with finite question alphabets satisfies `Ψ.value < 1`, then there exists
`ε ∈ (0, 1]` depending only on `Ψ` such that `Ψ.powValue n ≤ (1 - ε) ^ n` for all `n : ℕ`. -/
theorem exists_powValue_le_pow_of_value_lt_one {p k : ℕ} [Fact p.Prime]
    {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (hval : Ψ.value < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, Ψ.powValue n ≤ (1 - ε) ^ n := by
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ :=
    Ψ.toGeneralized.exists_powValue_le_pow_of_value_lt_one (by rwa [Ψ.value_toGeneralized])
  exact ⟨ε, hε_pos, hε_le, fun n => by simpa only [Ψ.powValue_toGeneralized n] using hdecay n⟩

/-- **Base-`2` exponential parallel repetition for `k`-player XOR games over `𝔽_p`**
([Braverman and Minzer, Abstract and §1.2 Theorem 1.3][BravermanMinzer2026]): if `Ψ.value < 1`,
then there exists `c > 0` depending only on `Ψ` such that `Ψ.powValue n ≤ 2 ^ (-c * n)` for all
`n : ℕ`. -/
theorem exists_powValue_le_two_rpow_neg_of_value_lt_one {p k : ℕ} [Fact p.Prime]
    {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (hval : Ψ.value < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Ψ.powValue n ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  obtain ⟨c, hc_pos, hdecay⟩ :=
    Ψ.toGeneralized.exists_powValue_le_two_rpow_neg_of_value_lt_one
      (by rwa [Ψ.value_toGeneralized])
  exact ⟨c, hc_pos, fun n => by simpa only [Ψ.powValue_toGeneralized n] using hdecay n⟩

/-- Asymptotic vanishing of `Ψ.powValue n` as `n → ∞` for any `k`-player XOR game `Ψ` over `𝔽_p`
with `Ψ.value < 1`. -/
theorem tendsto_powValue_zero_of_value_lt_one {p k : ℕ} [Fact p.Prime]
    {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (hval : Ψ.value < 1) :
    Tendsto (fun n => Ψ.powValue n) atTop (nhds 0) := by
  have h := Ψ.toGeneralized.tendsto_powValue_zero_of_value_lt_one (by rwa [Ψ.value_toGeneralized])
  simpa only [Ψ.powValue_toGeneralized] using h

/-- Compatibility corollary for binary two-prover XOR games (`TwoProverGame.xorGame`): if
`(TwoProverGame.xorGame μ t).value < 1`, then `((TwoProverGame.xorGame μ t).pow n).value` decays
exponentially as `(1 - ε) ^ n`. For general two-prover games, Holenstein's
`TwoProverGame.value_pow_le` in `CslibFrontier/Computability/PCP/ParallelRepetition.lean` already
yields an explicit quantitative bound; this corollary exercises the `ofTwoProverXORGame` bridge. -/
theorem exists_pow_value_le_pow_of_xorGame_value_lt_one.{u} {X Y : Type u} [Finite X] [Finite Y]
    (μ : PMF (X × Y)) (t : X → Y → Bool) (hval : (TwoProverGame.xorGame μ t).value < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, ((TwoProverGame.xorGame μ t).pow n).value ≤ (1 - ε) ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ :=
    (ofTwoProverXORGame μ t).exists_powValue_le_pow_of_value_lt_one
      (by rwa [value_ofTwoProverXORGame μ t])
  exact ⟨ε, hε_pos, hε_le, fun n => by
    simpa only [powValue_ofTwoProverXORGame μ t n] using hdecay n⟩

end KPlayerXORGame

/-! ### Inline non-vacuity and boundary witnesses -/

section NonVacuityWitnesses

open Cslib.Probability.PMF (uniformOfFintype)

/-- Non-vacuity witness on the 3-player GHZ game over `𝔽₂` ([BravermanMinzer2026, §1.1]):
`val(GHZ) < 1`, yielding exponential decay, base-`2` decay, and asymptotic vanishing. -/
private example :
    let ghzTriple : Fin 4 → (Fin 3 → Bool) := fun
      | ⟨0, _⟩ => ![false, false, false]
      | ⟨1, _⟩ => ![false, true, true]
      | ⟨2, _⟩ => ![true, false, true]
      | ⟨3, _⟩ => ![true, true, false]
    let ghz : KPlayerXORGame 2 3 (fun _ => Bool) :=
      { questions := (uniformOfFintype (Fin 4)).map ghzTriple
        target := fun q => if q 0 || q 1 || q 2 then 1 else 0 }
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, ghz.powValue n ≤ (1 - ε) ^ n) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ghz.powValue n ≤ (2 : ℝ) ^ (-c * (n : ℝ))) ∧
    Tendsto (fun n => ghz.powValue n) atTop (nhds 0) := by
  intro ghzTriple ghz
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : ghz.value < 1 := by
    rw [KPlayerXORGame.value_lt_one_iff]
    intro f
    by_contra hall
    push Not at hall
    have hmem (i : Fin 4) : ghzTriple i ∈ ghz.questions.support := by
      rw [PMF.support_map]; exact ⟨i, by simp, rfl⟩
    have h0 := hall (ghzTriple 0) (hmem 0)
    have h1 := hall (ghzTriple 1) (hmem 1)
    have h2 := hall (ghzTriple 2) (hmem 2)
    have h3 := hall (ghzTriple 3) (hmem 3)
    simp only [Fin.sum_univ_three, ghz, ghzTriple, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3
    have h2z (z : ZMod 2) : z + z = 0 := by fin_cases z <;> rfl
    have hsum : (f 0 false + f 1 false + f 2 false) + (f 0 false + f 1 true + f 2 true) +
        (f 0 true + f 1 false + f 2 true) + (f 0 true + f 1 true + f 2 false) = 0 := by
      calc (f 0 false + f 1 false + f 2 false) + (f 0 false + f 1 true + f 2 true) +
            (f 0 true + f 1 false + f 2 true) + (f 0 true + f 1 true + f 2 false)
          = (f 0 false + f 0 false) + (f 0 true + f 0 true) +
            (f 1 false + f 1 false) + (f 1 true + f 1 true) +
            (f 2 false + f 2 false) + (f 2 true + f 2 true) := by ring
        _ = 0 := by simp only [h2z]
    rw [h0, h1, h2, h3] at hsum
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp only [zero_add, h11, one_ne_zero] at hsum
  exact ⟨ghz.exists_powValue_le_pow_of_value_lt_one hlt,
    ghz.exists_powValue_le_two_rpow_neg_of_value_lt_one hlt,
    ghz.tendsto_powValue_zero_of_value_lt_one hlt⟩

/-- Non-vacuity witness on the odd-prime `𝔽₃` 3-player XOR game (`p = 3, k = 3`) and the `0`-player
boundary (`p = 3, k = 0`). -/
private example (n : ℕ) :
    let mod3 : KPlayerXORGame 3 3 (fun _ => Bool) :=
      { questions := uniformOfFintype (Fin 3 → Bool)
        target := fun q => if q 0 && q 1 && q 2 then 1 else 0 }
    let empty3 : KPlayerXORGame 3 0 (fun _ => Unit) :=
      { questions := PMF.pure (fun _ => ())
        target := fun _ => 1 }
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : ℕ, mod3.powValue m ≤ (1 - ε) ^ m) ∧
    empty3.toGeneralized.powValue n = empty3.toGeneralized.value ^ n ∧
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : ℕ, empty3.powValue m ≤ (1 - ε) ^ m) := by
  intro mod3 empty3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod3 : mod3.value < 1 := by
    rw [KPlayerXORGame.value_lt_one_iff]
    intro f
    by_contra hall
    push Not at hall
    have h00 := hall ![false, false, true] (by simp [mod3])
    have h01 := hall ![false, true, true] (by simp [mod3])
    have h10 := hall ![true, false, true] (by simp [mod3])
    have h11 := hall ![true, true, true] (by simp [mod3])
    simp only [Fin.sum_univ_three, mod3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
    have hsum : (f 0 false + f 1 false + f 2 true) - (f 0 false + f 1 true + f 2 true) -
        (f 0 true + f 1 false + f 2 true) + (f 0 true + f 1 true + f 2 true) = 0 := by ring
    rw [h00, h01, h10, h11] at hsum
    simp only [sub_zero, zero_add, one_ne_zero] at hsum
  have hempty : empty3.value < 1 := by
    rw [KPlayerXORGame.value_lt_one_iff]
    intro f
    exact ⟨fun _ => (), by simp [empty3], by simp [empty3]⟩
  exact ⟨mod3.exists_powValue_le_pow_of_value_lt_one hmod3,
    empty3.toGeneralized.powValue_eq_value_pow_of_isEmpty n,
    empty3.exists_powValue_le_pow_of_value_lt_one hempty⟩

end NonVacuityWitnesses

end Cslib.PCP
