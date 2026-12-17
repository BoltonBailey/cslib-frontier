/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPiEncoding
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
import CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepthGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic subexponential-time PIT for constant-depth arithmetic formulas and circuits

This module combines the certified subexponential-time constant-depth hitting-set generator
(`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepthGenerator`) with the
polynomial-time rational formula and bounded-depth circuit evaluators
(`CslibFrontier.Computability.Circuit.Arithmetic.SigmaPiEncoding`) to place deterministic
Polynomial Identity Testing (PIT) for constant-product-depth unbounded-fan-in formulas and
unrestricted (single-output, possibly non-simple multigraph) circuits over `ℚ` inside
`Cslib.Complexity.SUBEXP`:

* `Cslib.Circuits.Arithmetic.ConstantDepthFormulaPIT Δ`: unbounded-fan-in rational formulas of
  product-depth at most `Δ` computing the formal zero polynomial (encoded by `encRatSPFormula`).
* `Cslib.Circuits.Arithmetic.ConstantDepthCircuitPIT Δ`: single-output unbounded-fan-in rational
  circuits (allowing repeated input wires into product gates) of product-depth at most `Δ` computing
  the formal zero polynomial (encoded by `encRatSPCircuit`).

For every fixed product-depth `Δ` and every `ε > 0`, choosing `t = ⌈(ε / 2)⁻¹⌉₊`, widening any
formula to `N = max (n + nodeCount) N₀` or any unfolded circuit to `N = max (wireSize + 1) N₀`
variables (so the asymptotic threshold `N₀` is always cleared and the polynomial size bound holds
unconditionally even when product gates repeat input wires), enumerating `constantDepthHittingList`
at `(c, t, N)`, and testing whether every hitting-set point evaluates to `0` decides both problems
deterministically in native multi-tape Turing-machine time `O(2 ^ ⌈m ^ ε⌉₊)`, where `m` is the
bit-length of the encoded input.

## Relation to the literature

This delivers a deterministic subexponential-time (`SUBEXP`) PIT step over `ℚ` toward #891,
following the constant-depth lower-bound to hitting-set pipeline of [LimayeSrinivasanTavenas2021],
[ChouKumarSolomon2019], and [BhattacharjeeEtAl2025] with explicit native multi-tape Turing-machine
complexity certificates. Primary-source locator verification and `CslibFrontierResults`
registration remain tracked under #891.

## Main definitions

* `Cslib.Circuits.Arithmetic.ConstantDepthFormulaPIT`: constant-product-depth rational formula PIT.
* `Cslib.Circuits.Arithmetic.ConstantDepthCircuitPIT`: constant-product-depth rational circuit PIT.

## Main results

* `Cslib.Circuits.Arithmetic.constantDepthFormulaPIT_mem_SUBEXP`:
  `ConstantDepthFormulaPIT Δ ∈ SUBEXP encRatSPFormula` for every `Δ : ℕ`.
* `Cslib.Circuits.Arithmetic.constantDepthCircuitPIT_mem_SUBEXP`:
  `ConstantDepthCircuitPIT Δ ∈ SUBEXP encRatSPCircuit` for every `Δ : ℕ`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021]
* [C.-N. Chou, M. Kumar, N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019]
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025] (unrefereed preprint)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Filter Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Decision problems -/

/-- **Constant-depth formula Polynomial Identity Testing (`ConstantDepthFormulaPIT Δ`)** over `ℚ`:
unbounded-fan-in rational formulas of product-depth at most `Δ` whose formal polynomial in
`MvPolynomial (Fin n) ℚ` is identically zero. -/
@[expose] def ConstantDepthFormulaPIT (Δ : ℕ) : Set (Σ n, SPFormula ℚ n) :=
  {F | F.2.polynomial = 0 ∧ F.2.productDepth ≤ Δ}

/-- **Constant-depth circuit Polynomial Identity Testing (`ConstantDepthCircuitPIT Δ`)** over `ℚ`:
single-output unbounded-fan-in rational circuits (allowing repeated input wires into product gates)
of product-depth at most `Δ` whose formal polynomial in `MvPolynomial (Fin n) ℚ` is zero. -/
@[expose] def ConstantDepthCircuitPIT (Δ : ℕ) : Set (Σ n, SPCircuit ℚ n) :=
  {C | C.2.polynomial = 0 ∧ C.2.productDepth ≤ Δ}

private theorem eval_spCircuit_eq_eval_polynomial {n : ℕ} (C : SPCircuit ℚ n) (x : Fin n → ℚ) :
    C.eval (sigmaPiInterpretation ℚ) x 0 = MvPolynomial.eval x C.polynomial := by
  rw [← C.eval_toFormula 0 (sigmaPiInterpretation ℚ) x, ← SPFormula.eval_polynomial,
    SPCircuit.polynomial_toFormula]

/-! ### Generic subexponential-time hitting-set decision bridge -/

private theorem poly_two_pow_exp_le {C D N₀ t m : ℕ} (ht1 : 1 ≤ t) :
    let k := Nat.log 2 (2 * m + 1 + N₀) / t
    C * (m + 2 ^ 2 ^ k + 1) ^ D ≤ 2 ^ (C + D * ((t + 1) * 2 ^ k + t + 2)) := by
  intro k
  have hlogm : Nat.log 2 m ≤ t * 2 ^ k + t := by
    have hmono := Nat.log_mono_right (b := 2) (show m ≤ 2 * m + 1 + N₀ by omega)
    have hdiv : Nat.log 2 (2 * m + 1 + N₀) < t * (k + 1) := Nat.lt_mul_div_succ _ (by omega)
    have hmul := Nat.mul_le_mul_left t (Nat.lt_two_pow_self (n := k)).le
    nlinarith
  have h1 : m + 1 ≤ 2 ^ ((t + 1) * 2 ^ k + t + 1) :=
    (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two m)).trans
      (Nat.pow_le_pow_right two_pos
        (by rw [Nat.succ_eq_add_one, add_mul, one_mul]; linarith [Nat.zero_le (2 ^ k)]))
  have h2 : 2 ^ 2 ^ k ≤ 2 ^ ((t + 1) * 2 ^ k + t + 1) :=
    Nat.pow_le_pow_right two_pos (by nlinarith)
  have hsum : m + 2 ^ 2 ^ k + 1 ≤ 2 ^ ((t + 1) * 2 ^ k + t + 2) := by rw [pow_succ]; omega
  calc C * (m + 2 ^ 2 ^ k + 1) ^ D
      ≤ 2 ^ C * (2 ^ ((t + 1) * 2 ^ k + t + 2)) ^ D :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hsum D)
    _ = 2 ^ (C + D * ((t + 1) * 2 ^ k + t + 2)) := by rw [← pow_mul, Nat.mul_comm _ D, ← pow_add]

private theorem eventually_poly_two_pow_le_rpow (C D N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let t := ⌈(ε / 2)⁻¹⌉₊
    ∀ᶠ m : ℕ in atTop,
      C * (m + 2 ^ 2 ^ (Nat.log 2 (2 * m + 1 + N₀) / t) + 1) ^ D ≤ 2 ^ ⌈(m : ℝ) ^ ε⌉₊ := by
  intro t
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨ht1, htδ⟩ := Nat.one_le_ceil_inv_and hδ
  let M : ℕ := C + D * (t + 3) + 1
  filter_upwards [((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((M : ℝ) * (3 : ℝ) ^ (ε / 2) + (M : ℝ)),
    eventually_ge_atTop (max (N₀ + 1) 1)] with m hm hmn
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hmn
  have hmN : 2 * m + 1 + N₀ ≤ 3 * m := by have := (le_max_left _ _).trans hmn; omega
  set k := Nat.log 2 (2 * m + 1 + N₀) / t
  refine (poly_two_pow_exp_le (C := C) (D := D) (N₀ := N₀) ht1).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have hk_real : ((2 ^ k : ℕ) : ℝ) ≤ (3 * m : ℝ) ^ (ε / 2) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      Nat.two_pow_log_div_le_rpow_of_le (a := 2 * m + 1 + N₀) (b := 3 * m) (by omega) hmN htδ
  have hexp_le : C + D * ((t + 1) * 2 ^ k + t + 2) ≤ M * 2 ^ k + M := by
    have := Nat.one_le_two_pow (n := k); dsimp only [M]; nlinarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (ε / 2) := Real.one_le_rpow (by exact_mod_cast hm1) hδ.le
  have hreal : ((C + D * ((t + 1) * 2 ^ k + t + 2) : ℕ) : ℝ) ≤ (m : ℝ) ^ ε := by
    calc ((C + D * ((t + 1) * 2 ^ k + t + 2) : ℕ) : ℝ)
        ≤ (M : ℝ) * ((2 ^ k : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast hexp_le
      _ ≤ (M : ℝ) * (3 * m : ℝ) ^ (ε / 2) + (M : ℝ) * (m : ℝ) ^ (ε / 2) := by
          nlinarith [hk_real, hm_ge1]
      _ = ((M : ℝ) * (3 : ℝ) ^ (ε / 2) + (M : ℝ)) * (m : ℝ) ^ (ε / 2) := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]; ring
      _ ≤ (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ ε := by rw [← Real.rpow_add (by exact_mod_cast hm1), add_halves]
  exact_mod_cast hreal.trans (Nat.le_ceil _)

private theorem mem_SUBEXP_of_hittingList {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {ok : α → Bool} {scale : α → ℕ} {eval : α × List ℕ → ℚ} (c : ℕ)
    (hscale_le : ∀ a, scale a ≤ 2 * (enc a).length + 1)
    (hok : ComputableInPolyTime ok enc encBool)
    (hscale : ComputableInPolyTime scale enc encUnary)
    (heval : ComputableInPolyTime eval (encProd enc (encList encNat)) encRat)
    (hhit : ∀ t : ℕ, 1 ≤ t → ∃ N₀ : ℕ, ∀ a : α,
      a ∈ A ↔ ok a = true ∧
        ∀ pt ∈ constantDepthHittingList c t (max (scale a) N₀), eval (a, pt) = 0) :
    A ∈ SUBEXP enc := by
  rw [mem_SUBEXP_iff]
  intro ε hε
  let t := ⌈(ε / 2)⁻¹⌉₊
  obtain ⟨ht, -⟩ := Nat.one_le_ceil_inv_and (half_pos hε)
  obtain ⟨N₀, hspec⟩ := hhit t ht
  have hall := allWith (encIn := encProd enc encNatPointList) (encP := enc) (encA := encList encNat)
    (par := Prod.fst) (list := Prod.snd) (test := fun q : α × List ℕ => eval q == 0)
    (by polytime) (by polytime) (by polytime)
  obtain ⟨d, hcheckO⟩ := (show ComputableInPolyTime
    (fun p : α × List (List ℕ) => ok p.1 && p.2.all fun pt => eval (p.1, pt) == 0)
    (encProd enc encNatPointList) encBool by polytime).exists_computableInO_pow
  obtain ⟨ds, hsO⟩ := (show ComputableInPolyTime (fun a => max (scale a) N₀) enc encUnary by
    polytime).exists_computableInO_pow
  have hpair := (ComputableInOWithOutput.of_eq (encIn := enc) (encMid := enc) fun _ => rfl).prod
    ((computableInO_constantDepthHittingList c t ht).comp hsO)
  obtain ⟨cl, hpair_len⟩ := hpair.length_le
  have hset : A = {a | (ok a && (constantDepthHittingList c t (max (scale a) N₀)).all
      fun pt => eval (a, pt) == 0) = true} := by
    ext a; simp [hspec a, List.all_eq_true]
  rw [hset]
  refine DTIME_mono_of_eventually_le
    (eventually_poly_two_pow_le_rpow (3 + (3 * cl + 1) ^ d) ((ds + 1) * (d + 1)) N₀ hε)
    (setOf_mem_DTIME_of_computableInO
      ((hcheckO.comp hpair).mono_time 1 fun a => ?_) fun _ => le_rfl)
  set m := (enc a).length
  set U := m + 2 ^ 2 ^ (Nat.log 2 (2 * m + 1 + N₀) / t) + 1
  have hU1 : 1 ≤ U := Nat.succ_pos _
  have hUd : U ≤ U ^ (ds + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) U
  have hm1 : m + 1 ≤ U := Nat.add_le_add_right (Nat.le_add_right m _) 1
  have hH : 2 ^ 2 ^ (Nat.log 2 (max (scale a) N₀) / t) ≤ U :=
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right
      (Nat.log_mono_right (b := 2) (max_le ((hscale_le a).trans (Nat.le_add_right _ _))
        (Nat.le_add_left _ _)))))).trans ((Nat.le_add_left _ m).trans (Nat.le_succ _))
  have hpow : (m + 1) ^ ds ≤ U ^ (ds + 1) :=
    (Nat.pow_le_pow_left hm1 ds).trans (Nat.pow_le_pow_right hU1 (Nat.le_succ _))
  have hTP : m + ((m + 1) ^ ds + 2 ^ 2 ^ (Nat.log 2 (max (scale a) N₀) / t)) + 1 ≤
      3 * U ^ (ds + 1) := by omega
  set L := (encProd enc encNatPointList (a, constantDepthHittingList c t (max (scale a) N₀))).length
  have hlen1 : L + 1 ≤ (3 * cl + 1) * U ^ (ds + 1) := by
    have hpl := (hpair_len a).trans (Nat.mul_le_mul_left cl hTP)
    dsimp only [Function.comp_def] at hpl
    nlinarith [hU1.trans hUd]
  have hchk : (L + 1) ^ d ≤ (3 * cl + 1) ^ d * U ^ ((ds + 1) * (d + 1)) :=
    ((Nat.pow_le_pow_left hlen1 d).trans_eq (by rw [mul_pow, ← pow_mul])).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU1 (by nlinarith)))
  have hTP' : m + ((m + 1) ^ ds + 2 ^ 2 ^ (Nat.log 2 (max (scale a) N₀) / t)) ≤
      3 * U ^ ((ds + 1) * (d + 1)) :=
    (by omega : _ ≤ 3 * U ^ (ds + 1)).trans (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_right hU1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))))
  change _ + (L + 1) ^ d ≤ _
  linarith

/-! ### Deterministic `SUBEXP` PIT for constant-depth formulas and circuits -/

private theorem subst_castLE_spec {n N : ℕ} (hle : n ≤ N) (G : SPFormula ℚ n) :
    let G' : SPFormula ℚ N := SPFormula.substFormula (fun i => .input (Fin.castLE hle i)) G
    G'.polynomial = MvPolynomial.rename (Fin.castLE hle) G.polynomial ∧
    G'.productDepth ≤ G.productDepth ∧
    G'.nodeCount ≤ G.nodeCount ∧
    (G.polynomial ≠ 0 → G'.polynomial ≠ 0) := by
  have hpoly : (SPFormula.substFormula (fun i => .input (Fin.castLE hle i)) G).polynomial =
      MvPolynomial.rename (Fin.castLE hle) G.polynomial := by
    simp [SPFormula.polynomial_substFormula, SPFormula.polynomial_input,
      MvPolynomial.rename_eq_aeval, Function.comp_def]
  refine ⟨hpoly,
    (SPFormula.productDepth_substFormula_le (B := 0) (fun _ => le_rfl) _).trans (by simp),
    (SPFormula.nodeCount_substFormula_le (S := 1) (fun _ => le_rfl) le_rfl _).trans (by simp),
    fun hne h0 => hne (MvPolynomial.rename_injective _ (Fin.castLE_injective hle)
      (by rwa [← hpoly, map_zero]))⟩

/-- **Deterministic subexponential-time PIT for constant-depth rational formulas.**
For every fixed product-depth bound `Δ`, deciding whether an encoded unbounded-fan-in rational
formula of product-depth at most `Δ` computes the formal zero polynomial belongs to
`SUBEXP encRatSPFormula`. -/
theorem constantDepthFormulaPIT_mem_SUBEXP (Δ : ℕ) :
    ConstantDepthFormulaPIT Δ ∈ SUBEXP encRatSPFormula := by
  have _ := computableInPolyTime_spFormula_productDepth
  have _ := computableInPolyTime_spFormula_nodeCount
  have _ : ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => F.1) encRatSPFormula encUnary :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => (F.1, SPFormula.toRPN F.2))
        encRatSPFormula (encProd encUnary (encList encRatSPToken))).fst'
  refine mem_SUBEXP_of_hittingList (c := 1)
    (ok := fun F : Σ n, SPFormula ℚ n => decide (F.2.productDepth ≤ Δ))
    (scale := fun F : Σ n, SPFormula ℚ n => F.1 + F.2.nodeCount)
    (eval := fun p : (Σ n, SPFormula ℚ n) × List ℕ =>
      p.1.2.eval (sigmaPiInterpretation ℚ) (fun i => (p.2.getD i.val 0 : ℚ)))
    (fun F => by
      have h1 := le_length_encRatSPFormula F
      have h2 := nodeCount_le_length_encRatSPFormula F
      omega)
    (by polytime) (by polytime) computableInPolyTime_evalSPFormula fun t ht => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_hits_constantDepthHittingList_formula ℚ Δ 1 t ht)
  refine ⟨N₀, fun F => ?_⟩
  simp only [ConstantDepthFormulaPIT, Set.mem_ofPred_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hzero, hΔ⟩
    refine ⟨hΔ, fun pt _ => ?_⟩
    rw [← SPFormula.eval_polynomial, hzero, map_zero]
  · rintro ⟨hΔ, hall⟩
    refine ⟨?_, hΔ⟩
    by_contra hne
    set N := max (F.1 + F.2.nodeCount) N₀
    have hle : F.1 ≤ N := (Nat.le_add_right _ _).trans (le_max_left _ _)
    let F' : SPFormula ℚ N := SPFormula.substFormula (fun i => .input (Fin.castLE hle i)) F.2
    obtain ⟨hF'poly, hF'Δ, hF'nc, hF'ne⟩ := subst_castLE_spec hle F.2
    obtain ⟨pt, hpt, hptne⟩ := hN₀ N (le_max_right _ _) F' (hF'Δ.trans hΔ)
      (hF'nc.trans (by
        rw [pow_one]; exact (Nat.le_add_left _ _).trans (le_max_left _ _)))
      (hF'ne hne)
    rw [hF'poly, MvPolynomial.eval_rename, SPFormula.eval_polynomial] at hptne
    exact hptne (hall pt hpt)

/-- **Deterministic subexponential-time PIT for unrestricted constant-depth rational circuits.**
For every fixed product-depth bound `Δ`, deciding whether an encoded single-output unbounded-fan-in
rational circuit (possibly repeating input wires into product gates) of product-depth at most `Δ`
computes the formal zero polynomial belongs to `SUBEXP encRatSPCircuit`. -/
theorem constantDepthCircuitPIT_mem_SUBEXP (Δ : ℕ) :
    ConstantDepthCircuitPIT Δ ∈ SUBEXP encRatSPCircuit := by
  have hpd := computableInPolyTime_spCircuit_productDepth
  have hws := computableInPolyTime_spCircuit_wireSize
  refine mem_SUBEXP_of_hittingList (c := 2 * Δ + 1)
    (ok := fun C : Σ n, SPCircuit ℚ n => decide (C.2.productDepth ≤ Δ))
    (scale := fun C : Σ n, SPCircuit ℚ n => C.2.wireSize + 1)
    (eval := fun p : (Σ n, SPCircuit ℚ n) × List ℕ => evalSPCircuitBounded Δ p.1 p.2)
    (fun C => (wireSize_add_one_le_length_encRatSPCircuit C).trans (by omega))
    (by polytime) (by polytime) (computableInPolyTime_evalSPCircuitBounded Δ) fun t ht => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_hits_constantDepthHittingList_formula ℚ Δ (2 * Δ + 1) t ht)
  refine ⟨N₀, fun C => ?_⟩
  simp only [ConstantDepthCircuitPIT, Set.mem_ofPred_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hzero, hΔ⟩
    refine ⟨hΔ, fun pt _ => ?_⟩
    rw [evalSPCircuitBounded_eq_eval hΔ, eval_spCircuit_eq_eval_polynomial, hzero, map_zero]
  · rintro ⟨hΔ, hall⟩
    refine ⟨?_, hΔ⟩
    by_contra hne
    set N := max (C.2.wireSize + 1) N₀
    have hle : C.1 ≤ N :=
      (Nat.le_succ_of_le (Nat.le_add_left C.1 (C.2.size + C.2.wireCount))).trans
        (le_max_left _ _)
    let F' : SPFormula ℚ N :=
      SPFormula.substFormula (fun i => .input (Fin.castLE hle i)) C.2.toSPFormula
    obtain ⟨hF'poly, hF'Δ, hF'nc, hF'ne⟩ := subst_castLE_spec hle C.2.toSPFormula
    obtain ⟨pt, hpt, hptne⟩ := hN₀ N (le_max_right _ _) F'
      (hF'Δ.trans ((SPCircuit.productDepth_toSPFormula_le C.2).trans hΔ))
      (hF'nc.trans ((SPCircuit.nodeCount_toSPFormula_le_wireCount C.2).trans
        ((Nat.pow_le_pow_right (by omega) (by omega)).trans
          (Nat.pow_le_pow_left ((Nat.add_comm C.2.wireCount C.2.size ▸
            le_max_left (C.2.wireSize + 1) N₀ :
              C.2.wireCount + C.2.size + C.1 + 1 ≤ N)) _))))
      (hF'ne (by rwa [SPCircuit.polynomial_toSPFormula]))
    rw [hF'poly, MvPolynomial.eval_rename] at hptne
    change MvPolynomial.eval (fun i : Fin C.1 => (pt.getD i.val 0 : ℚ))
        C.2.toSPFormula.polynomial ≠ 0 at hptne
    rw [SPCircuit.polynomial_toSPFormula, ← eval_spCircuit_eq_eval_polynomial,
      ← evalSPCircuitBounded_eq_eval hΔ] at hptne
    exact hptne (hall pt hpt)

/-! ### Checked non-vacuity and boundary examples -/

/-- Positive boundary: `x₀ - x₀` lies in `ConstantDepthFormulaPIT 0`. -/
private example :
    (⟨1, SPFormula.add ![1, -1] ![.input 0, .input 0]⟩ : Σ n, SPFormula ℚ n) ∈
      ConstantDepthFormulaPIT 0 := by
  refine ⟨?_, ?_⟩
  · simp [SPFormula.add, SPFormula.polynomial, sigmaPiInterpretationWith, Fin.sum_univ_two]
  · simp [SPFormula.add, SPFormula.productDepth]

/-- Nonzero boundary: `x₀` does not lie in `ConstantDepthFormulaPIT 0`. -/
private example :
    (⟨1, .input 0⟩ : Σ n, SPFormula ℚ n) ∉ ConstantDepthFormulaPIT 0 := by
  rintro ⟨h0, -⟩
  exact MvPolynomial.X_ne_zero (0 : Fin 1) h0

/-- Depth boundary: `0 * 0` has product-depth `1` and does not lie in
`ConstantDepthFormulaPIT 0`. -/
private example :
    (⟨1, SPFormula.mul ![SPFormula.const 0, SPFormula.const 0]⟩ : Σ n, SPFormula ℚ n) ∉
      ConstantDepthFormulaPIT 0 := by
  rintro ⟨-, hΔ⟩
  simp [SPFormula.mul, SPFormula.productDepth, SPFormula.const] at hΔ

/-- Live multigraph circuit witness: `x₀ * x₀ - x₀ * x₀` (every gate reachable from output,
product-depth `1`, `wireCount = 4`, non-simple `mul` gate) lies in `ConstantDepthCircuitPIT 1`
while failing `SPCircuit.IsSimple`. -/
private example :
    let p0 : Program (sigmaPiSignature ℚ) 1 1 :=
      Program.empty.gate ⟨SigmaPiOp.mul 2, ![Wire.input 0, Wire.input 0]⟩
    let p1 : Program (sigmaPiSignature ℚ) 1 2 :=
      p0.gate ⟨SigmaPiOp.add 2 ![1, -1], ![Wire.gate 0, Wire.gate 0]⟩
    let C : Σ n, SPCircuit ℚ n := ⟨1, ⟨p1, ![.gate 1]⟩⟩
    C ∈ ConstantDepthCircuitPIT 1 ∧ ¬ C.2.IsSimple := by
  intro p0 p1 C
  refine ⟨⟨?_, by decide⟩, fun h => ?_⟩
  · simp only [C, p1, SPCircuit.polynomial, Circuit.eval, Function.comp_apply, Program.trace,
      Matrix.cons_val_zero, Wire.elim_gate]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Program.eval_gate_last, Line.eval,
      sigmaPiInterpretationWith, Fin.sum_univ_two]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Wire.elim_gate,
      map_one, one_mul, map_neg, neg_mul, add_neg_cancel]
  · have hinj := h ⟨0, by decide⟩ 2 rfl
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)

end Cslib.Circuits.Arithmetic
