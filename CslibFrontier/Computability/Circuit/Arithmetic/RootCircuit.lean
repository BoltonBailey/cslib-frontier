/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Tactic.TotalDegree

/-!
# Arithmetic circuits for polynomial roots in characteristic zero

Over a field `K` of characteristic zero, if a nonzero polynomial `Q : MvPolynomial (Fin (k + 1)) K`
of total degree at most `D` is computed by an arithmetic circuit (`Cslib.Circuits.Circuit` over
`arithSignature K`) with at most `s` gates, and `g : MvPolynomial (Fin k) K` is a polynomial root
of `Q` in its last variable (`aeval (Fin.lastCases g X) Q = 0`), then `g` is computed by an
arithmetic circuit with at most `(s + D + 2) ^ 18` gates (`exists_circuit_of_root`), independently
of the ambient number of variables `k`.

This formalizes the polynomial-root case of Kaltofen's straight-line factorization theorem
[Kaltofen1989; Burgisser2000]—the exact root-extraction step needed by the Kabanets–Impagliazzo
hardness-to-hitting-set argument [KabanetsImpagliazzo2004]—parallel to the bounded-depth formula
theorem `Cslib.Circuits.Arithmetic.SPFormula.exists_formula_of_root`. General multivariate
factorization into arbitrary-degree irreducible factors is not formalized here.

## Proof overview

1. **Automatic root-degree bound (`MvPolynomial.totalDegree_root_le`).** Because the monic linear
   polynomial `y - g(x)` divides `Q(x, y)` in `K[x][y]`, `g.totalDegree ≤ Q.totalDegree ≤ D`.
2. **Active-prefix variable reduction (`k` → `m ≤ s + 1`, zero extra gates).** Every binary gate
   has fan-in at most `2`, so `Circuit.card_inputSupport_le_size` shows that at most `m ≤ s + 1`
   prefix variables `S_act ⊆ Fin k` belong to `c.inputSupport`. Rewiring unread prefix inputs to
   the last input via `Circuit.wiring` yields `Q_small` in `m + 1` variables with `HasCircuit
   Q_small s`, `Q_small ≠ 0`, and `Q = rename liftEmb Q_small`. Along every line varying inactive
   coordinates over an active point where `(lastVariableEquiv K m Q_small).leadingCoeff ≠ 0`,
   `Polynomial.natDegree_comp` forces `g` to be constant on inactive coordinates, proving
   `g = rename emb g_small` for the restriction `g_small` of `g` to `S_act`.
3. **Output-level Lagrange interpolation and Lagrange inversion.** Evaluating `c_small` directly at
   polynomial substitutions (`Circuit.aeval_polynomial_mvPolynomial`) avoids gate-by-gate Strassen
   homogenization regardless of internal gate degrees. Combining the closed Lagrange-inversion root
   formula `MvPolynomial.exists_shift_eq_truncate_sum_of_aeval_lastCases` [BhattacharjeeEtAl2025]
   with last-variable coefficient interpolation and scaling-based degree truncation builds a circuit
   for `g_small` of size at most `(s + D + 2) ^ 18`, which rewires along `emb` at zero gate cost to
   compute `g`. The explicit exponent `18` is original and not optimized.

## Main definitions

* `Cslib.Circuits.Arithmetic.HasCircuit`: formal computation of a multivariate polynomial by a
  single-output arithmetic circuit within a gate budget.

## Main results

* `Cslib.Circuits.Arithmetic.HasCircuit.aeval`,
  `Cslib.Circuits.Arithmetic.HasCircuit.rename`,
  `Cslib.Circuits.Arithmetic.HasCircuit.shift`,
  `Cslib.Circuits.Arithmetic.HasCircuit.ofSparse`: closure of `HasCircuit` under polynomial
  substitution, variable renaming, constant shifts, and sparse monomial expansion.
* `Cslib.Circuits.Arithmetic.exists_circuit_of_root`: unconditional `(s + D + 2) ^ 18` circuit-size
  bound for any polynomial root of a nonzero circuit in characteristic zero.

## References

* [E. Kaltofen, *Factorization of Polynomials Given by Straight-Line Programs*][Kaltofen1989]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

universe u

/-- `p` is computed as a formal polynomial by a single-output arithmetic circuit over `K`
(binary addition and multiplication gates and scalar constant gates, all counted in `size`)
with at most `s` gates.

Unlike `Cslib.Circuits.Arithmetic.ComputedWithin`, which bounds input-plus-gate node count
(`n + c.size ≤ s`), `HasCircuit` counts only internal and constant gates (`c.size ≤ s`) on a fixed
input arity `Fin n`, matching `VP` and `exists_circuit_det` (where input wires cost zero gates). -/
@[expose] def HasCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (s : ℕ) : Prop :=
  ∃ c : Circuit (arithSignature K) n 1, c.polynomial 0 = p ∧ c.size ≤ s

/-! ### Closure combinators for `HasCircuit` -/

section Combinators

variable {K : Type u} [CommSemiring K]

/-- Enlarging the gate budget preserves `HasCircuit`. -/
theorem HasCircuit.mono {n s t : ℕ} {p : MvPolynomial (Fin n) K} (h : HasCircuit p s)
    (hst : s ≤ t) : HasCircuit p t :=
  let ⟨c, hc, hs⟩ := h
  ⟨c, hc, hs.trans hst⟩

/-- An input variable requires zero gates. -/
theorem HasCircuit.X {n : ℕ} (i : Fin n) :
    HasCircuit (MvPolynomial.X i : MvPolynomial (Fin n) K) 0 :=
  ⟨Circuit.wiring (arithSignature K) fun _ => i, rfl, le_rfl⟩

/-- A scalar constant requires one constant gate. -/
theorem HasCircuit.C {n : ℕ} (a : K) :
    HasCircuit (MvPolynomial.C a : MvPolynomial (Fin n) K) 1 := by
  refine ⟨Circuit.oneGate (σ := arithSignature K) (.const a) Fin.elim0, ?_, le_rfl⟩
  simp [Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith]

/-- Adding two circuits costs their sizes plus one addition gate. -/
theorem HasCircuit.add {n s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
    (h₁ : HasCircuit p₁ s₁) (h₂ : HasCircuit p₂ s₂) :
    HasCircuit (p₁ + p₂) (s₁ + s₂ + 1) := by
  obtain ⟨c₁, rfl, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hs₂⟩ := h₂
  refine ⟨(Circuit.oneGate (σ := arithSignature K) .add id).comp (Circuit.pi ![c₁, c₂]),
    by simp [Circuit.polynomial, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      arithInterpretationWith], ?_⟩
  simp only [Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Multiplying two circuits costs their sizes plus one multiplication gate. -/
theorem HasCircuit.mul {n s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
    (h₁ : HasCircuit p₁ s₁) (h₂ : HasCircuit p₂ s₂) :
    HasCircuit (p₁ * p₂) (s₁ + s₂ + 1) := by
  obtain ⟨c₁, rfl, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hs₂⟩ := h₂
  refine ⟨(Circuit.oneGate (σ := arithSignature K) .mul id).comp (Circuit.pi ![c₁, c₂]),
    by simp [Circuit.polynomial, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      arithInterpretationWith], ?_⟩
  simp only [Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Substituting `M` polynomials of circuit size at most `b` into a circuit of size `s` yields a
circuit of size at most `s + M * b`. -/
theorem HasCircuit.aeval {M N s b : ℕ} {p : MvPolynomial (Fin M) K}
    (hp : HasCircuit p s) (sub : Fin M → MvPolynomial (Fin N) K)
    (hsub : ∀ i : Fin M, HasCircuit (sub i) b) :
    HasCircuit (MvPolynomial.aeval sub p) (s + M * b) := by
  obtain ⟨c, rfl, hc_size⟩ := hp
  choose cs hcs_poly hcs_size using hsub
  refine ⟨c.comp (Circuit.pi cs), ?_, ?_⟩
  · have hfn : (fun j : Fin M => (cs j).eval (arithInterpretationWith K MvPolynomial.C)
        MvPolynomial.X 0) = sub := funext hcs_poly
    simpa [Circuit.polynomial, Circuit.eval_comp, Circuit.eval_pi, hfn] using
      (c.aeval_polynomial_mvPolynomial sub 0).symm
  · simp only [Circuit.size_comp, Circuit.size_pi]
    have : ∑ i : Fin M, (cs i).size ≤ M * b := by
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hcs_size i
    omega

/-- Renaming variables rewires inputs at zero gate cost. -/
theorem HasCircuit.rename {M N s : ℕ} {p : MvPolynomial (Fin M) K}
    (f : Fin M → Fin N) (hp : HasCircuit p s) :
    HasCircuit (MvPolynomial.rename f p) s := by
  rw [rename_eq_aeval]
  simpa only [Nat.mul_zero, Nat.add_zero] using hp.aeval (MvPolynomial.X ∘ f) fun i => .X (f i)

private theorem hasCircuit_monomial {n : ℕ} (c : K) :
    ∀ (k : ℕ) (μ : Fin n →₀ ℕ), μ.degree = k → HasCircuit (monomial μ c) (k + 1)
  | 0, μ, hμ => by
    rw [(Finsupp.degree_eq_zero_iff μ).1 hμ, monomial_zero']
    exact HasCircuit.C c
  | k + 1, μ, hμ => by
    obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 :=
      (Finsupp.ne_iff (f := μ) (g := 0)).mp fun h =>
        Nat.succ_ne_zero k (hμ.symm.trans (h.symm ▸ map_zero Finsupp.degree))
    obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + Finsupp.single i 1 :=
      ⟨μ - Finsupp.single i 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    rw [map_add, Finsupp.degree_single] at hμ
    rw [monomial_add_single, pow_one]
    exact ((hasCircuit_monomial c k μ' (by omega)).mul (HasCircuit.X i)).mono (by omega)

private theorem hasCircuit_finset_sum {ι : Type*} {n b : ℕ} (t : Finset ι) (ht : t.Nonempty)
    (f : ι → MvPolynomial (Fin n) K) (h : ∀ i ∈ t, HasCircuit (f i) b) :
    HasCircuit (∑ i ∈ t, f i) (#t * (b + 1)) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [sum_singleton, card_singleton, one_mul] using
      (h i (mem_singleton_self i)).mono (Nat.le_succ b)
  | cons i t hi ht ih =>
    rw [sum_cons, card_cons]
    exact ((h i (mem_cons_self i t)).add (ih fun j hj => h j (mem_cons_of_mem hj))).mono
      (by ring_nf; omega)

/-- A sparse polynomial with at most `M ≥ 1` monomials and total degree at most `t` has an
arithmetic circuit with at most `M * (t + 2)` gates. -/
theorem HasCircuit.ofSparse {n M t : ℕ} (q : MvPolynomial (Fin n) K)
    (hM : #q.support ≤ M) (ht : q.totalDegree ≤ t) (hM1 : 1 ≤ M) :
    HasCircuit q (M * (t + 2)) := by
  classical
  rcases q.support.eq_empty_or_nonempty with h0 | hne
  · rw [support_eq_empty.1 h0, ← C_0]
    exact (HasCircuit.C 0).mono (by nlinarith)
  · conv_lhs => rw [q.as_sum]
    refine (hasCircuit_finset_sum q.support hne _ fun μ hμ =>
      (hasCircuit_monomial (q.coeff μ) μ.degree μ rfl).mono
        (Nat.add_le_add_right ((le_totalDegree hμ).trans ht) 1)).mono
      (Nat.mul_le_mul_right (t + 2) hM)

private theorem hasCircuit_smul {n s : ℕ} (a : K) {p : MvPolynomial (Fin n) K}
    (hp : HasCircuit p s) : HasCircuit (a • p) (s + 2) := by
  rw [smul_eq_C_mul]
  exact ((HasCircuit.C a).mul hp).mono (by omega)

private theorem hasCircuit_pow {n b : ℕ} {p : MvPolynomial (Fin n) K} (hp : HasCircuit p b) :
    ∀ e : ℕ, HasCircuit (p ^ e) (1 + e * (b + 1))
  | 0 => by simpa only [pow_zero, Nat.zero_mul, add_zero, C_1] using HasCircuit.C (n := n) (1 : K)
  | e + 1 => by
    rw [pow_succ]
    exact ((hasCircuit_pow hp e).mul hp).mono (by ring_nf; omega)

private theorem hasCircuit_sum_smul {n b : ℕ} (coef : ℕ → K)
    (p : ℕ → MvPolynomial (Fin n) K) :
    ∀ r : ℕ, (∀ j ∈ range r, HasCircuit (p j) b) →
      HasCircuit (∑ j ∈ range r, coef j • p j) (1 + r * (b + 3))
  | 0, _ => by
    simpa only [range_zero, sum_empty, Nat.zero_mul, add_zero, C_0] using
      HasCircuit.C (n := n) (0 : K)
  | r + 1, h => by
    rw [sum_range_succ]
    exact ((hasCircuit_sum_smul coef p r fun j hj =>
        h j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self r)))).add
      (hasCircuit_smul (coef r) (h r (mem_range.mpr (Nat.lt_succ_self r))))).mono
      (by ring_nf; omega)

/-- Shifting all variables by a constant vector `a : Fin n → K` costs at most `2 * n` gates. -/
theorem HasCircuit.shift {n s : ℕ} (a : Fin n → K) {p : MvPolynomial (Fin n) K}
    (hp : HasCircuit p s) : HasCircuit (MvPolynomial.shift a p) (s + 2 * n) := by
  simpa only [MvPolynomial.shift, Nat.mul_comm n 2] using
    hp.aeval _ fun i => ((HasCircuit.X i).add (HasCircuit.C (a i))).mono (le_refl 2)

end Combinators

section RingCombinators

variable {K : Type u} [CommRing K]

private theorem hasCircuit_sub {n s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
    (h₁ : HasCircuit p₁ s₁) (h₂ : HasCircuit p₂ s₂) :
    HasCircuit (p₁ - p₂) (s₁ + s₂ + 3) := by
  rw [sub_eq_add_neg, ← neg_one_smul K]
  exact (h₁.add (hasCircuit_smul (-1) h₂)).mono (by omega)

end RingCombinators

/-! ### Output-level Lagrange interpolation in characteristic zero -/

section Interpolation

variable {K : Type u} [Field K] [CharZero K]

private theorem hasCircuit_coeff_lastVariableEquiv {m s r : ℕ}
    {p : MvPolynomial (Fin (m + 1)) K} (hp : HasCircuit p s)
    (hr : (lastVariableEquiv K m p).natDegree ≤ r) (i : ℕ) :
    HasCircuit ((lastVariableEquiv K m p).coeff i) (1 + (r + 1) * (s + m + 4)) ∧
      ((lastVariableEquiv K m p).coeff i).totalDegree ≤ p.totalDegree := by
  have hlag := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
    (v := fun j : ℕ => (j : K)) (s := range (r + 1)) Nat.cast_injective.injOn
    (by rw [card_range]; exact Nat.lt_succ_of_le hr) i
  simp only [algebraMap_eq, eval_lastVariableEquiv] at hlag
  rw [hlag]
  refine ⟨hasCircuit_sum_smul _ _ (r + 1) fun j _ => ?_, ?_⟩
  · refine (hp.aeval _ (Fin.lastCases (motive := fun u => HasCircuit _ 1)
      (by simpa using HasCircuit.C (j : K))
      (fun v => by simpa using (HasCircuit.X v).mono (Nat.zero_le 1)))).mono (by omega)
  · total_degree
    exact Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
      (Fin.lastCases (by simp only [Fin.lastCases_last, totalDegree_C, Nat.zero_le])
        (fun _ => by simp only [Fin.lastCases_castSucc]; exact (totalDegree_X _).le)) p

private theorem hasCircuit_truncateTotalDegree {m s r : ℕ} {p : MvPolynomial (Fin m) K}
    (hp : HasCircuit p s) (hr : p.totalDegree ≤ r) (d : ℕ) :
    HasCircuit (truncateTotalDegree d p) (1 + (r + 1) * (s + 2 * m + 3)) := by
  rw [← sum_homogeneousComponent_eq_truncateTotalDegree,
    sum_homogeneousComponent_eq_sum_lagrange_scale hr]
  refine hasCircuit_sum_smul _ _ (r + 1) fun j _ => ?_
  simpa only [Nat.mul_comm m 2] using
    hp.aeval (fun i => MvPolynomial.C (j : K) * MvPolynomial.X i)
      fun i => ((HasCircuit.C (j : K)).mul (HasCircuit.X i)).mono (le_refl 2)

private theorem hasCircuit_derivLast {m s D : ℕ} {Q : MvPolynomial (Fin (m + 1)) K}
    (hQ : HasCircuit Q s) (hdeg : Q.totalDegree ≤ D) (j : ℕ) :
    ∃ q_der : MvPolynomial (Fin (m + 1)) K,
      lastVariableEquiv K m q_der = Polynomial.derivative^[j] (lastVariableEquiv K m Q) ∧
      q_der.totalDegree ≤ D ∧
      HasCircuit q_der (1 + (D + 1) * (s + 2 * m + 6) + 2) := by
  let addSub : Fin (m + 1) → MvPolynomial (Fin (m + 2)) K :=
    Fin.lastCases (MvPolynomial.X (Fin.last m).castSucc + MvPolynomial.X (Fin.last (m + 1)))
      fun k => MvPolynomial.X k.castSucc.castSucc
  let q_add : MvPolynomial (Fin (m + 2)) K := MvPolynomial.aeval addSub Q
  have hq_add_circ : HasCircuit q_add (s + (m + 1)) := by
    simpa only [q_add, Nat.mul_one] using hQ.aeval addSub
      (Fin.lastCases (motive := fun u => HasCircuit (addSub u) 1)
        (by simpa [addSub] using ((HasCircuit.X (Fin.last m).castSucc).add
          (HasCircuit.X (Fin.last (m + 1)))).mono (le_refl 1))
        (fun k => by simpa [addSub] using (HasCircuit.X k.castSucc.castSucc).mono (Nat.zero_le 1)))
  have hq_add_deg : q_add.totalDegree ≤ D :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
      (Fin.lastCases (by simp only [addSub, Fin.lastCases_last]; total_degree)
        (fun _ => by simp only [addSub, Fin.lastCases_castSucc]; exact (totalDegree_X _).le))
      Q).trans hdeg
  obtain ⟨hc_circ, hc_deg⟩ := hasCircuit_coeff_lastVariableEquiv (r := D) hq_add_circ
    (by rw [natDegree_lastVariableEquiv]; exact (degreeOf_le_totalDegree _ _).trans hq_add_deg) j
  refine ⟨(j.factorial : K) • (lastVariableEquiv K (m + 1) q_add).coeff j,
    lastVariableEquiv_factorial_smul_coeff_of_addLast Fin.lastCases_last
      (fun k => Fin.lastCases_castSucc k) j Q,
    (totalDegree_smul_le _ _).trans (hc_deg.trans hq_add_deg),
    (hasCircuit_smul (j.factorial : K) hc_circ).mono (le_of_eq (by ring))⟩

end Interpolation

/-! ### Root compilation on `m ≤ s + 1` active variables -/

private abbrev sG0 (m s D : ℕ) : ℕ := (1 + (D + 1) * (s + 2 * m + 6) + 2 + 2 * (m + 1)) + 5
private abbrev rDeg (D : ℕ) : ℕ := 2 * (D + 1) ^ 2
private abbrev sPow (m s D : ℕ) : ℕ := 1 + 2 * (D + 1) * (sG0 m s D + 1)
private abbrev sCoeff (m s D : ℕ) : ℕ := 1 + (rDeg D + 1) * (sPow m s D + m + 4)
private abbrev sSum (m s D : ℕ) : ℕ := 1 + 2 * (D + 1) * (sCoeff m s D + 3)
private abbrev sTrunc (m s D : ℕ) : ℕ := 1 + (rDeg D + 1) * (sSum m s D + 2 * m + 3)
private abbrev sFinal (m s D : ℕ) : ℕ := (1 + sTrunc m s D + 1) + 2 * m

private theorem root_budget_le {m s D B : ℕ} (hm : m ≤ s + 1) (hB : s + D + 2 = B) :
    sFinal m s D ≤ B ^ 18 := by
  have hB2 : 2 ≤ B := by omega
  have hBpow (e : ℕ) : 1 ≤ B ^ e := Nat.one_le_pow e B (by omega)
  have hsg0 : sG0 m s D ≤ 8 * B ^ 2 := by nlinarith
  have hspow : sPow m s D ≤ 19 * B ^ 3 := by nlinarith [hBpow 2]
  have hrdeg : rDeg D + 1 ≤ 3 * B ^ 2 := by nlinarith
  have hscoeff : sCoeff m s D ≤ 67 * B ^ 5 := by
    nlinarith [Nat.mul_le_mul hrdeg (show sPow m s D + m + 4 ≤ 22 * B ^ 3 by nlinarith [hBpow 2]),
      hBpow 5]
  have hsS : sSum m s D ≤ 141 * B ^ 6 := by
    nlinarith [Nat.mul_le_mul (show 2 * (D + 1) ≤ 2 * B by omega)
      (show sCoeff m s D + 3 ≤ 70 * B ^ 5 by nlinarith [hBpow 5]), hBpow 6]
  have hstrunc : sTrunc m s D ≤ 433 * B ^ 8 := by
    nlinarith [Nat.mul_le_mul hrdeg
        (show sSum m s D + 2 * m + 3 ≤ 144 * B ^ 6 by nlinarith [hBpow 5]),
      hBpow 8]
  exact (show sFinal m s D ≤ 435 * B ^ 8 by nlinarith [hBpow 7]).trans
    ((Nat.mul_le_mul_right _
        ((by decide : 435 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left hB2 10))).trans_eq
      (pow_add B 10 8).symm)

private theorem hasCircuit_lagrange_sum {K : Type u} [Field K] [CharZero K] {m s D : ℕ}
    {g₀ : MvPolynomial (Fin (m + 1)) K} (hg₀_deg : g₀.totalDegree ≤ D + 1)
    (hg₀_circ : HasCircuit g₀ (sG0 m s D)) :
    let S_poly := ∑ n ∈ range (2 * (D + 1)),
      ((n : K) + 1)⁻¹ • (lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n
    HasCircuit S_poly (sSum m s D) ∧ S_poly.totalDegree ≤ rDeg D := by
  have hcoeff_each : ∀ n ∈ range (2 * (D + 1)),
      HasCircuit ((lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n) (sCoeff m s D) ∧
        ((lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n).totalDegree ≤ rDeg D := fun n hn => by
    have hn_le : n + 1 ≤ 2 * (D + 1) := mem_range.mp hn
    have hpow_deg : (g₀ ^ (n + 1)).totalDegree ≤ rDeg D := by
      total_degree
      exact (Nat.mul_le_mul_right (D + 1) hn_le).trans_eq (by ring)
    obtain ⟨hc, hd⟩ := hasCircuit_coeff_lastVariableEquiv (r := rDeg D)
      ((hasCircuit_pow hg₀_circ (n + 1)).mono
        (Nat.add_le_add_left (Nat.mul_le_mul_right (sG0 m s D + 1) hn_le) 1))
      (by rw [natDegree_lastVariableEquiv]; exact (degreeOf_le_totalDegree _ _).trans hpow_deg) n
    exact ⟨hc, hd.trans hpow_deg⟩
  exact ⟨hasCircuit_sum_smul _ _ (2 * (D + 1)) fun n hn => (hcoeff_each n hn).1, by total_degree⟩

private theorem exists_hasCircuit_of_root_small {K : Type u} [Field K] [CharZero K]
    {m s D : ℕ} (hm : m ≤ s + 1) {Q : MvPolynomial (Fin (m + 1)) K} {g : MvPolynomial (Fin m) K}
    (hQ0 : Q ≠ 0) (hQc : HasCircuit Q s) (hQd : Q.totalDegree ≤ D) (hgd : g.totalDegree ≤ D)
    (hroot : aeval (Fin.lastCases g MvPolynomial.X) Q = 0) :
    HasCircuit g ((s + D + 2) ^ 18) := by
  classical
  obtain ⟨j, x₀, -, hshift_eq⟩ := exists_shift_eq_truncate_sum_of_aeval_lastCases hQ0 hroot
  set α : K := eval x₀ g
  set Q_tay : Polynomial (MvPolynomial (Fin m) K) :=
    Polynomial.taylor (MvPolynomial.C α)
      ((Polynomial.derivative^[j] (lastVariableEquiv K m Q)).map (shift x₀ : _ →ₐ[K] _).toRingHom)
  set c_der : K := constantCoeff (Q_tay.coeff 1)
  obtain ⟨q_der, hq_der_eq, hq_der_deg, hq_der_circ⟩ := hasCircuit_derivLast hQc hQd j
  let q_shift : MvPolynomial (Fin (m + 1)) K := shift (Fin.lastCases α x₀) q_der
  have hq_shift_deg : q_shift.totalDegree ≤ D := (totalDegree_shift_le _ q_der).trans hq_der_deg
  let g₀ : MvPolynomial (Fin (m + 1)) K := MvPolynomial.X (Fin.last m) - c_der⁻¹ • q_shift
  have hg₀_eq : lastVariableEquiv K m g₀ =
      Polynomial.X - Polynomial.C (MvPolynomial.C c_der⁻¹) * Q_tay := by
    simp only [g₀, q_shift, smul_eq_C_mul, map_sub, map_mul, lastVariableEquiv_X_last,
      lastVariableEquiv_C, lastVariableEquiv_shift, hq_der_eq]
    rfl
  have hg₀_deg : g₀.totalDegree ≤ D + 1 := by total_degree
  obtain ⟨hS_circ, hS_deg⟩ := hasCircuit_lagrange_sum (s := s) hg₀_deg
    ((hasCircuit_sub (HasCircuit.X (Fin.last m))
      (hasCircuit_smul c_der⁻¹ (hq_der_circ.shift _))).mono (by
        dsimp only [sG0]
        omega))
  rw [show g = shift (fun i => -x₀ i) (MvPolynomial.C α + truncateTotalDegree D
      (∑ n ∈ range (2 * (D + 1)),
        ((n : K) + 1)⁻¹ • (lastVariableEquiv K m (g₀ ^ (n + 1))).coeff n)) by
    rw [← shift_neg_shift x₀ g, hshift_eq D hgd]
    congr 3
    exact sum_congr rfl fun n _ => by rw [map_pow, hg₀_eq]]
  exact (((HasCircuit.C α).add (hasCircuit_truncateTotalDegree hS_circ hS_deg D)).shift _).mono
    (root_budget_le hm rfl)

/-! ### Active-prefix variable reduction and main theorem -/

private theorem root_eq_rename_active {K : Type u} [Field K] {k m : ℕ}
    (S_act : Finset (Fin k)) (iso : Fin m ≃ S_act)
    {Q_small : MvPolynomial (Fin (m + 1)) K} (hQ_ne : Q_small ≠ 0)
    {g : MvPolynomial (Fin k) K}
    (hroot : MvPolynomial.aeval (Fin.lastCases g MvPolynomial.X)
      (MvPolynomial.rename
        (Fin.lastCases (Fin.last k) fun j : Fin m => (iso j).val.castSucc) Q_small) = 0) :
    let emb : Fin m → Fin k := fun j => (iso j).val
    let proj : Fin k → MvPolynomial (Fin m) K := fun i =>
      if hi : i ∈ S_act then MvPolynomial.X (iso.symm ⟨i, hi⟩) else 0
    g = MvPolynomial.rename emb (MvPolynomial.aeval proj g) ∧
      MvPolynomial.aeval (Fin.lastCases (MvPolynomial.aeval proj g) MvPolynomial.X)
        Q_small = 0 := by
  classical
  intro emb proj
  have hproj_emb (j : Fin m) : proj (emb j) = MvPolynomial.X j := by
    simp [proj, emb, (iso j).property]
  set P : Polynomial (MvPolynomial (Fin k) K) :=
    (lastVariableEquiv K m Q_small).map (MvPolynomial.rename emb : _ →ₐ[K] _).toRingHom
  have hP_ne : P ≠ 0 := fun h => hQ_ne <| (map_eq_zero_iff (lastVariableEquiv K m)
      (lastVariableEquiv K m).injective).mp <| by
    have hmap := congrArg (Polynomial.map (MvPolynomial.aeval proj : _ →ₐ[K] _).toRingHom) h
    have hcomp : (MvPolynomial.aeval proj : _ →ₐ[K] _).toRingHom.comp
        (MvPolynomial.rename emb : _ →ₐ[K] _).toRingHom = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun _ => by simp) (fun j => by simp [hproj_emb])
    rwa [Polynomial.map_zero, Polynomial.map_map, hcomp, Polynomial.map_id] at hmap
  have hroot_small :
      MvPolynomial.aeval (Fin.lastCases (MvPolynomial.aeval proj g) MvPolynomial.X)
        Q_small = 0 := by
    have h0 := congrArg (MvPolynomial.aeval proj) hroot
    rw [map_zero, aeval_rename, comp_aeval_apply] at h0
    exact (congrArg (fun f => MvPolynomial.aeval f Q_small) (funext
      (Fin.lastCases (by simp) fun j => by simp [← hproj_emb, emb]))).trans h0
  let φ : MvPolynomial (Fin k) K →ₐ[K] Polynomial (MvPolynomial (Fin k) K) :=
    MvPolynomial.aeval fun i =>
      if i ∈ S_act then Polynomial.C (MvPolynomial.X i)
      else Polynomial.C (MvPolynomial.X i) * Polynomial.X
  have hcomp_zero : P.comp (φ g) = 0 := by
    rw [Polynomial.comp, Polynomial.eval₂_map]
    have hhom :
        (Polynomial.eval₂RingHom (Polynomial.C.comp (MvPolynomial.rename emb).toRingHom) (φ g)).comp
          (lastVariableEquiv K m).toAlgHom.toRingHom =
        φ.toRingHom.comp ((MvPolynomial.aeval (Fin.lastCases g MvPolynomial.X)).toRingHom.comp
          (MvPolynomial.rename (Fin.lastCases (Fin.last k)
            fun j : Fin m => (iso j).val.castSucc)).toRingHom) :=
      MvPolynomial.ringHom_ext (fun r => by simp [lastVariableEquiv_C])
        (Fin.lastCases (by simp [lastVariableEquiv_X_last]) fun j => by
          simp [lastVariableEquiv_X_castSucc, φ, emb, (iso j).property])
    simpa [hroot] using RingHom.congr_fun hhom Q_small
  have hφg_deg0 : (φ g).natDegree = 0 := by
    have hmul : P.natDegree * (φ g).natDegree = 0 := by
      rw [← Polynomial.natDegree_comp, hcomp_zero, Polynomial.natDegree_zero]
    refine (Nat.mul_eq_zero.mp hmul).resolve_left fun h0 => hP_ne ?_
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    exact hC.trans (by rw [← Polynomial.C_comp (p := φ g), ← hC, hcomp_zero])
  have hev (a : MvPolynomial (Fin k) K) (f : Fin k → MvPolynomial (Fin k) K)
      (hf : ∀ i, (φ (MvPolynomial.X i)).eval a = f i) :
      (φ g).eval a = MvPolynomial.aeval f g :=
    RingHom.congr_fun (show (Polynomial.evalRingHom a).comp φ.toRingHom =
        (MvPolynomial.aeval f : _ →ₐ[K] _).toRingHom from
      MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simpa using hf i)) g
  refine ⟨?_, hroot_small⟩
  calc g = (φ g).eval 1 := ((hev 1 MvPolynomial.X fun i => by
          by_cases hi : i ∈ S_act <;> simp [φ, hi]).trans (aeval_X_left_apply g)).symm
    _ = (φ g).eval 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hφg_deg0, Polynomial.eval_C, Polynomial.eval_C]
    _ = MvPolynomial.rename emb (MvPolynomial.aeval proj g) := by
          rw [hev 0 (fun i => MvPolynomial.rename emb (proj i)) fun i => by
            by_cases hi : i ∈ S_act <;> simp [φ, proj, emb, hi], rename_eq_aeval, comp_aeval_apply]

private theorem exists_active_circuit_restriction {K : Type u} [Field K] {k s D : ℕ}
    {Q : MvPolynomial (Fin (k + 1)) K} (hQc : HasCircuit Q s) (hQd : Q.totalDegree ≤ D) :
    ∃ (S_act : Finset (Fin k)) (m : ℕ) (iso : Fin m ≃ S_act)
      (Q_small : MvPolynomial (Fin (m + 1)) K),
      m ≤ s + 1 ∧ HasCircuit Q_small s ∧ Q_small.totalDegree ≤ D ∧
      MvPolynomial.rename
        (Fin.lastCases (Fin.last k) fun j : Fin m => (iso j).val.castSucc) Q_small = Q := by
  classical
  obtain ⟨c, hc_poly, hc_size⟩ := hQc
  let S_act : Finset (Fin k) := univ.filter (fun i : Fin k => i.castSucc ∈ c.inputSupport)
  let m : ℕ := S_act.card
  have hm_le : m ≤ s + 1 :=
    (card_le_card_of_injOn Fin.castSucc (fun i hi => (mem_filter.mp hi).2)
      (Fin.castSucc_injective k).injOn).trans (by
        have := c.card_inputSupport_le_size c.fanInAtMost_two_arith
        omega)
  let iso : Fin m ≃ S_act := (S_act.orderIsoOfFin rfl).toEquiv
  let liftEmb : Fin (m + 1) → Fin (k + 1) :=
    Fin.lastCases (Fin.last k) fun j => (iso j).val.castSucc
  let wireMap : Fin (k + 1) → Fin (m + 1) :=
    Fin.lastCases (Fin.last m) fun i =>
      if hi : i ∈ S_act then (iso.symm ⟨i, hi⟩).castSucc else Fin.last m
  let c_small := c.comp (Circuit.wiring (arithSignature K) wireMap)
  let Q_small := c_small.polynomial 0
  have hrename_Q : MvPolynomial.rename liftEmb Q_small = Q := by
    rw [rename_eq_aeval, c_small.aeval_polynomial_mvPolynomial]
    simp only [c_small, Circuit.eval_comp, Circuit.eval_wiring]
    exact (congrFun (c.dependsOn_eval (arithInterpretationWith K MvPolynomial.C)
      (Fin.lastCases (fun _ => by simp [wireMap, liftEmb]) fun i hv => by
        simp [wireMap, liftEmb, show i ∈ S_act from mem_filter.mpr ⟨mem_univ i, hv⟩])) 0).trans
      hc_poly
  have hdeg_le : Q_small.totalDegree ≤ D := by
    have hretr : MvPolynomial.rename wireMap Q = Q_small := by
      rw [← hrename_Q, rename_rename, show wireMap ∘ liftEmb = id from funext
        (Fin.lastCases (by simp [wireMap, liftEmb]) fun j => by
          simp [wireMap, liftEmb, (iso j).property]), rename_id, AlgHom.id_apply]
    exact hretr ▸ (totalDegree_rename_le wireMap Q).trans hQd
  exact ⟨S_act, m, iso, Q_small, hm_le,
    ⟨c_small, rfl, by
      simp only [c_small, Circuit.size_comp, Circuit.size_wiring]
      omega⟩,
    hdeg_le, hrename_Q⟩

/-- **Arithmetic circuits for polynomial roots in characteristic zero**
(polynomial-root case of [Kaltofen1989; Burgisser2000]; explicit variable-free bound original).
Over a field `K` of characteristic zero, if a nonzero polynomial `Q : MvPolynomial (Fin (k + 1)) K`
of total degree at most `D` has an arithmetic circuit of size at most `s`, and
`g : MvPolynomial (Fin k) K` satisfies `aeval (Fin.lastCases g X) Q = 0`, then `g` has an
arithmetic circuit of size at most `(s + D + 2) ^ 18`, independently of `k`. -/
theorem exists_circuit_of_root {K : Type u} [Field K] [CharZero K] {k s D : ℕ}
    {Q : MvPolynomial (Fin (k + 1)) K} (hQ0 : Q ≠ 0) (hQc : HasCircuit Q s)
    (hQd : Q.totalDegree ≤ D) {g : MvPolynomial (Fin k) K}
    (hroot : MvPolynomial.aeval (Fin.lastCases g MvPolynomial.X) Q = 0) :
    HasCircuit g ((s + D + 2) ^ 18) := by
  classical
  have hgd : g.totalDegree ≤ D := (totalDegree_root_le hQ0 hroot).trans hQd
  obtain ⟨S_act, m, iso, Q_small, hm_le, hQc_small, hQ_small_deg, hrename_Q⟩ :=
    exists_active_circuit_restriction hQc hQd
  have hQ_small_ne : Q_small ≠ 0 := fun h0 => hQ0 (by rw [← hrename_Q, h0, map_zero])
  obtain ⟨hg_eq, hroot_small⟩ :=
    root_eq_rename_active S_act iso hQ_small_ne (hrename_Q.symm ▸ hroot)
  let g_small : MvPolynomial (Fin m) K :=
    MvPolynomial.aeval (fun i => if hi : i ∈ S_act then MvPolynomial.X (iso.symm ⟨i, hi⟩) else 0) g
  have hg_small_deg : g_small.totalDegree ≤ D := by total_degree
  rw [hg_eq]
  exact (exists_hasCircuit_of_root_small hm_le hQ_small_ne hQc_small hQ_small_deg hg_small_deg
    hroot_small).rename fun j => (iso j).val

end Cslib.Circuits.Arithmetic
