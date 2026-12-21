/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
public import CslibFrontier.Foundations.Data.Code.SelfCorrection
public import Mathlib.Algebra.Polynomial.HasseDeriv
import CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation

/-!
# Characteristic-Free Hasse-Jet Guruswami–Sudan Reed–Muller Local List Decoding

AI-agent assisted formalization; NOT human peer review.

Multiplicity-`1` Sudan local list decoding (`Cslib.Code.lineListDecode`,
`Cslib.Code.exists_advice_stvBoost_to_lipton`) requires `2 * d * q < (D + 1) * (D + 2)` and
`D < q`, failing whenever rate `d / q ≥ 1 / 2` and stalling at radius `√(2 * d / q)`. Combining
`Cslib.Code.guruswamiSudan` [GuruswamiSudan1999] with univariate order-`u` Hasse jets
(`Polynomial.hasseDeriv`) bounds colliding scalars on any good line by `(D / d) * (d / u)` over
fields of **every** characteristic (including characteristic `2`).

**Scope & rate-boundary notes:**
- The non-uniform oracle receives an advice point `z : Fin N → F` together with the order-`u`
  directional Hasse-jet map of an explicit representing polynomial `M : MvPolynomial (Fin N) F`
  (encodable from `Nat.choose (N + u - 1) (u - 1)` multivariate Hasse derivatives at `z`),
  rather than the scalar
  `u = 1` point advice `p(z)` of [SudanTrevisanVadhan2001, Theorem 30].
- `exists_advice_card_gsHasseJetLineDecode_ne_le` operates up to the Johnson radius across **all**
  degrees `1 ≤ d` (including high rates `1 / 2 ≤ d / q < 1`), yielding small constant error.
- `exists_advice_gsHasseJetBoost_to_lipton` composes this line decoder with Lipton's worst-case
  `lagrangeDecode` [Lipton1991]; because `0 ≤ D / (mult * q) < α ≤ 1` forces the Chebyshev term
  `α / (q * (α - r₀) ^ 2) ≥ 1 / q`, its error hypothesis `≤ 1 / (3 * (d + 1))` restricts Lipton
  boosting strictly to the low-rate regime `3 * (d + 1) ≤ q` (`d / q < 1 / 3`).

## Main definitions & results

* `Cslib.Code.hasseJet`: characteristic-free order-`u` univariate Hasse-jet evaluation tuple.
* `Cslib.Code.gsHasseJetLineDecode`: Guruswami–Sudan + Hasse-jet Reed–Muller local list decoder.
* `Cslib.Code.card_filter_hasseJet_eq_le_div`: distinct degree-`≤ d` polynomials share an order-`u`
  Hasse jet at most `d / u` points over any field.
* `Cslib.Code.exists_advice_card_gsHasseJetLineDecode_ne_le`: all-rate Johnson-radius Reed–Muller
  local list decoding with explicit polynomial representative `M` and order-`u` Hasse-jet advice.
* `Cslib.Code.exists_advice_gsHasseJetBoost_to_lipton`: low-rate (`d / q < 1 / 3`) Johnson-radius
  boosting composed with Lipton worst-case self-correction.
-/

public section

namespace Cslib.Code

open Finset Polynomial Cslib.LinearAlgebra

/-- Order-`u` univariate Hasse-jet tuple `(P^{[0]}(c), …, P^{[u-1]}(c))` at scalar `c : F`
(characteristic-free). -/
@[expose] noncomputable def hasseJet {F : Type*} [CommSemiring F] (u : ℕ) (c : F)
    (P : Polynomial F) : Fin u → F :=
  fun r => (P.hasseDeriv r.val).eval c

private theorem X_sub_C_pow_dvd_sub_of_hasseJet_eq {R : Type*} [CommRing R] {u : ℕ} {c : R}
    {P Q : R[X]} (h : hasseJet u c P = hasseJet u c Q) :
    (X - C c) ^ u ∣ P - Q :=
  X_sub_C_pow_dvd_iff_taylor_coeff.2 fun j hj => by
    simp only [map_sub, coeff_sub, taylor_coeff]
    exact sub_eq_zero.2 (congrFun h ⟨j, hj⟩)

/-- Root-multiplicity disambiguation bound across **all** characteristics: two distinct polynomials
`P ≠ Q` of `natDegree ≤ d` share the same order-`u` Hasse jet (`u ≥ 1`) at **at most `d / u`**
points `c : F`. -/
theorem card_filter_hasseJet_eq_le_div {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d u : ℕ} (hu : 1 ≤ u) {P Q : Polynomial F} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hne : P ≠ Q) :
    #{c : F | hasseJet u c P = hasseJet u c Q} ≤ d / u := by
  set S : Finset F := {c : F | hasseJet u c P = hasseJet u c Q}
  by_contra! hgt
  refine sub_ne_zero.2 hne <| eq_zero_of_forall_X_sub_C_pow_dvd (s := S) (t := id)
    (J := fun _ => u) (fun _ _ _ _ hab => (sub_ne_zero.2 hab).isUnit) ?_
    fun _ hc => X_sub_C_pow_dvd_sub_of_hasseJet_eq (mem_filter.1 hc).2
  rw [sum_const, smul_eq_mul]
  exact degree_le_natDegree.trans_lt <| by
    exact_mod_cast ((natDegree_sub_le P Q).trans (max_le hP hQ)).trans_lt
      ((Nat.div_lt_iff_lt_mul hu).1 hgt)

/-- **Guruswami–Sudan Hasse-jet multivariate Reed–Muller local list decoder** (breaking Sudan's
`2 * d < q` rate wall): decodes `t ↦ g (x + t • v)` via `guruswamiSudan` with multiplicity `mult`
and weighted degree `D`, filtering by the order-`u` Hasse jet along `v` at advice point
`z = x + c • v` (and reading `jet 0 ⟨0, _⟩` directly at `x = z`). -/
@[expose] noncomputable def gsHasseJetLineDecode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} (g : (Fin N → F) → F) (d mult D u : ℕ)
    (z : Fin N → F) (jet : (Fin N → F) → Fin u → F) (x : Fin N → F) : F :=
  if firstNonzero (z - x) = 0 then
    if hu : 0 < u then jet 0 ⟨0, hu⟩ else 0
  else
    let c := firstNonzero (z - x)
    let v := c⁻¹ • (z - x)
    ∑ Q ∈ {Q ∈ guruswamiSudan id (fun t : F => g (x + t • v)) mult (d + 1) D |
      hasseJet u c Q = jet v}, Q.eval 0

private noncomputable def rmLinePoly {F : Type*} [CommRing F] {N : ℕ}
    (M : MvPolynomial (Fin N) F) (x v : Fin N → F) : F[X] :=
  MvPolynomial.aeval (fun i => C (x i) + C (v i) * X) M

private theorem natDegree_rmLinePoly_le {F : Type*} [CommRing F] {N d : ℕ}
    {M : MvPolynomial (Fin N) F} (hM : M.totalDegree ≤ d) (x v : Fin N → F) :
    (rmLinePoly M x v).natDegree ≤ d := by
  classical
  rw [rmLinePoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun s hs => ?_⟩
  change (C (M.coeff s) * ∏ i, (C (x i) + C (v i) * X) ^ s i).natDegree ≤ d
  have hdeg1 (i : Fin N) : (C (x i) + C (v i) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin N, ((C (x i) + C (v i) * X) ^ s i).natDegree
      ≤ ∑ i : Fin N, s i := sum_le_sum
          (f := fun i => ((C (x i) + C (v i) * X) ^ s i).natDegree) fun i _ =>
          (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hdeg1 i))).trans (by omega)
    _ ≤ M.totalDegree :=
        (Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl).symm ▸ MvPolynomial.le_totalDegree hs
    _ ≤ d := hM

private theorem eval_rmLinePoly {F : Type*} [CommRing F] {N : ℕ}
    (M : MvPolynomial (Fin N) F) (x v : Fin N → F) (t : F) :
    (rmLinePoly M x v).eval t = MvPolynomial.eval (x + t • v) M := by
  have h := AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => by
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, coe_aeval_eq_eval, eval_add, eval_mul,
      eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring :
    (aeval t : F[X] →ₐ[F] F).comp (MvPolynomial.aeval fun i => C (x i) + C (v i) * X) =
      MvPolynomial.aeval (x + t • v)) M
  rwa [AlgHom.comp_apply, coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] at h

private theorem taylor_rmLinePoly {F : Type*} [CommRing F] {N : ℕ}
    (M : MvPolynomial (Fin N) F) (x v : Fin N → F) (c : F) :
    taylor c (rmLinePoly M x v) = rmLinePoly M (x + c • v) v :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => by
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      taylorAlgHom_apply, taylor_C, taylor_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring :
    (taylorAlgHom c : F[X] →ₐ[F] F[X]).comp (MvPolynomial.aeval fun i => C (x i) + C (v i) * X) =
      MvPolynomial.aeval (fun i => C ((x + c • v) i) + C (v i) * X)) M

private theorem hasseJet_rmLinePoly_eq {F : Type*} [CommRing F] {N : ℕ}
    (M : MvPolynomial (Fin N) F) (u : ℕ) (x v : Fin N → F) (c : F) :
    hasseJet u c (rmLinePoly M x v) =
      fun r => ((rmLinePoly M (x + c • v) v).hasseDeriv r.val).eval 0 :=
  funext fun r => by
    dsimp only [hasseJet]
    rw [← taylor_coeff, taylor_rmLinePoly, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul]

private theorem card_bad_jet_unit_dir_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N d mult D u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u)
    (hmon : Fintype.card F * d * mult * (mult + 1) < (D + 1) * (D + 2))
    {p : (Fin N → F) → F} (M : MvPolynomial (Fin N) F) (hM_deg : M.totalDegree ≤ d)
    (hM_eval : ∀ y, MvPolynomial.eval y M = p y) (g : (Fin N → F) → F)
    (x v : Fin N → F) (hv1 : firstNonzero v = 1)
    (hgood : D < mult * lineAgree {y | g y = p y} x v) :
    #{c : F | c ≠ 0 ∧ gsHasseJetLineDecode g d mult D u (x + c • v)
      (fun w r => ((rmLinePoly M (x + c • v) w).hasseDeriv r.val).eval 0) x ≠ p x} ≤
      (D / d) * (d / u) := by
  set P : F[X] := rmLinePoly M x v
  have hP_deg : P.natDegree ≤ d := natDegree_rmLinePoly_le hM_deg x v
  set gsList := guruswamiSudan id (fun t : F => g (x + t • v)) mult (d + 1) D
  have hP_mem : P ∈ gsList :=
    (mem_guruswamiSudan_iff_of_lt Function.injective_id (by omega)
      (by simpa only [Nat.add_sub_cancel] using hmon)).2
      ⟨degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP_deg), by
        convert hgood using 2
        exact congrArg card (filter_congr fun t _ => by
          simp only [id_eq, P, eval_rmLinePoly, hM_eval, mem_filter, mem_univ, true_and, eq_comm])⟩
  have hsub : ({c : F | c ≠ 0 ∧ gsHasseJetLineDecode g d mult D u (x + c • v)
      (fun w r => ((rmLinePoly M (x + c • v) w).hasseDeriv r.val).eval 0) x ≠ p x} : Finset F) ⊆
      (gsList.erase P).biUnion fun Q => {c : F | hasseJet u c Q = hasseJet u c P} := by
    intro c hc
    obtain ⟨hc0, hdec⟩ := (mem_filter.1 hc).2
    rw [gsHasseJetLineDecode, add_sub_cancel_left, firstNonzero_smul, hv1, mul_one,
      ite_eq_right hc0] at hdec
    dsimp only at hdec
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, ← hasseJet_rmLinePoly_eq M u x v c] at hdec
    by_contra hno
    simp only [mem_biUnion, mem_erase, mem_filter, mem_univ, true_and, not_exists, not_and] at hno
    have hsing : {Q ∈ gsList | hasseJet u c Q = hasseJet u c P} = {P} :=
      Finset.ext fun Q => by
        simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hQ, hj⟩ => by_contra fun hne => hno Q ⟨hne, hQ⟩ hj,
          fun h => by subst h; exact ⟨hP_mem, rfl⟩⟩
    rw [hsing, sum_singleton, eval_rmLinePoly, zero_smul, add_zero, hM_eval] at hdec
    exact hdec rfl
  calc _ ≤ ∑ Q ∈ gsList.erase P, #{c : F | hasseJet u c Q = hasseJet u c P} :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _Q ∈ gsList.erase P, (d / u) := sum_le_sum fun Q hQ => by
        obtain ⟨hQP, hQgs⟩ := mem_erase.1 hQ
        have hQ_deg : Q.natDegree ≤ d := by
          rcases eq_or_ne Q 0 with rfl | h0
          · exact Nat.zero_le d
          · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2
              (degree_lt_and_lt_mul_card_of_mem_guruswamiSudan hQgs).1)
        exact card_filter_hasseJet_eq_le_div hu hQ_deg hP_deg hQP
    _ ≤ #gsList * (d / u) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ card_erase_le
    _ ≤ (D / d) * (d / u) := Nat.mul_le_mul_right _ <| (Nat.le_div_iff_mul_le hd).2 <| by
        simpa only [Nat.add_sub_cancel] using
          card_guruswamiSudan_mul_le (α := id) (w := fun t : F => g (x + t • v))
            (m := mult) (k := d + 1) (D := D)

private def unitFirstDirs (N : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Finset (Fin N → F) :=
  univ.filter fun v => firstNonzero v = 1

private theorem card_unitFirstDirs_mul_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (N : ℕ) :
    #(unitFirstDirs N F) * (Fintype.card F - 1) = Fintype.card F ^ N - 1 := by
  have hbij : #(unitFirstDirs N F ×ˢ (univ.erase (0 : F))) =
      #((univ : Finset (Fin N → F)).erase 0) :=
    card_nbij' (fun vc => vc.2 • vc.1)
      (fun w => ((firstNonzero w)⁻¹ • w, firstNonzero w))
      (fun ⟨v, c⟩ hvc => by
        simp only [mem_coe, mem_product, unitFirstDirs, mem_filter, mem_univ, true_and,
          mem_erase, ne_eq, and_true] at hvc ⊢
        exact smul_ne_zero hvc.2 fun hv0 =>
          one_ne_zero (hvc.1.symm.trans (firstNonzero_eq_zero_iff.2 hv0)))
      (fun w hw => by
        simp only [mem_coe, mem_erase, mem_univ, and_true, mem_product, unitFirstDirs,
          mem_filter, true_and] at hw ⊢
        have hfn : firstNonzero w ≠ 0 := firstNonzero_eq_zero_iff.not.2 hw
        exact ⟨by rw [firstNonzero_smul, inv_mul_cancel₀ hfn], hfn⟩)
      (fun ⟨v, c⟩ hvc => by
        simp only [mem_coe, mem_product, unitFirstDirs, mem_filter, mem_univ, true_and,
          mem_erase, and_true] at hvc
        have hfn : firstNonzero (c • v) = c := by rw [firstNonzero_smul, hvc.1, mul_one]
        exact Prod.ext (by dsimp only; rw [hfn, smul_smul, inv_mul_cancel₀ hvc.2, one_smul]) hfn)
      (fun _ _ => firstNonzero_smul_inv_smul)
  rwa [card_product, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ,
    card_univ, Fintype.card_fun, Fintype.card_fin] at hbij

/-- **All-rate Johnson-radius Reed–Muller local list decoding (`1 ≤ d < q`)**
(combining `Cslib.Code.guruswamiSudan` [GuruswamiSudan1999] with characteristic-free Hasse jets
along random lines; cf. [SudanTrevisanVadhan2001] for scalar `u = 1` advice):
over **any** finite field `F` of size `q` (including characteristic `2`) and **any** degree
`1 ≤ d` (including high rates `1 / 2 ≤ d / q < 1` where Sudan multiplicity-`1` is impossible),
given an explicit representing polynomial `M` (`M.totalDegree ≤ d`), whenever
`q * d * mult * (mult + 1) < (D + 1) * (D + 2)` and mean line agreement
`μ = q * #{y | g y = p y} / q ^ N` exceeds `D / mult`, there exists a single advice point
`z : Fin N → F` whose order-`u` directional Hasse-jet oracle (encodable from
`Nat.choose (N + u - 1) (u - 1)` multivariate Hasse derivatives of `M` at `z`, rather than
scalar `u = 1` advice `p(z)`) lets
`gsHasseJetLineDecode` recover `p` at all but at most
`(q * a * (Q - 1) / (μ - D / mult) ^ 2 + Q * (Q - 1) * (D / d) * (d / u) / (q - 1)) / Q`
points. (Note: subsequent Lipton boosting in `exists_advice_gsHasseJetBoost_to_lipton`
separately requires the low-rate condition `3 * (d + 1) ≤ q`, i.e., `d / q < 1 / 3`.) -/
theorem exists_advice_card_gsHasseJetLineDecode_ne_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {N d mult D u : ℕ} (hd : 1 ≤ d) (hmult : 1 ≤ mult) (hu : 1 ≤ u)
    (hmon : Fintype.card F * d * mult * (mult + 1) < (D + 1) * (D + 2))
    {p : (Fin N → F) → F} (M : MvPolynomial (Fin N) F) (hM_deg : M.totalDegree ≤ d)
    (hM_eval : ∀ y, MvPolynomial.eval y M = p y) (g : (Fin N → F) → F)
    (hμ : (D : ℝ) / (mult : ℝ) <
      (Fintype.card F : ℝ) * #{y | g y = p y} / (Fintype.card F : ℝ) ^ N) :
    ∃ z : Fin N → F,
      let g' := gsHasseJetLineDecode g d mult D u z
        (fun v r => ((MvPolynomial.aeval
          (fun i => Polynomial.C (z i) + Polynomial.C (v i) * Polynomial.X)
          M).hasseDeriv r.val).eval 0)
      (#{x | g' x ≠ p x} : ℝ) ≤
        ((Fintype.card F : ℝ) * #{y | g y = p y} * ((Fintype.card F : ℝ) ^ N - 1) /
            ((Fintype.card F : ℝ) * #{y | g y = p y} / (Fintype.card F : ℝ) ^ N -
              (D : ℝ) / (mult : ℝ)) ^ 2 +
          (Fintype.card F : ℝ) ^ N * ((Fintype.card F : ℝ) ^ N - 1) *
            ((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1)) /
          (Fintype.card F : ℝ) ^ N := by
  set A : Finset (Fin N → F) := {y | g y = p y}
  set q : ℕ := Fintype.card F
  let decAt (z x : Fin N → F) : F :=
    gsHasseJetLineDecode g d mult D u z
      (fun v r => ((rmLinePoly M z v).hasseDeriv r.val).eval 0) x
  have hpt (x : Fin N → F) :
      #{z : Fin N → F | decAt z x ≠ p x} ≤
        #{w : Fin N → F | w ≠ 0 ∧ (lineAgree A x w : ℝ) ≤ (D : ℝ) / (mult : ℝ)} +
          #(unitFirstDirs N F) * ((D / d) * (d / u)) := by
    have hdiag : decAt x x = p x := by
      simp only [decAt, gsHasseJetLineDecode, sub_self, firstNonzero_eq_zero_iff.2 rfl, ↓reduceIte,
        show 0 < u by omega, ↓reduceDIte, hasseDeriv_zero, LinearMap.id_apply, eval_rmLinePoly,
        zero_smul, add_zero, hM_eval]
    let badLine : Finset (Fin N → F) :=
      {z | z ≠ x ∧ (lineAgree A x (z - x) : ℝ) ≤ (D : ℝ) / (mult : ℝ)}
    let badJet : Finset (Fin N → F) :=
      {z | z ≠ x ∧ (D : ℝ) / (mult : ℝ) < (lineAgree A x (z - x) : ℝ) ∧ decAt z x ≠ p x}
    have hcard_line : #badLine =
        #{w : Fin N → F | w ≠ 0 ∧ (lineAgree A x w : ℝ) ≤ (D : ℝ) / (mult : ℝ)} :=
      card_nbij' (· - x) (· + x)
        (fun _ hz => by simpa only [mem_coe, badLine, mem_filter, mem_univ, true_and,
          sub_ne_zero] using hz)
        (fun _ hw => by simpa only [mem_coe, badLine, mem_filter, mem_univ, true_and,
          add_sub_cancel_right, ne_eq, add_eq_right] using hw)
        (fun _ _ => sub_add_cancel _ x) (fun _ _ => add_sub_cancel_right _ x)
    let fib (v : Fin N → F) : Finset F := {c : F | c ≠ 0 ∧ decAt (x + c • v) x ≠ p x}
    let goodDirs : Finset (Fin N → F) :=
      (unitFirstDirs N F).filter fun v => D < mult * lineAgree A x v
    have hcard_jet : #badJet ≤ #(unitFirstDirs N F) * ((D / d) * (d / u)) := by
      have hinj : #badJet ≤ #(goodDirs.sigma fib) :=
        card_le_card_of_injOn
          (fun z => ⟨(firstNonzero (z - x))⁻¹ • (z - x), firstNonzero (z - x)⟩)
          (fun z hz => by
            obtain ⟨hzx, hgt, hdec⟩ := (mem_filter.1 hz).2
            have hc0 : firstNonzero (z - x) ≠ 0 :=
              firstNonzero_eq_zero_iff.not.2 (sub_ne_zero.2 hzx)
            simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, goodDirs, mem_filter,
              unitFirstDirs, mem_univ, true_and, fib, firstNonzero_smul_inv_smul, add_sub_cancel,
              firstNonzero_smul, inv_mul_cancel₀ hc0, lineAgree_smul A x (z - x) (inv_ne_zero hc0)]
            exact ⟨by exact_mod_cast (mul_comm _ (mult : ℝ) ▸
              (div_lt_iff₀ (by exact_mod_cast hmult : (0 : ℝ) < mult)).1 hgt), hc0, hdec⟩)
          (fun z₁ _ z₂ _ heq => by
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            rw [← sub_left_inj (a := x), ← firstNonzero_smul_inv_smul (u := z₁ - x),
              heq.1, heq.2, firstNonzero_smul_inv_smul])
      exact (hinj.trans_eq (card_sigma _ _)).trans <|
        (sum_le_sum fun v hv => card_bad_jet_unit_dir_le hd hu hmon M hM_deg hM_eval g x v
          (mem_filter.1 (mem_filter.1 hv).1).2 (mem_filter.1 hv).2).trans <| by
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    refine (card_le_card fun z hz => ?_).trans <|
      (card_union_le badLine badJet).trans (hcard_line ▸ Nat.add_le_add_left hcard_jet _)
    have hzx : z ≠ x := fun h => (mem_filter.1 hz).2 (h ▸ hdiag)
    by_cases hle : (lineAgree A x (z - x) : ℝ) ≤ (D : ℝ) / (mult : ℝ)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hzx, hle⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hzx, not_le.1 hle, (mem_filter.1 hz).2⟩)
  have hsum_nat : ∑ z : Fin N → F, #{x : Fin N → F | decAt z x ≠ p x} ≤
      #{xw : (Fin N → F) × (Fin N → F) |
        xw.2 ≠ 0 ∧ (lineAgree A xw.1 xw.2 : ℝ) ≤ (D : ℝ) / (mult : ℝ)} +
      q ^ N * (#(unitFirstDirs N F) * ((D / d) * (d / u))) :=
    (show ∑ z, #{x | decAt z x ≠ p x} = ∑ x, #{z | decAt z x ≠ p x} by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm).trans_le <| (sum_le_sum fun x _ => hpt x).trans_eq <| by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
        congr 1
        simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 :=
    sub_pos.2 (by exact_mod_cast Fintype.one_lt_card (α := F))
  have hdirs_eq : (#(unitFirstDirs N F) : ℝ) = ((q : ℝ) ^ N - 1) / ((q : ℝ) - 1) :=
    (eq_div_iff hqm1_pos.ne').2 <| by
      simpa only [q, Nat.cast_mul, Nat.cast_sub (Fintype.card_pos (α := F)),
        Nat.cast_sub (Nat.one_le_pow N (Fintype.card F) Fintype.card_pos),
        Nat.cast_pow, Nat.cast_one] using
        congrArg (Nat.cast (R := ℝ)) (card_unitFirstDirs_mul_eq (F := F) N)
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.2 Fintype.card_pos) N
  let R : ℝ := ((q : ℝ) * #A * ((q : ℝ) ^ N - 1) /
      ((q : ℝ) * #A / (q : ℝ) ^ N - (D : ℝ) / (mult : ℝ)) ^ 2 +
    (q : ℝ) ^ N * ((q : ℝ) ^ N - 1) * ((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ) / ((q : ℝ) - 1)) /
      (q : ℝ) ^ N
  obtain ⟨z, -, hz⟩ := exists_le_of_sum_le univ_nonempty
    (f := fun z : Fin N → F => (#{x | decAt z x ≠ p x} : ℝ)) (g := fun _ => R) <| by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      mul_div_cancel₀ _ hQ_pos.ne']
    have hcast : (∑ z : Fin N → F, (#{x | decAt z x ≠ p x} : ℝ)) ≤
        (#{xw : (Fin N → F) × (Fin N → F) |
          xw.2 ≠ 0 ∧ (lineAgree A xw.1 xw.2 : ℝ) ≤ (D : ℝ) / (mult : ℝ)} : ℝ) +
        (q : ℝ) ^ N * ((#(unitFirstDirs N F) : ℝ) * (((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ))) := by
      exact_mod_cast hsum_nat
    exact hcast.trans <| add_le_add ((le_div_iff₀ (pow_pos (sub_pos.2 hμ) 2)).2
      (card_filter_lineAgree_le_mul_sq_le A hμ)) (le_of_eq (by rw [hdirs_eq]; ring))
  exact ⟨z, hz⟩

/-- **Low-rate Johnson-radius Reed–Muller boosting to Lipton worst-case self-correction**
(combining [GuruswamiSudan1999] with [Lipton1991]; contrast [SudanTrevisanVadhan2001, Theorem 30],
which uses scalar `u = 1` point advice `p(z)` rather than order-`u` Hasse-jet advice):
over **any** finite field `F` of size `q` (including `BinaryField w`, char `2`), given an explicit
representing polynomial `M` (`M.totalDegree ≤ d`), agreement `α` above the Johnson threshold
`r₀ := D / (mult * q) < α` boosts via one advice point `z`'s order-`u` directional Hasse jet to
error `≤ q ^ N / (3 * (d + 1))` whenever
`α / (q * (α - r₀) ^ 2) + (D / d) * (d / u) / (q - 1) ≤ 1 / (3 * (d + 1))`, feeding into Lipton's
worst-case `lagrangeDecode` (`≥ 2 / 3` exact recovery at **every** `x : Fin N → F`).

**Rate boundary (`d / q < 1 / 3`):** because `0 ≤ r₀ < α ≤ 1` forces
`α / (q * (α - r₀) ^ 2) ≥ 1 / q`, the hypothesis `herr` is satisfiable **only** when
`3 * (d + 1) ≤ q` (`d / q < 1 / 3`); this Lipton corollary does **not** apply in the high-rate
regime `1 / 2 ≤ d / q < 1` (where `exists_advice_card_gsHasseJetLineDecode_ne_le` gives line-level
decoding with small constant error fraction without Lipton self-correction). -/
theorem exists_advice_gsHasseJetBoost_to_lipton {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N d mult D u : ℕ} (hd : 1 ≤ d) (hmult : 1 ≤ mult) (hu : 1 ≤ u)
    {p : (Fin N → F) → F} (M : MvPolynomial (Fin N) F) (hM_deg : M.totalDegree ≤ d)
    (hM_eval : ∀ y, MvPolynomial.eval y M = p y) (g : (Fin N → F) → F)
    {α : ℝ} (hagree : α * (Fintype.card F : ℝ) ^ N ≤ #{y | g y = p y})
    (hmon : Fintype.card F * d * mult * (mult + 1) < (D + 1) * (D + 2))
    (hlist : (D : ℝ) < (mult : ℝ) * (Fintype.card F : ℝ) * α)
    (herr : α / ((Fintype.card F : ℝ) *
          (α - (D : ℝ) / ((mult : ℝ) * (Fintype.card F : ℝ))) ^ 2) +
        ((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) ≤
        1 / (3 * (d + 1 : ℝ))) :
    ∃ z : Fin N → F,
      let g' := gsHasseJetLineDecode g d mult D u z
        (fun v r => ((MvPolynomial.aeval
          (fun i => Polynomial.C (z i) + Polynomial.C (v i) * Polynomial.X)
          M).hasseDeriv r.val).eval 0)
      (#{x | g' x ≠ p x} : ℝ) ≤ (Fintype.card F : ℝ) ^ N / (3 * (d + 1 : ℝ)) ∧
      ∀ (ν : Fin (d + 1) ↪ F), (∀ i, ν i ≠ 0) → ∀ x : Fin N → F,
        2 * (Fintype.card F : ℝ) ^ N ≤
          3 * (#{v : Fin N → F | lagrangeDecode ν g' x v = p x} : ℝ) := by
  set q : ℕ := Fintype.card F
  set Q : ℝ := (q : ℝ) ^ N
  set a : ℕ := #{y | g y = p y}
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 :=
    sub_pos.2 (by exact_mod_cast Fintype.one_lt_card (α := F))
  have hQ_pos : 0 < Q := pow_pos hq_pos N
  have hm_pos : (0 : ℝ) < (mult : ℝ) := by exact_mod_cast hmult
  have hα_pos : 0 < α :=
    pos_of_mul_pos_right ((Nat.cast_nonneg D).trans_lt hlist) (mul_pos hm_pos hq_pos).le
  set β : ℝ := (a : ℝ) / Q
  set r₀ : ℝ := (D : ℝ) / ((mult : ℝ) * (q : ℝ))
  have hβ_ge : α ≤ β := (le_div_iff₀ hQ_pos).2 hagree
  have hr₀_nn : 0 ≤ r₀ := by positivity
  have hgap_α : 0 < α - r₀ :=
    sub_pos.2 ((div_lt_iff₀ (mul_pos hm_pos hq_pos)).2 (mul_comm α _ ▸ hlist))
  have hβ_r0 : 0 < β - r₀ := by linarith
  have hμ_gt : (D : ℝ) / (mult : ℝ) < (q : ℝ) * a / Q :=
    ((div_lt_iff₀ hm_pos).2 <| by
      rw [mul_comm, ← mul_assoc]
      exact hlist).trans_le <| by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hβ_ge hq_pos.le
  have hp : p ∈ reedMuller F N d := mem_reedMuller.2 ⟨M, hM_deg, funext hM_eval⟩
  obtain ⟨z, hz⟩ :=
    exists_advice_card_gsHasseJetLineDecode_ne_le hd hmult hu hmon M hM_deg hM_eval g hμ_gt
  set g' := gsHasseJetLineDecode g d mult D u z
    (fun v r => ((MvPolynomial.aeval
      (fun i => Polynomial.C (z i) + Polynomial.C (v i) * Polynomial.X)
      M).hasseDeriv r.val).eval 0)
  have hmono : β / (β - r₀) ^ 2 ≤ α / (α - r₀) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hβ_r0) (sq_pos_of_pos hgap_α)]
    nlinarith [mul_nonneg (sub_nonneg.2 hβ_ge) (show 0 ≤ α * β - r₀ ^ 2 by nlinarith)]
  have hterm1 : (q : ℝ) * a * (Q - 1) / ((q : ℝ) * a / Q - (D : ℝ) / mult) ^ 2 ≤
      α / ((q : ℝ) * (α - r₀) ^ 2) * Q ^ 2 := by
    rw [show (q : ℝ) * a / Q - (D : ℝ) / mult = (q : ℝ) * (β - r₀) by
          dsimp only [β, r₀]
          field_simp,
      show (a : ℝ) = β * Q by simp [β, hQ_pos.ne']]
    calc (q : ℝ) * (β * Q) * (Q - 1) / ((q : ℝ) * (β - r₀)) ^ 2
        ≤ (q : ℝ) * (β * Q) * Q / ((q : ℝ) * (β - r₀)) ^ 2 := by
          gcongr
          linarith
      _ = (β / (β - r₀) ^ 2) / q * Q ^ 2 := by field_simp
      _ ≤ (α / (α - r₀) ^ 2) / q * Q ^ 2 := by gcongr
      _ = α / ((q : ℝ) * (α - r₀) ^ 2) * Q ^ 2 := by field_simp
  have hterm2 : Q * (Q - 1) * ((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ) / ((q : ℝ) - 1) ≤
      ((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ) / ((q : ℝ) - 1) * Q ^ 2 := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hqm1_pos.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (D / d)) (Nat.cast_nonneg (α := ℝ) (d / u))]
  have herr_Q : (#{x | g' x ≠ p x} : ℝ) ≤ Q / (3 * (d + 1 : ℝ)) :=
    (hz.trans <| div_le_div_of_nonneg_right (add_le_add hterm1 hterm2) hQ_pos.le).trans <|
      (show (α / ((q : ℝ) * (α - r₀) ^ 2) * Q ^ 2 +
          ((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ) / ((q : ℝ) - 1) * Q ^ 2) / Q =
        (α / ((q : ℝ) * (α - r₀) ^ 2) +
          ((D / d : ℕ) : ℝ) * ((d / u : ℕ) : ℝ) / ((q : ℝ) - 1)) * Q by
        rw [← add_mul, mul_div_assoc, pow_two Q, mul_div_cancel_right₀ Q hQ_pos.ne']).trans_le <|
        (mul_le_mul_of_nonneg_right herr hQ_pos.le).trans_eq (by ring)
  refine ⟨z, herr_Q, fun ν hν x => ?_⟩
  have hlipton : (#{v : Fin N → F | lagrangeDecode ν g' x v ≠ p x} : ℝ) ≤
      (d + 1 : ℝ) * (#{y : Fin N → F | g' y ≠ p y} : ℝ) := by
    exact_mod_cast card_lagrangeDecode_ne_le ν hν hp g' x
  have hpart : (#{v : Fin N → F | lagrangeDecode ν g' x v = p x} : ℝ) +
      (#{v : Fin N → F | lagrangeDecode ν g' x v ≠ p x} : ℝ) = Q := by
    simpa only [Q, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_add, Nat.cast_pow] using
      congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not
        (s := (univ : Finset (Fin N → F))) (p := fun v => lagrangeDecode ν g' x v = p x))
  have hd1_pos : (0 : ℝ) < 3 * (d + 1 : ℝ) := by positivity
  change 2 * Q ≤ 3 * (#{v : Fin N → F | lagrangeDecode ν g' x v = p x} : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left herr_Q hd1_pos.le, mul_div_cancel₀ Q hd1_pos.ne']

end Cslib.Code
