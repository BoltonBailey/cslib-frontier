/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.FiniteField.MonicPolynomials
public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums
public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.PoleBlowupAndNewton

import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Tactic.NatDegree

/-!
# Carlitz–Frobenius Recurrence for Monic Polynomials over Finite Fields

This module develops the finite-field `L`-function recurrence of Carlitz (1969) over
`F₀ = GaloisField p r` inside `K_alg = AlgebraicClosure F₀`:

* Tuple indexing (`monicOfTuple`, `monicDegFinset`, re-exported from
  `CslibFrontier.Foundations.NumberTheory.FiniteField.MonicPolynomials`) and degree-`n` sums
  (`monicDegSum`) of monic polynomials.
* Frobenius fixed-point embeddings (`galoisFieldLift`, `galoisField_ext_embed_props`) for
  extension towers `GaloisField p (r * m) →ₐ[ZMod p] AlgebraicClosure (GaloisField p r)`.
* Minimal polynomial Frobenius-orbit and root-multiplicity properties (`minpoly_orbit_props`).
* The multiplicative-to-additive Carlitz–Frobenius recurrence (`carlitz_frobenius_recurrence`),
  connecting degree-`n` sums `M_seq n = ∑ g ∈ monicDegFinset F₀ n, Φ g` to extension-field trace
  sums `S_seq m`.

## Main results

* `Cslib.NumberTheory.monicDegSum`, `Cslib.NumberTheory.monicDegSum_zero`: degree-`n` sums over
  `Cslib.NumberTheory.monicDegFinset` (re-exported from `FiniteField.MonicPolynomials`).
* `Cslib.NumberTheory.galoisFieldLift`: canonical `(ZMod p)`-algebra embedding of
  `GaloisField p (r * m)` into `AlgebraicClosure (GaloisField p r)`.
* `Cslib.NumberTheory.carlitz_frobenius_recurrence`: produces the multiplicative character `Φ` on
  monic polynomials and extension-tower sums `S_seq` satisfying
  `(n : ℂ) * M_seq n = ∑ m ∈ Ico 1 (n + 1), S_seq m * M_seq (n - m)`.

## References

* L. Carlitz, *Kloosterman sums and finite field extensions*, Acta Arith. 16 (1969), 179–194.
* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

/-- Sum of `Φ g` over all monic degree-`k` polynomials `g : F₀[X]`. -/
@[expose] noncomputable def monicDegSum {F₀ : Type*} [Field F₀] [Fintype F₀]
    (Φ : F₀[X] → ℂ) (k : ℕ) : ℂ :=
  ∑ g ∈ monicDegFinset F₀ k, Φ g

/-- Degree-`0` monic sum evaluates to `Φ 1`. -/
@[simp, scoped grind =]
theorem monicDegSum_zero {F₀ : Type*} [Field F₀] [Fintype F₀] (Φ : F₀[X] → ℂ) :
    monicDegSum Φ 0 = Φ 1 := by
  rw [monicDegSum, monicDegFinset_zero, sum_singleton]

private theorem pow_pow_eq_self {M : Type*} [Monoid M] {x : M} {q : ℕ} (hx : x ^ q = x) :
    ∀ t : ℕ, x ^ (q ^ t) = x
  | 0 => by simp
  | t + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self hx t, hx]

private theorem card_galoisField {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    [Fintype (GaloisField p n)] :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p n (by omega)

private noncomputable def frobFixedFinset (K_alg : Type*) [Field K_alg] [DecidableEq K_alg]
    (Q : ℕ) : Finset K_alg :=
  ((X : K_alg[X]) ^ Q - X).roots.toFinset

private theorem mem_frobFixedFinset_iff {K_alg : Type*} [Field K_alg] [DecidableEq K_alg]
    {Q : ℕ} (hQ : 1 < Q) (z : K_alg) :
    z ∈ frobFixedFinset K_alg Q ↔ z ^ Q = z := by
  have hp_ne : ((X : K_alg[X]) ^ Q - X) ≠ 0 :=
    (monic_X_pow_sub (degree_X (R := K_alg) ▸ Nat.cast_lt.mpr hQ)).ne_zero
  rw [frobFixedFinset, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def, eval_sub, eval_X_pow,
    eval_X, sub_eq_zero]

private theorem fixed_pow_eq_image_of_card {E K_alg : Type*} [Field E] [Fintype E]
    [Field K_alg] [DecidableEq K_alg]
    (σ : E →+* K_alg) {Q : ℕ} (hQ : Fintype.card E = Q) :
    frobFixedFinset K_alg Q = univ.image σ ∧
      ∀ z : K_alg, z ^ Q = z ↔ z ∈ Set.range σ := by
  have hQ_gt1 : 1 < Q := hQ ▸ Fintype.one_lt_card
  have hsub : univ.image σ ⊆ frobFixedFinset K_alg Q := fun z hz => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    rw [mem_frobFixedFinset_iff hQ_gt1, ← map_pow, ← hQ, FiniteField.pow_card]
  have hdeg : ((X : K_alg[X]) ^ Q - X).natDegree ≤ Q := by nat_degree
  have heq : univ.image σ = frobFixedFinset K_alg Q :=
    eq_of_subset_of_card_le hsub <| by
      rw [card_image_of_injective _ σ.injective, card_univ, hQ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg)
  refine ⟨heq.symm, fun z => ?_⟩
  rw [← mem_frobFixedFinset_iff hQ_gt1, ← heq, mem_image]
  simp [Set.mem_range]

/-- `AlgebraicClosure (GaloisField p r)` has exponential characteristic `p`. -/
theorem expChar_algebraicClosure_galoisField (p r : ℕ) [Fact p.Prime] :
    ExpChar (AlgebraicClosure (GaloisField p r)) p := by
  have hcharF : CharP (GaloisField p r) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p r) p).mp (ZMod.charP p)
  have : CharP (AlgebraicClosure (GaloisField p r)) p :=
    (Algebra.charP_iff (GaloisField p r) (AlgebraicClosure (GaloisField p r)) p).mp hcharF
  exact ExpChar.prime Fact.out

/-- Canonical `(ZMod p)`-algebra embedding of the degree-`m` extension `GaloisField p (r * m)`
into `AlgebraicClosure (GaloisField p r)`. -/
@[expose] noncomputable def galoisFieldLift (p r m : ℕ) [Fact p.Prime] :
    GaloisField p (r * m) →ₐ[ZMod p] AlgebraicClosure (GaloisField p r) :=
  have : Algebra.IsAlgebraic (ZMod p) (GaloisField p (r * m)) :=
    Algebra.IsAlgebraic.of_finite (ZMod p) (GaloisField p (r * m))
  IsAlgClosed.lift

/-- Polynomials over `GaloisField p r` and their root multisets are fixed by the `r`-th iterated
Frobenius endomorphism on `AlgebraicClosure (GaloisField p r)`. -/
theorem galoisField_map_iterateFrobenius {p r : ℕ} [Fact p.Prime]
    [ExpChar (AlgebraicClosure (GaloisField p r)) p] (g : (GaloisField p r)[X]) :
    (g.map (algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)))).map
        (iterateFrobenius (AlgebraicClosure (GaloisField p r)) p r) =
      g.map (algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r))) ∧
    (g.map (algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)))).roots.map
        (iterateFrobenius (AlgebraicClosure (GaloisField p r)) p r) =
      (g.map (algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)))).roots := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [iterateFrobenius_zero]
  let ι₀ := algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r))
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite _
  have hg_frob : (g.map ι₀).map (iterateFrobenius _ p r) = g.map ι₀ := by
    rw [Polynomial.map_map]
    exact congrArg (g.map ·) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← card_galoisField hr,
        FiniteField.pow_card])
  refine ⟨hg_frob, ?_⟩
  have h := roots_map_of_injective_of_card_eq_natDegree
    (iterateFrobenius (AlgebraicClosure (GaloisField p r)) p r).injective
    (IsAlgClosed.card_roots_eq_natDegree (p := g.map ι₀))
  rwa [hg_frob] at h

/-- Cardinality and base-field inclusion properties of `galoisFieldLift p r m`. -/
theorem galoisField_ext_embed_props {p r m : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hm : 1 ≤ m)
    [Fintype (GaloisField p r)] [Fintype (GaloisField p (r * m))] :
    Fintype.card (GaloisField p (r * m)) = (Fintype.card (GaloisField p r)) ^ m ∧
      ∀ c : GaloisField p r,
        algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)) c ∈
          Set.range (galoisFieldLift p r m).toRingHom := by
  classical
  have hcard : Fintype.card (GaloisField p (r * m)) = (Fintype.card (GaloisField p r)) ^ m := by
    rw [card_galoisField (Nat.mul_pos hr hm), card_galoisField hr, ← pow_mul]
  refine ⟨hcard, fun c => (fixed_pow_eq_image_of_card (galoisFieldLift p r m).toRingHom hcard).2 _
    |>.mp (pow_pow_eq_self (by rw [← map_pow, FiniteField.pow_card]) m)⟩

/-- Elementary threshold `B ≤ Nat.sqrt (q ^ m)` whenever `2 ≤ q` and `2 * B ≤ m`. -/
theorem le_sqrt_pow_of_two_mul_le {q B m : ℕ} (hq2 : 2 ≤ q) (hm : 2 * B ≤ m) :
    B ≤ Nat.sqrt (q ^ m) :=
  Nat.le_sqrt.mpr <| by
    rw [← sq]
    calc B ^ 2 ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le 2
      _ = 2 ^ (2 * B) := by rw [← pow_mul, mul_comm]
      _ ≤ q ^ m := (Nat.pow_le_pow_right (by decide) hm).trans (Nat.pow_le_pow_left hq2 m)

private theorem sum_range_mul_add {M : Type*} [AddCommMonoid M] (r m : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (r * m), f i) = ∑ k ∈ range r, ∑ j ∈ range m, f (r * j + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

private theorem minpoly_orbit_props {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (z : AlgebraicClosure (GaloisField p r))
    [DecidableEq (AlgebraicClosure (GaloisField p r))] :
    let F₀ := GaloisField p r
    let P_z := minpoly F₀ z
    let d_z := P_z.natDegree
    1 ≤ d_z ∧
    (∀ m : ℕ, z ^ ((p ^ r) ^ m) = z ↔ d_z ∣ m) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      (z ∈ frobFixedFinset (AlgebraicClosure F₀) ((p ^ r) ^ m) ↔ d_z ∣ m)) ∧
    P_z.Monic ∧
    (P_z.coeff 0 = 0 ↔ z = 0) ∧
    (P_z.map (algebraMap F₀ (AlgebraicClosure F₀))).roots =
      (Multiset.range d_z).map (fun j => z ^ ((p ^ r) ^ j)) ∧
    ∀ {g : F₀[X]} {k : ℕ}, g.Monic →
      (P_z ^ k ∣ g ↔ k ≤ ((g.map (algebraMap F₀ (AlgebraicClosure F₀))).roots).count z) ∧
      (k ≤ ((g.map (algebraMap F₀ (AlgebraicClosure F₀))).roots).count z →
        k * d_z ≤ g.natDegree) := by
  let F₀ := GaloisField p r
  let ι₀ := algebraMap F₀ (AlgebraicClosure F₀)
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  have : ExpChar (AlgebraicClosure F₀) p := expChar_algebraicClosure_galoisField p r
  have hcard : Fintype.card F₀ = p ^ r := card_galoisField hr
  have hz_int : IsIntegral F₀ z := Algebra.IsIntegral.isIntegral z
  let P_z : F₀[X] := minpoly F₀ z
  have hPz_irr : Irreducible P_z := minpoly.irreducible hz_int
  have hz_root : aeval z P_z = 0 := minpoly.aeval F₀ z
  have hPz_mon : P_z.Monic := minpoly.monic hz_int
  have hroots : (P_z.map ι₀).roots = (Multiset.range P_z.natDegree).map fun j => z ^ (p ^ r) ^ j :=
    hcard ▸ aroots_eq_map_pow_card_pow hPz_irr hz_root
  have hnodup : (P_z.map ι₀).roots.Nodup :=
    nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F₀ z))
  have hd_iff (m : ℕ) : z ^ (p ^ r) ^ m = z ↔ P_z.natDegree ∣ m :=
    hcard ▸ pow_card_pow_eq_self_iff hPz_irr hz_root
  refine ⟨hPz_irr.natDegree_pos, hd_iff, fun {m} hm =>
      (mem_frobFixedFinset_iff (one_lt_pow₀ (hcard ▸ Fintype.one_lt_card (α := F₀))
        (by omega)) z).trans (hd_iff m),
    hPz_mon, minpoly.coeff_zero_eq_zero hz_int, hroots, fun {g k} hg_mon => ?_⟩
  let frobHom := iterateFrobenius (AlgebraicClosure F₀) p r
  have hroots_frob := (galoisField_map_iterateFrobenius g).2
  have hcount_orb : ∀ j : ℕ, ((g.map ι₀).roots).count (z ^ (p ^ r) ^ j) =
      ((g.map ι₀).roots).count z := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show z ^ (p ^ r) ^ (j + 1) = frobHom (z ^ (p ^ r) ^ j) by
        rw [iterateFrobenius_def, ← pow_mul z, ← pow_succ], ← hroots_frob,
        Multiset.count_map_eq_count' frobHom _ frobHom.injective, hroots_frob, ih]
  have hdvd : P_z ^ k ∣ g ↔ k ≤ ((g.map ι₀).roots).count z := by
    rw [← Polynomial.map_dvd_map ι₀ ι₀.injective (hPz_mon.pow k), Polynomial.map_pow,
      IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero k (hPz_mon.map ι₀).ne_zero)
        (hg_mon.map ι₀).ne_zero, roots_pow, Multiset.le_iff_count]
    refine ⟨fun hle => ?_, fun hk w => ?_⟩
    · have hz_mem : z ∈ (P_z.map ι₀).roots :=
        hroots ▸ Multiset.mem_map.mpr ⟨0, Multiset.mem_range.mpr hPz_irr.natDegree_pos, by simp⟩
      simpa only [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hnodup hz_mem, mul_one] using
        hle z
    · rw [Multiset.count_nsmul]
      by_cases hw : w ∈ (P_z.map ι₀).roots
      · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp (hroots ▸ hw)
        rwa [Multiset.count_eq_one_of_mem hnodup hw, mul_one, hcount_orb j]
      · simp [Multiset.count_eq_zero_of_notMem hw]
  exact ⟨hdvd, fun hk => by
    simpa only [natDegree_pow] using natDegree_le_of_dvd (hdvd.mpr hk) hg_mon.ne_zero⟩

private theorem algebraMap_trace_galoisField_eq_sum_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (σ : GaloisField p k →ₐ[ZMod p] K) (x : GaloisField p k) :
    algebraMap (ZMod p) K (Algebra.trace (ZMod p) (GaloisField p k) x) =
      ∑ a ∈ range k, (σ x) ^ (p ^ a) := by
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) (GaloisField p k) x
  rw [Nat.card_zmod, GaloisField.finrank p (by omega)] at h1
  simpa only [AlgHom.commutes, map_sum, map_pow] using congrArg σ h1

section CarlitzChar

private theorem root_map_sum_mem_range {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {θ : AlgebraicClosure (GaloisField p r) → AlgebraicClosure (GaloisField p r)}
    (hθ_frob : ∀ z, θ (z ^ (p ^ r)) = (θ z) ^ (p ^ r))
    (g : (GaloisField p r)[X]) :
    (((g.map (algebraMap (GaloisField p r)
        (AlgebraicClosure (GaloisField p r)))).roots.map θ).sum) ∈
      Set.range (algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r))) := by
  classical
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite _
  have : ExpChar (AlgebraicClosure (GaloisField p r)) p :=
    expChar_algebraicClosure_galoisField p r
  let ι₀ := algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r))
  let frobHom := iterateFrobenius (AlgebraicClosure (GaloisField p r)) p r
  rw [← (fixed_pow_eq_image_of_card ι₀ (card_galoisField hr)).2, ← iterateFrobenius_def p r]
  change frobHom.toAddMonoidHom (((g.map ι₀).roots.map θ).sum) = _
  rw [AddMonoidHom.map_multiset_sum, Multiset.map_map,
    show (frobHom.toAddMonoidHom ∘ θ) = (θ ∘ frobHom) from funext fun z => by
      change frobHom (θ z) = θ (frobHom z)
      rw [iterateFrobenius_def, iterateFrobenius_def, hθ_frob],
    ← Multiset.map_map, (galoisField_map_iterateFrobenius g).2]

variable {p r : ℕ} [Fact p.Prime]

private noncomputable def carlitzChar (hr : 1 ≤ r) (allowZero : Bool)
    {θ : AlgebraicClosure (GaloisField p r) → AlgebraicClosure (GaloisField p r)}
    (hθ_frob : ∀ z, θ (z ^ (p ^ r)) = (θ z) ^ (p ^ r))
    (g : (GaloisField p r)[X]) : ℂ :=
  open Classical in
  if g.Monic then
    if allowZero = false ∧ g.coeff 0 = 0 then 0
    else traceAddChar p (GaloisField p r) (root_map_sum_mem_range hr hθ_frob g).choose
  else 0

private theorem not_false_and_iff (b : Bool) (P : Prop) :
    ¬ (b = false ∧ P) ↔ (b = true ∨ ¬ P) := by
  cases b <;> simp

private theorem carlitzChar_spec (hr : 1 ≤ r) (allowZero : Bool)
    {θ : AlgebraicClosure (GaloisField p r) → AlgebraicClosure (GaloisField p r)}
    (hθ_frob : ∀ z, θ (z ^ (p ^ r)) = (θ z) ^ (p ^ r))
    {g : (GaloisField p r)[X]} (hg : g.Monic) :
    (allowZero = false ∧ g.coeff 0 = 0 → carlitzChar hr allowZero hθ_frob g = 0) ∧
    ((allowZero = true ∨ g.coeff 0 ≠ 0) →
      ∃ s_F : GaloisField p r,
        algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)) s_F =
          ((g.map (algebraMap (GaloisField p r)
            (AlgebraicClosure (GaloisField p r)))).roots.map θ).sum ∧
        carlitzChar hr allowZero hθ_frob g = traceAddChar p (GaloisField p r) s_F) :=
  ⟨fun hk => by rw [carlitzChar, ite_eq_left hg, ite_eq_left hk],
    fun hok => ⟨(root_map_sum_mem_range hr hθ_frob g).choose,
      (root_map_sum_mem_range hr hθ_frob g).choose_spec, by
        rw [carlitzChar, ite_eq_left hg,
          ite_eq_right ((not_false_and_iff allowZero _).mpr hok)]⟩⟩

private theorem carlitzChar_mul (hr : 1 ≤ r) (allowZero : Bool)
    {θ : AlgebraicClosure (GaloisField p r) → AlgebraicClosure (GaloisField p r)}
    (hθ_frob : ∀ z, θ (z ^ (p ^ r)) = (θ z) ^ (p ^ r))
    {g₁ g₂ : (GaloisField p r)[X]} (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) :
    carlitzChar hr allowZero hθ_frob (g₁ * g₂) =
      carlitzChar hr allowZero hθ_frob g₁ * carlitzChar hr allowZero hθ_frob g₂ := by
  let ι₀ := algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r))
  have hg12 := hg₁.mul hg₂
  by_cases hk : allowZero = false ∧ (g₁ * g₂).coeff 0 = 0
  · rw [(carlitzChar_spec hr allowZero hθ_frob hg12).1 hk]
    rcases mul_eq_zero.mp (mul_coeff_zero g₁ g₂ ▸ hk.2) with hc1 | hc2
    · rw [(carlitzChar_spec hr allowZero hθ_frob hg₁).1 ⟨hk.1, hc1⟩, zero_mul]
    · rw [(carlitzChar_spec hr allowZero hθ_frob hg₂).1 ⟨hk.1, hc2⟩, mul_zero]
  · have hok12 := (not_false_and_iff allowZero ((g₁ * g₂).coeff 0 = 0)).mp hk
    have hok1 := hok12.imp_right fun h (hc1 : g₁.coeff 0 = 0) =>
      h (by rw [mul_coeff_zero, hc1, zero_mul])
    have hok2 := hok12.imp_right fun h (hc2 : g₂.coeff 0 = 0) =>
      h (by rw [mul_coeff_zero, hc2, mul_zero])
    obtain ⟨s₁, hs₁, hΦ₁⟩ := (carlitzChar_spec hr allowZero hθ_frob hg₁).2 hok1
    obtain ⟨s₂, hs₂, hΦ₂⟩ := (carlitzChar_spec hr allowZero hθ_frob hg₂).2 hok2
    obtain ⟨s₁₂, hs₁₂, hΦ₁₂⟩ := (carlitzChar_spec hr allowZero hθ_frob hg12).2 hok12
    have hs_add : s₁₂ = s₁ + s₂ := ι₀.injective <| by
      rw [ι₀.map_add, hs₁₂, hs₁, hs₂, Polynomial.map_mul,
        roots_mul (mul_ne_zero (hg₁.map ι₀).ne_zero (hg₂.map ι₀).ne_zero),
        Multiset.map_add, Multiset.sum_add]
    rw [hΦ₁₂, hΦ₁, hΦ₂, hs_add, (traceAddChar p (GaloisField p r)).map_add_eq_mul]

private theorem carlitzChar_pow (hr : 1 ≤ r) (allowZero : Bool)
    {θ : AlgebraicClosure (GaloisField p r) → AlgebraicClosure (GaloisField p r)}
    (hθ_frob : ∀ z, θ (z ^ (p ^ r)) = (θ z) ^ (p ^ r))
    {g : (GaloisField p r)[X]} (hg : g.Monic) :
    ∀ k : ℕ, carlitzChar hr allowZero hθ_frob (g ^ k) = (carlitzChar hr allowZero hθ_frob g) ^ k
  | 0 => by
    obtain ⟨s₁, hs₁, hΦ₁⟩ := (carlitzChar_spec hr allowZero hθ_frob monic_one).2 (Or.inr (by simp))
    have hs0 : s₁ = 0 := by simpa using hs₁
    simp [hΦ₁, hs0, traceAddChar]
  | k + 1 => by
    rw [pow_succ, pow_succ, carlitzChar_mul hr allowZero hθ_frob (hg.pow k) hg,
      carlitzChar_pow hr allowZero hθ_frob hg k]

end CarlitzChar

/-- Carlitz–Frobenius recurrence over `F₀ = GaloisField p r`: given a Frobenius-equivariant
function `θ` on `AlgebraicClosure F₀` and a flag `allowZero`, constructs a completely
multiplicative character `Φ : F₀[X] → ℂ` on monic polynomials and an extension-field trace-sum
sequence `S_seq : ℕ → ℂ` satisfying
`(n : ℂ) * monicDegSum Φ n = ∑ m ∈ Ico 1 (n + 1), S_seq m * monicDegSum Φ (n - m)`. -/
theorem carlitz_frobenius_recurrence {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    [Fintype (GaloisField p r)]
    (allowZero : Bool)
    (θ : AlgebraicClosure (GaloisField p r) → AlgebraicClosure (GaloisField p r))
    (hθ_frob : ∀ z : AlgebraicClosure (GaloisField p r), θ (z ^ (p ^ r)) = (θ z) ^ (p ^ r)) :
    ∃ (Φ : (GaloisField p r)[X] → ℂ) (S_seq : ℕ → ℂ),
      Φ 1 = 1 ∧
      (∀ g : (GaloisField p r)[X], g.Monic →
        (allowZero = false ∧ g.coeff 0 = 0 → Φ g = 0) ∧
        ((allowZero = true ∨ g.coeff 0 ≠ 0) →
          ∃ s_F : GaloisField p r,
            algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)) s_F =
              ((g.map (algebraMap (GaloisField p r)
                (AlgebraicClosure (GaloisField p r)))).roots.map θ).sum ∧
            Φ g = traceAddChar p (GaloisField p r) s_F)) ∧
      (∀ g₁ g₂ : (GaloisField p r)[X], g₁.Monic → g₂.Monic → Φ (g₁ * g₂) = Φ g₁ * Φ g₂) ∧
      (∀ (m : ℕ), 1 ≤ m →
        ∀ [Fintype (GaloisField p (r * m))] [DecidableEq (GaloisField p (r * m))],
        ∀ (θ_m : GaloisField p (r * m) → GaloisField p (r * m)),
          (∀ x : GaloisField p (r * m),
            (allowZero = true ∨ x ≠ 0) →
              galoisFieldLift p r m (θ_m x) = θ (galoisFieldLift p r m x)) →
          S_seq m = ∑ x : GaloisField p (r * m),
            if allowZero = false ∧ x = 0 then (0 : ℂ)
            else traceAddChar p (GaloisField p (r * m)) (θ_m x)) ∧
      ∀ n : ℕ, 1 ≤ n →
        (n : ℂ) * monicDegSum Φ n =
          ∑ m ∈ Ico 1 (n + 1), S_seq m * monicDegSum Φ (n - m) := by
  classical
  let F₀ := GaloisField p r
  let ι₀ := algebraMap F₀ (AlgebraicClosure F₀)
  have : ExpChar (AlgebraicClosure F₀) p := expChar_algebraicClosure_galoisField p r
  let Φ := carlitzChar hr allowZero hθ_frob
  refine ⟨Φ, fun m => ∑ z ∈ frobFixedFinset (AlgebraicClosure F₀) ((p ^ r) ^ m),
      Φ (minpoly F₀ z ^ (m / (minpoly F₀ z).natDegree)),
    by simpa using carlitzChar_pow hr allowZero hθ_frob monic_one 0,
    fun _ => carlitzChar_spec hr allowZero hθ_frob, fun _ _ => carlitzChar_mul hr allowZero hθ_frob,
    fun m hm1 _ _ θ_m hθ_m => ?_, fun n _ => ?_⟩
  · let σ_m := galoisFieldLift p r m
    have hθ_iter (t : ℕ) (w) : θ (w ^ (p ^ r) ^ t) = (θ w) ^ (p ^ r) ^ t := Nat.rec
      (by simp) (fun _ ih => by rw [pow_succ, pow_mul, hθ_frob, ih, ← pow_mul, ← pow_succ]) t
    have hcard_Em := (card_galoisField (p := p) (Nat.mul_pos hr hm1)).trans (pow_mul p r m)
    change ∑ z ∈ frobFixedFinset _ ((p ^ r) ^ m), Φ (minpoly F₀ z ^ (m / _)) = _
    rw [(fixed_pow_eq_image_of_card σ_m.toRingHom hcard_Em).1, sum_image σ_m.injective.injOn]
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨hd_pos, hd_iff, _, hmon, hc0, hPz_roots, _⟩ := minpoly_orbit_props hr (σ_m x)
    have hd_dvd := (hd_iff m).mp (by rw [← map_pow, ← hcard_Em, FiniteField.pow_card])
    let k := m / (minpoly F₀ (σ_m x)).natDegree
    refine (carlitzChar_pow hr allowZero hθ_frob hmon k).trans ?_
    by_cases hkill : allowZero = false ∧ x = 0
    · rw [ite_eq_left hkill, (carlitzChar_spec hr allowZero hθ_frob hmon).1 ⟨hkill.1,
        hc0.mpr (by simp [hkill.2])⟩, zero_pow (Nat.div_pos (Nat.le_of_dvd hm1 hd_dvd) hd_pos).ne']
    · have hok_x := (not_false_and_iff allowZero _).mp hkill
      obtain ⟨s_F, hs_F, hΦ_eq⟩ := (carlitzChar_spec hr allowZero hθ_frob hmon).2
        (hok_x.imp_right fun hx0 => mt hc0.mp ((map_ne_zero_iff σ_m σ_m.injective).mpr hx0))
      rw [ite_eq_right hkill, hΦ_eq, ← (traceAddChar p F₀).map_nsmul_eq_pow]
      refine congrArg ZMod.stdAddChar ((algebraMap (ZMod p) (AlgebraicClosure F₀)).injective ?_)
      dsimp only [F₀]
      rw [LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
        algebraMap_trace_galoisField_eq_sum_pow hr (IsScalarTower.toAlgHom (ZMod p) _ _),
        algebraMap_trace_galoisField_eq_sum_pow (Nat.mul_pos hr hm1) σ_m (θ_m x),
        show (IsScalarTower.toAlgHom (ZMod p) _ _) (k • s_F) =
          ∑ j ∈ range m, (θ (σ_m x)) ^ (p ^ r) ^ j by
          rw [map_nsmul, IsScalarTower.coe_toAlgHom', hs_F, hPz_roots, Multiset.map_map,
            congrArg (range ·) (Nat.mul_div_cancel' hd_dvd).symm, sum_range_mul_add,
            sum_congr rfl fun a _ => by
              rw [sum_congr rfl (g := fun _ => θ ((σ_m x) ^ (p ^ r) ^ a)) fun j _ => by
                rw [hθ_iter, pow_add, pow_mul, pow_mul (p ^ r),
                  pow_pow_eq_self (by rw [← hθ_iter, (hd_iff _).mpr dvd_rfl]) j],
                sum_const, card_range], ← smul_sum]
          rfl,
        sum_range_mul_add r m]
      exact sum_congr rfl fun a _ => (sum_pow_char_pow _ _ _ _).trans
        (sum_congr rfl fun j _ => by rw [hθ_m x hok_x, ← pow_mul, ← pow_mul, ← pow_add])
  · rw [sum_congr rfl (g := fun m => ∑ g ∈ monicDegFinset F₀ n, ∑ z ∈ (g.map ι₀).roots.toFinset,
        if z ∈ frobFixedFinset (AlgebraicClosure F₀) ((p ^ r) ^ m) ∧
          m / (minpoly F₀ z).natDegree ≤ ((g.map ι₀).roots).count z then Φ g else 0) fun m hm => by
      obtain ⟨hm1, hmn⟩ := mem_Ico.mp hm
      rw [sum_mul]
      refine (sum_congr rfl (g := fun z => ∑ g ∈ monicDegFinset F₀ n,
        if m / (minpoly F₀ z).natDegree ≤ ((g.map ι₀).roots).count z then Φ g else 0) fun z hz => by
        obtain ⟨_, _, hd_mem, hPz_mon, _, _, hPz_dvd⟩ := minpoly_orbit_props hr z
        let k := m / (minpoly F₀ z).natDegree
        have hk_mul : k * (minpoly F₀ z).natDegree = m := Nat.div_mul_cancel ((hd_mem hm1).mp hz)
        rw [monicDegSum, mul_sum, ← sum_filter]
        refine sum_bij (fun h _ => minpoly F₀ z ^ k * h) (fun h hh => ?_)
          (fun _ _ _ _ => mul_left_cancel₀ (hPz_mon.pow k).ne_zero) (fun g hg => ?_)
          (fun h hh => (carlitzChar_mul hr allowZero hθ_frob (hPz_mon.pow k)
            (mem_monicDegFinset_iff.mp hh).1).symm)
        · obtain ⟨hh_mon, hh_deg⟩ := mem_monicDegFinset_iff.mp hh
          exact mem_filter.mpr ⟨mem_monicDegFinset_iff.mpr ⟨(hPz_mon.pow k).mul hh_mon, by
            rw [natDegree_mul (hPz_mon.pow k).ne_zero hh_mon.ne_zero, natDegree_pow, hk_mul, hh_deg]
            omega⟩, (hPz_dvd ((hPz_mon.pow k).mul hh_mon)).1.mp ⟨h, rfl⟩⟩
        · obtain ⟨hg_mon, hg_deg⟩ := mem_monicDegFinset_iff.mp (mem_filter.mp hg).1
          obtain ⟨h, rfl⟩ := (hPz_dvd hg_mon).1.mpr (mem_filter.mp hg).2
          have hh_mon := (hPz_mon.pow k).of_mul_monic_left hg_mon
          rw [natDegree_mul (hPz_mon.pow k).ne_zero hh_mon.ne_zero, natDegree_pow, hk_mul] at hg_deg
          exact ⟨h, mem_monicDegFinset_iff.mpr ⟨hh_mon, by omega⟩, rfl⟩).trans
        (sum_comm.trans (sum_congr rfl fun g _ => ?_))
      rw [← sum_filter, ← sum_filter]
      refine sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
      obtain ⟨hd_pos, _, hd_mem, _, _, _, _⟩ := minpoly_orbit_props hr z
      simp only [mem_filter, Multiset.mem_toFinset, ← Multiset.one_le_count_iff_mem]
      exact ⟨fun ⟨hzm, hle⟩ => ⟨(Nat.div_pos (Nat.le_of_dvd hm1 ((hd_mem hm1).mp hzm))
        hd_pos).trans_le hle, hzm, hle⟩, And.right⟩, sum_comm, monicDegSum, mul_sum]
    refine sum_congr rfl fun g hg => by
      obtain ⟨hg_mon, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
      rw [sum_comm, sum_congr rfl (g := fun z => ((g.map ι₀).roots.count z : ℂ) * Φ g) fun z _ => by
          obtain ⟨hd_pos, _, hd_mem, _, _, _, hPz_dvd⟩ := minpoly_orbit_props hr z
          let d_z := (minpoly F₀ z).natDegree
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          congr 2
          exact (card_bij (fun k _ => k * d_z) (fun k hk => by
              obtain ⟨hkp, hkc⟩ := (⟨Nat.mul_pos (mem_Ico.mp hk).1 hd_pos,
                Nat.le_of_lt_succ (mem_Ico.mp hk).2⟩ : _ ∧ _)
              exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hkp, Nat.lt_succ_of_le
                (((hPz_dvd hg_mon).2 hkc).trans_eq hg_deg)⟩, (hd_mem hkp).mpr ⟨k, mul_comm k d_z⟩,
                (Nat.mul_div_cancel k hd_pos).trans_le hkc⟩)
            (fun _ _ _ _ => mul_right_cancel₀ (Nat.ne_of_gt hd_pos))
            (fun m hm => by
              have hdvd := (hd_mem (mem_Ico.mp (mem_filter.mp hm).1).1).mp (mem_filter.mp hm).2.1
              exact ⟨m / d_z, mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd
                (mem_Ico.mp (mem_filter.mp hm).1).1 hdvd) hd_pos,
                Nat.lt_succ_of_le (mem_filter.mp hm).2.2⟩,
                Nat.div_mul_cancel hdvd⟩)).symm.trans (by rw [Nat.card_Ico, Nat.add_one_sub_one]),
        ← sum_mul, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq,
        IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective ι₀.injective, hg_deg]

end Cslib.NumberTheory
