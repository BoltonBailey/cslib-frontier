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
* The minimal polynomial as a Frobenius orbit polynomial, and multiplicity divisibility
  (`frobenius_orbit_poly_props`).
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

## Implementation notes

Defining `galoisFieldLift` and `monicDegSum` eliminates local `let` declarations from theorem
statements and lets both the Kloosterman Weil bound and the Carlitz–Uchiyama bound invoke the exact
same Frobenius recurrence interface. The Frobenius-orbit form of the minimal polynomial
(`frobenius_orbit_poly_props`) is kept `private` inside this module because it is consumed solely
by `carlitz_frobenius_recurrence`.

## References

* L. Carlitz, *Kloosterman sums and finite field extensions*, Acta Arith. 16 (1969), 179–194.
* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

/-! ### Monic polynomial sums -/

/-- Sum of `Φ g` over all monic degree-`k` polynomials `g : F₀[X]`. -/
@[expose] noncomputable def monicDegSum {F₀ : Type*} [Field F₀] [Fintype F₀]
    (Φ : F₀[X] → ℂ) (k : ℕ) : ℂ :=
  ∑ g ∈ monicDegFinset F₀ k, Φ g

/-- Degree-`0` monic sum evaluates to `Φ 1`. -/
theorem monicDegSum_zero {F₀ : Type*} [Field F₀] [Fintype F₀] (Φ : F₀[X] → ℂ) :
    monicDegSum Φ 0 = Φ 1 := by
  dsimp only [monicDegSum]
  rw [monicDegFinset_zero, sum_singleton]

/-! ### Galois-field embeddings and Frobenius orbit descent -/

private theorem pow_pow_eq_self {M : Type*} [Monoid M] {x : M} {q : ℕ} (hx : x ^ q = x) :
    ∀ t : ℕ, x ^ (q ^ t) = x
  | 0 => by simp
  | t + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self hx t, hx]

private theorem card_galoisField {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    [Fintype (GaloisField p n)] :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p n (by omega)

private theorem fixed_pow_eq_image_of_card {E K_alg : Type*} [Field E] [Fintype E]
    [Field K_alg] [DecidableEq K_alg]
    (σ : E →+* K_alg) {Q : ℕ} (hQ : Fintype.card E = Q) :
    ((X : K_alg[X]) ^ Q - X).roots.toFinset = univ.image σ ∧
      ∀ z : K_alg, z ^ Q = z ↔ z ∈ Set.range σ := by
  have hQ_gt1 : 1 < Q := hQ ▸ Fintype.one_lt_card
  have hpoly_ne : ((X : K_alg[X]) ^ Q - X) ≠ 0 :=
    (monic_X_pow_sub (by
      rw [degree_X]
      exact Nat.cast_lt.mpr hQ_gt1)).ne_zero
  have hdeg_le : ((X : K_alg[X]) ^ Q - X).natDegree ≤ Q := by nat_degree
  have hsub : univ.image σ ⊆ ((X : K_alg[X]) ^ Q - X).roots.toFinset := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_X_pow, eval_X,
      ← map_pow, ← hQ, FiniteField.pow_card, sub_self]
  have hcard_img : #(univ.image σ) = Q := by
    rw [card_image_of_injective _ σ.injective, card_univ, hQ]
  have hcard_roots : #((X : K_alg[X]) ^ Q - X).roots.toFinset ≤ Q :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg_le)
  have heq_set : univ.image σ = ((X : K_alg[X]) ^ Q - X).roots.toFinset :=
    eq_of_subset_of_card_le hsub (hcard_img ▸ hcard_roots)
  refine ⟨heq_set.symm, fun z => ?_⟩
  have hmem_roots : z ^ Q = z ↔ z ∈ ((X : K_alg[X]) ^ Q - X).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_X_pow, eval_X,
      sub_eq_zero]
  rw [hmem_roots, ← heq_set, mem_image]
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
  let F₀ := GaloisField p r
  let K_alg := AlgebraicClosure F₀
  let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  have hcard_F₀ : Fintype.card F₀ = p ^ r := card_galoisField hr
  have hg_frob : (g.map ι₀).map (iterateFrobenius K_alg p r) = g.map ι₀ := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hcard_F₀,
      FiniteField.pow_card]
  refine ⟨hg_frob, ?_⟩
  have h := roots_map_of_injective_of_card_eq_natDegree (iterateFrobenius K_alg p r).injective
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
  let F₀ := GaloisField p r
  let K_alg := AlgebraicClosure F₀
  let E_m := GaloisField p (r * m)
  let σ_m : E_m →ₐ[ZMod p] K_alg := galoisFieldLift p r m
  have hcard_Em : Fintype.card E_m = (Fintype.card F₀) ^ m := by
    rw [card_galoisField (Nat.mul_pos hr hm), card_galoisField hr, ← pow_mul]
  refine ⟨hcard_Em, fun c => ?_⟩
  rw [← (fixed_pow_eq_image_of_card σ_m.toRingHom hcard_Em).2]
  have hc_q : (algebraMap F₀ K_alg c) ^ Fintype.card F₀ = algebraMap F₀ K_alg c := by
    rw [← map_pow, FiniteField.pow_card]
  exact pow_pow_eq_self hc_q m

/-- Elementary threshold `B ≤ Nat.sqrt (q ^ m)` whenever `2 ≤ q` and `2 * B ≤ m`. -/
theorem le_sqrt_pow_of_two_mul_le {q B m : ℕ} (hq2 : 2 ≤ q) (hm : 2 * B ≤ m) :
    B ≤ Nat.sqrt (q ^ m) := by
  have hB2_le : B ^ 2 ≤ q ^ m :=
    calc B ^ 2 ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le 2
      _ = 2 ^ (2 * B) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      _ ≤ q ^ m := Nat.pow_le_pow_left hq2 m
  exact Nat.le_sqrt.mpr (by rwa [← sq])

private theorem sum_range_mul_add {M : Type*} [AddCommMonoid M] (r m : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (r * m), f i) = ∑ k ∈ range r, ∑ j ∈ range m, f (r * j + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

private theorem frobenius_orbit_poly_props {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {z : AlgebraicClosure (GaloisField p r)}
    [DecidableEq (AlgebraicClosure (GaloisField p r))] :
    ∃ (d_z : ℕ) (P_z : (GaloisField p r)[X]),
      1 ≤ d_z ∧
      (∀ m : ℕ, 1 ≤ m → (z ^ ((p ^ r) ^ m) = z ↔ d_z ∣ m)) ∧
      P_z.Monic ∧ P_z.natDegree = d_z ∧
      (P_z.coeff 0 = 0 ↔ z = 0) ∧
      P_z.map (algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r))) =
        (∏ j ∈ range d_z, (X - C (z ^ ((p ^ r) ^ j)))) ∧
      (∀ (g : (GaloisField p r)[X]) (k : ℕ), g.Monic →
        (P_z ^ k ∣ g ↔
          k ≤ ((g.map (algebraMap (GaloisField p r)
            (AlgebraicClosure (GaloisField p r)))).roots).count z)) := by
  -- Phase 1: `P_z` is the minimal polynomial of `z`; its degree `d_z` is the Frobenius period.
  let F₀ := GaloisField p r
  let K_alg := AlgebraicClosure F₀
  let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = p ^ r := ⟨_, rfl⟩
  have hcard_F₀ : Fintype.card F₀ = q := hq_def ▸ card_galoisField hr
  let frobHom : K_alg →+* K_alg := iterateFrobenius K_alg p r
  have hfrob_apply : ∀ w : K_alg, frobHom w = w ^ q := fun w => hq_def ▸ iterateFrobenius_def p r w
  have hz_int : IsIntegral F₀ z := Algebra.IsIntegral.isIntegral z
  let P_z : F₀[X] := minpoly F₀ z
  let d_z : ℕ := P_z.natDegree
  have hPz_irr : Irreducible P_z := minpoly.irreducible hz_int
  have hz_root : aeval z P_z = 0 := minpoly.aeval F₀ z
  have hPz_mon : P_z.Monic := minpoly.monic hz_int
  have hPz_deg : P_z.natDegree = d_z := rfl
  have hd_pos : 1 ≤ d_z := hPz_irr.natDegree_pos
  have hd_iff : ∀ m : ℕ, 1 ≤ m → (z ^ ((p ^ r) ^ m) = z ↔ d_z ∣ m) := fun m _ => by
    rw [← hq_def, ← hcard_F₀]
    exact pow_card_pow_eq_self_iff hPz_irr hz_root
  -- Phase 2: over the closure `P_z` is the orbit polynomial `Q_z`.
  let Q_z : K_alg[X] := ∏ j ∈ range d_z, (X - C (z ^ (q ^ j)))
  have hroots : (P_z.map ι₀).roots = (Multiset.range d_z).map fun j => z ^ q ^ j := by
    rw [← hcard_F₀]
    exact aroots_eq_map_pow_card_pow hPz_irr hz_root
  have hPz_map : P_z.map ι₀ = Q_z := by
    rw [(IsAlgClosed.splits (P_z.map ι₀)).eq_prod_roots_of_monic (hPz_mon.map ι₀), hroots,
      Multiset.map_map]
    rfl
  have hQz_mon : Q_z.Monic := hPz_map ▸ hPz_mon.map ι₀
  have hPz_c0 : P_z.coeff 0 = 0 ↔ z = 0 := minpoly.coeff_zero_eq_zero hz_int
  have hQz_roots : Q_z.roots = (range d_z).val.map (fun j => z ^ (q ^ j)) := by
    rw [← hPz_map, hroots]
    rfl
  have hQz_nodup : Q_z.roots.Nodup := by
    rw [← hPz_map]
    exact nodup_roots (show P_z.Separable from Algebra.IsSeparable.isSeparable F₀ z).map
  have hPz_map_pr : P_z.map ι₀ = (∏ j ∈ range d_z, (X - C (z ^ ((p ^ r) ^ j)))) :=
    hq_def ▸ hPz_map
  -- Phase 3: characterize `P_z ^ k ∣ g` by the root multiplicity of `z` in `g.map ι₀`.
  refine ⟨d_z, P_z, hd_pos, hd_iff, hPz_mon, hPz_deg, hPz_c0, hPz_map_pr, fun g k hg_mon => ?_⟩
  have hroots_frob : (g.map ι₀).roots.map frobHom = (g.map ι₀).roots :=
    (galoisField_map_iterateFrobenius g).2
  have hcount_orb : ∀ j : ℕ,
      ((g.map ι₀).roots).count (z ^ (q ^ j)) = ((g.map ι₀).roots).count z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : z ^ (q ^ (j + 1)) = frobHom (z ^ (q ^ j)) := by
        rw [hfrob_apply, ← pow_mul, pow_succ]
      rw [hstep, ← hroots_frob, Multiset.count_map_eq_count' frobHom _ frobHom.injective,
        hroots_frob, ih]
  have hdvd_map : P_z ^ k ∣ g ↔ Q_z ^ k ∣ g.map ι₀ := by
    rw [← hPz_map, ← Polynomial.map_pow]
    exact (Polynomial.map_dvd_map ι₀ ι₀.injective (hPz_mon.pow k)).symm
  have hQz_pow_ne : Q_z ^ k ≠ 0 := pow_ne_zero k hQz_mon.ne_zero
  have hg_map_ne : g.map ι₀ ≠ 0 := (hg_mon.map ι₀).ne_zero
  rw [hdvd_map, IsAlgClosed.dvd_iff_roots_le_roots hQz_pow_ne hg_map_ne, roots_pow,
    Multiset.le_iff_count]
  constructor
  · intro hle
    have hz_in : z ∈ Q_z.roots := by
      rw [hQz_roots, Multiset.mem_map]
      exact ⟨0, mem_range.mpr hd_pos, by simp⟩
    have hz_cnt : Q_z.roots.count z = 1 :=
      Multiset.count_eq_one_of_mem hQz_nodup hz_in
    have h := hle z
    rwa [Multiset.count_nsmul, hz_cnt, mul_one] at h
  · intro hk_le w
    rw [Multiset.count_nsmul]
    by_cases hw_mem : w ∈ Q_z.roots
    · have hw_cnt : Q_z.roots.count w = 1 :=
        Multiset.count_eq_one_of_mem hQz_nodup hw_mem
      rw [hw_cnt, mul_one]
      rw [hQz_roots, Multiset.mem_map] at hw_mem
      obtain ⟨j, _, rfl⟩ := hw_mem
      rwa [hcount_orb j]
    · rw [Multiset.count_eq_zero_of_notMem hw_mem, mul_zero]
      exact Nat.zero_le _

/-! ### Carlitz's finite-Euler-product logarithmic-derivative recurrence -/

private theorem algebraMap_trace_galoisField_eq_sum_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (σ : GaloisField p k →ₐ[ZMod p] K) (x : GaloisField p k) :
    algebraMap (ZMod p) K (Algebra.trace (ZMod p) (GaloisField p k) x) =
      ∑ a ∈ range k, (σ x) ^ (p ^ a) := by
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) (GaloisField p k) x
  have hfin : Module.finrank (ZMod p) (GaloisField p k) = k := GaloisField.finrank p (by omega)
  rw [Nat.card_zmod, hfin] at h1
  have h2 := congrArg σ h1
  rw [← σ.comp_algebraMap, RingHom.comp_apply]
  change σ (algebraMap (ZMod p) (GaloisField p k) _) = _
  rw [h2, map_sum]
  exact sum_congr rfl fun a _ => map_pow σ x (p ^ a)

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
  -- Phase 1: construct the multiplicative character `Φ` on monic polynomials via root sums.
  let F₀ := GaloisField p r
  let K_alg := AlgebraicClosure F₀
  let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  have hcard_F₀ : Fintype.card F₀ = p ^ r := card_galoisField hr
  let frobHom : K_alg →+* K_alg := iterateFrobenius K_alg p r
  have hfixed_F₀ := (fixed_pow_eq_image_of_card ι₀ hcard_F₀).2
  have hθ_iter : ∀ (t : ℕ) (w : K_alg), θ (w ^ ((p ^ r) ^ t)) = (θ w) ^ ((p ^ r) ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      intro w
      rw [pow_succ, pow_mul, hθ_frob, iht, ← pow_mul, ← pow_succ]
  have hsum_mem : ∀ g : F₀[X], g.Monic →
      ((g.map ι₀).roots.map θ).sum ∈ Set.range ι₀ := by
    intro g _
    rw [← hfixed_F₀, ← iterateFrobenius_def p r]
    have hroots_frob : (g.map ι₀).roots.map frobHom = (g.map ι₀).roots :=
      (galoisField_map_iterateFrobenius g).2
    change frobHom.toAddMonoidHom (((g.map ι₀).roots.map θ).sum) = _
    rw [AddMonoidHom.map_multiset_sum frobHom.toAddMonoidHom, Multiset.map_map]
    have hcomp : (frobHom.toAddMonoidHom ∘ θ) = (θ ∘ frobHom) :=
      funext fun z => by
        change frobHom (θ z) = θ (frobHom z)
        rw [iterateFrobenius_def, iterateFrobenius_def, hθ_frob]
    rw [hcomp, ← Multiset.map_map, hroots_frob]
  let Φ (g : F₀[X]) : ℂ :=
    if hg : g.Monic then
      if allowZero = false ∧ g.coeff 0 = 0 then 0
      else traceAddChar p F₀ (hsum_mem g hg).choose
    else 0
  have hΦ_one : Φ 1 = 1 := by
    dsimp only [Φ]
    rw [dite_eq_left monic_one, ite_eq_right (fun h => by simp at h)]
    have h0 : (hsum_mem 1 monic_one).choose = 0 := by
      apply ι₀.injective
      rw [(hsum_mem 1 monic_one).choose_spec]
      simp
    rw [h0, (traceAddChar p F₀).map_zero_eq_one]
  have hΦ_spec : ∀ g : F₀[X], g.Monic →
      (allowZero = false ∧ g.coeff 0 = 0 → Φ g = 0) ∧
      ((allowZero = true ∨ g.coeff 0 ≠ 0) →
        ∃ s_F : F₀, ι₀ s_F = ((g.map ι₀).roots.map θ).sum ∧ Φ g = traceAddChar p F₀ s_F) := by
    intro g hg
    refine ⟨fun hcond => ?_, fun hok => ?_⟩
    · dsimp only [Φ]
      rw [dite_eq_left hg, ite_eq_left hcond]
    · have hnot : ¬ (allowZero = false ∧ g.coeff 0 = 0) := by
        rintro ⟨hf, hc0⟩
        rcases hok with ht | hne
        · rw [hf] at ht
          exact Bool.false_ne_true ht
        · exact hne hc0
      refine ⟨(hsum_mem g hg).choose, (hsum_mem g hg).choose_spec, ?_⟩
      dsimp only [Φ]
      rw [dite_eq_left hg, ite_eq_right hnot]
  have hΦ_mul : ∀ g₁ g₂ : F₀[X], g₁.Monic → g₂.Monic → Φ (g₁ * g₂) = Φ g₁ * Φ g₂ := by
    intro g₁ g₂ hg₁ hg₂
    have hg12 : (g₁ * g₂).Monic := hg₁.mul hg₂
    have hc0_mul : (g₁ * g₂).coeff 0 = g₁.coeff 0 * g₂.coeff 0 := mul_coeff_zero g₁ g₂
    by_cases hkill : allowZero = false ∧ (g₁.coeff 0 = 0 ∨ g₂.coeff 0 = 0)
    · have hkill12 : allowZero = false ∧ (g₁ * g₂).coeff 0 = 0 :=
        ⟨hkill.1, by
          rw [hc0_mul, mul_eq_zero]
          exact hkill.2⟩
      rw [(hΦ_spec (g₁ * g₂) hg12).1 hkill12]
      rcases hkill.2 with hc1 | hc2
      · rw [(hΦ_spec g₁ hg₁).1 ⟨hkill.1, hc1⟩, zero_mul]
      · rw [(hΦ_spec g₂ hg₂).1 ⟨hkill.1, hc2⟩, mul_zero]
    · obtain ⟨hok1, hok2, hok12⟩ :
          (allowZero = true ∨ g₁.coeff 0 ≠ 0) ∧
          (allowZero = true ∨ g₂.coeff 0 ≠ 0) ∧
          (allowZero = true ∨ (g₁ * g₂).coeff 0 ≠ 0) := by
        cases h_az : allowZero
        · have hc1 : g₁.coeff 0 ≠ 0 := fun hc => hkill ⟨h_az, Or.inl hc⟩
          have hc2 : g₂.coeff 0 ≠ 0 := fun hc => hkill ⟨h_az, Or.inr hc⟩
          exact ⟨Or.inr hc1, Or.inr hc2, Or.inr (hc0_mul ▸ mul_ne_zero hc1 hc2)⟩
        · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
      obtain ⟨s₁, hs₁, hΦ₁⟩ := (hΦ_spec g₁ hg₁).2 hok1
      obtain ⟨s₂, hs₂, hΦ₂⟩ := (hΦ_spec g₂ hg₂).2 hok2
      obtain ⟨s₁₂, hs₁₂, hΦ₁₂⟩ := (hΦ_spec (g₁ * g₂) hg12).2 hok12
      have hs_add : s₁₂ = s₁ + s₂ := by
        apply ι₀.injective
        rw [ι₀.map_add, hs₁₂, hs₁, hs₂, Polynomial.map_mul,
          roots_mul (mul_ne_zero (hg₁.map ι₀).ne_zero (hg₂.map ι₀).ne_zero),
          Multiset.map_add, Multiset.sum_add]
      rw [hΦ₁₂, hΦ₁, hΦ₂, hs_add, (traceAddChar p F₀).map_add_eq_mul]
  -- Phase 2: define `S_seq m` on the Frobenius fixed points `U_set m` and match extension sums.
  let U_set (m : ℕ) : Finset K_alg := ((X : K_alg[X]) ^ ((p ^ r) ^ m) - X).roots.toFinset
  have hmem_Uset : ∀ {m : ℕ} (_ : 1 ≤ m) (z : K_alg), z ∈ U_set m ↔ z ^ ((p ^ r) ^ m) = z := by
    intro m hm1 z
    have hq_gt1 : 1 < (p ^ r) ^ m := one_lt_pow₀ (hcard_F₀ ▸ Fintype.one_lt_card) (by omega)
    have hp_ne : ((X : K_alg[X]) ^ ((p ^ r) ^ m) - X) ≠ 0 :=
      (monic_X_pow_sub (by
        rw [degree_X]
        exact Nat.cast_lt.mpr hq_gt1)).ne_zero
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def, eval_sub, eval_X_pow, eval_X,
      sub_eq_zero]
  let z_val (m : ℕ) (z : K_alg) : ℂ :=
    if 1 ≤ m ∧ z ^ ((p ^ r) ^ m) = z then
      let pr := frobenius_orbit_poly_props hr (z := z)
      Φ (pr.choose_spec.choose ^ (m / pr.choose))
    else 0
  let S_seq (m : ℕ) : ℂ := ∑ z ∈ U_set m, z_val m z
  have hS_seq_eq : ∀ (m : ℕ), 1 ≤ m →
      ∀ [Fintype (GaloisField p (r * m))] [DecidableEq (GaloisField p (r * m))],
      ∀ (θ_m : GaloisField p (r * m) → GaloisField p (r * m)),
        (∀ x : GaloisField p (r * m),
          (allowZero = true ∨ x ≠ 0) →
            galoisFieldLift p r m (θ_m x) = θ (galoisFieldLift p r m x)) →
        S_seq m = ∑ x : GaloisField p (r * m),
          if allowZero = false ∧ x = 0 then (0 : ℂ)
          else traceAddChar p (GaloisField p (r * m)) (θ_m x) := by
    intro m hm1 instFinEm instDecEm θ_m hθ_m
    let E_m := GaloisField p (r * m)
    let σ_m : E_m →ₐ[ZMod p] K_alg := galoisFieldLift p r m
    have hcard_Em : Fintype.card E_m = (p ^ r) ^ m := by
      rw [← pow_mul, ← Nat.card_eq_fintype_card]
      exact GaloisField.card p (r * m) (by positivity)
    have hU_eq : U_set m = univ.image σ_m.toRingHom :=
      (fixed_pow_eq_image_of_card σ_m.toRingHom hcard_Em).1
    dsimp only [S_seq]
    rw [hU_eq, sum_image (fun _ _ _ _ h => σ_m.injective h)]
    refine sum_congr rfl fun x _ => ?_
    have hzm : (σ_m x) ^ ((p ^ r) ^ m) = σ_m x := by
      rw [← map_pow, ← hcard_Em, FiniteField.pow_card]
    dsimp only [z_val]
    rw [ite_eq_left ⟨hm1, hzm⟩]
    set pr := frobenius_orbit_poly_props hr (z := σ_m x)
    set d_z := pr.choose
    set P_z := pr.choose_spec.choose
    obtain ⟨hd_pos, hd_iff, hPz_mon, _, hPz_c0, hPz_map, _⟩ := pr.choose_spec.choose_spec
    have hd_dvd : d_z ∣ m := (hd_iff m hm1).mp hzm
    have hk_pos : 1 ≤ m / d_z := Nat.div_pos (Nat.le_of_dvd hm1 hd_dvd) hd_pos
    have hpow_mon : (P_z ^ (m / d_z)).Monic := hPz_mon.pow _
    have hpow_c0 : (P_z ^ (m / d_z)).coeff 0 = (P_z.coeff 0) ^ (m / d_z) := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    by_cases hkill : allowZero = false ∧ x = 0
    · rw [ite_eq_left hkill]
      have hz0 : σ_m x = 0 := by rw [hkill.2, map_zero]
      have hc0 : (P_z ^ (m / d_z)).coeff 0 = 0 := by
        rw [hpow_c0, hPz_c0.mpr hz0, zero_pow (by omega)]
      exact (hΦ_spec _ hpow_mon).1 ⟨hkill.1, hc0⟩
    · rw [ite_eq_right hkill]
      obtain ⟨hok_x, hok_P⟩ :
          (allowZero = true ∨ x ≠ 0) ∧ (allowZero = true ∨ (P_z ^ (m / d_z)).coeff 0 ≠ 0) := by
        cases h_az : allowZero
        · have hx_ne : x ≠ 0 := fun hx0 => hkill ⟨h_az, hx0⟩
          have hz_ne : σ_m x ≠ 0 := (map_ne_zero_iff σ_m σ_m.injective).mpr hx_ne
          exact ⟨Or.inr hx_ne, Or.inr (hpow_c0 ▸ pow_ne_zero _ (mt hPz_c0.mp hz_ne))⟩
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
      obtain ⟨s_F, hs_F, hΦ_eq⟩ := (hΦ_spec _ hpow_mon).2 hok_P
      rw [hΦ_eq]
      dsimp only [traceAddChar]
      simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
      congr 1
      apply (algebraMap (ZMod p) K_alg).injective
      have htr_F₀ :=
        algebraMap_trace_galoisField_eq_sum_pow hr (IsScalarTower.toAlgHom (ZMod p) F₀ K_alg) s_F
      have htr_Em := algebraMap_trace_galoisField_eq_sum_pow (Nat.mul_pos hr hm1) σ_m (θ_m x)
      have hsF_sum : ι₀ s_F = ∑ j ∈ range m, (θ (σ_m x)) ^ ((p ^ r) ^ j) := by
        let Q_z : K_alg[X] := ∏ j ∈ range d_z, (X - C ((σ_m x) ^ ((p ^ r) ^ j)))
        have hQ_mon : Q_z.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
        have hQ_roots : Q_z.roots = (range d_z).val.map (fun j => (σ_m x) ^ ((p ^ r) ^ j)) := by
          dsimp only [Q_z]
          rw [roots_prod _ _ hQ_mon.ne_zero]
          simp only [roots_X_sub_C, Multiset.bind_singleton]
        rw [hs_F, Polynomial.map_pow, hPz_map]
        change (((Q_z ^ (m / d_z)).roots.map θ).sum) = _
        rw [roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, hQ_roots, Multiset.map_map]
        change (m / d_z) • (∑ j ∈ range d_z, θ ((σ_m x) ^ ((p ^ r) ^ j))) = _
        simp_rw [hθ_iter]
        have hrange_eq : range m = range (d_z * (m / d_z)) :=
          congrArg range (Nat.mul_div_cancel' hd_dvd).symm
        conv_rhs => rw [hrange_eq, sum_range_mul_add d_z (m / d_z)]
        have hper_d : (σ_m x) ^ ((p ^ r) ^ d_z) = σ_m x := (hd_iff d_z hd_pos).mpr dvd_rfl
        have hblock : ∀ k ∈ range d_z,
            (∑ j ∈ range (m / d_z), (θ (σ_m x)) ^ ((p ^ r) ^ (d_z * j + k))) =
              (m / d_z) • ((θ (σ_m x)) ^ ((p ^ r) ^ k)) := by
          intro k _
          have h1 : ∀ j ∈ range (m / d_z),
              (θ (σ_m x)) ^ ((p ^ r) ^ (d_z * j + k)) = (θ (σ_m x)) ^ ((p ^ r) ^ k) := by
            intro j _
            rw [← hθ_iter, ← hθ_iter, pow_add, pow_mul, pow_mul (p ^ r) d_z j,
              pow_pow_eq_self hper_d j]
          rw [sum_congr rfl h1, sum_const, card_range]
        rw [sum_congr rfl hblock, ← smul_sum]
      rw [htr_F₀, htr_Em]
      change (∑ a ∈ range r, (ι₀ s_F) ^ p ^ a) = _
      rw [hsF_sum, sum_range_mul_add r m]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_pow_char_pow]
      refine sum_congr rfl fun j _ => ?_
      rw [hθ_m x hok_x, ← pow_mul, ← pow_mul, ← pow_add]
  -- Phase 3: double-count root multiplicities over `monicDegFinset F₀ n` for the recurrence.
  refine ⟨Φ, S_seq, hΦ_one, hΦ_spec, hΦ_mul, hS_seq_eq, fun n _ => ?_⟩
  let U_all : Finset K_alg := (Ico 1 (n + 1)).biUnion U_set
  have hroot_in_Uall : ∀ g ∈ monicDegFinset F₀ n, ∀ z ∈ (g.map ι₀).roots, z ∈ U_all := by
    intro g hg z hz
    obtain ⟨hg_mon, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
    have hz_int : IsIntegral F₀ z := by
      refine ⟨g, hg_mon, ?_⟩
      rw [← eval_map]
      exact isRoot_of_mem_roots hz
    let P_min := minpoly F₀ z
    have hP_dvd : P_min ∣ g := by
      refine minpoly.dvd F₀ z ?_
      rw [← eval_map_algebraMap]
      exact isRoot_of_mem_roots hz
    have hP_pos : 1 ≤ P_min.natDegree := minpoly.natDegree_pos hz_int
    have hP_le_n : P_min.natDegree ≤ n :=
      (natDegree_le_of_dvd hP_dvd hg_mon.ne_zero).trans_eq hg_deg
    let m := P_min.natDegree
    let L_sub := IntermediateField.adjoin F₀ ({z} : Set K_alg)
    have hfin_L : Module.finrank F₀ L_sub = m := IntermediateField.adjoin.finrank hz_int
    have : Module.Finite F₀ L_sub :=
      Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F₀ L_sub)
    have hnat_L : Nat.card L_sub = (p ^ r) ^ m := by
      rw [Module.natCard_eq_pow_finrank (K := F₀) (V := L_sub),
        Nat.card_eq_fintype_card, hcard_F₀, hfin_L]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have : Finite L_sub := Nat.finite_of_card_ne_zero (by
      rw [hnat_L]
      positivity)
    let _ : Fintype L_sub := Fintype.ofFinite L_sub
    have hcard_L : Fintype.card L_sub = (p ^ r) ^ m := by
      rw [← Nat.card_eq_fintype_card, hnat_L]
    let z_L : L_sub := ⟨z, IntermediateField.subset_adjoin F₀ ({z} : Set K_alg) rfl⟩
    have hz_pow : z ^ ((p ^ r) ^ m) = z := by
      have hL := FiniteField.pow_card z_L
      rw [hcard_L] at hL
      exact congrArg Subtype.val hL
    rw [mem_biUnion]
    exact ⟨m, mem_Ico.mpr ⟨hP_pos, by omega⟩, (hmem_Uset hP_pos z).mpr hz_pow⟩
  have hlhs_count :
      (n : ℂ) * monicDegSum Φ n =
        ∑ z ∈ U_all, ∑ k ∈ Ico 1 (n + 1),
          ∑ g ∈ (monicDegFinset F₀ n).filter (fun g =>
              k ≤ ((g.map ι₀).roots).count z), Φ g := by
    dsimp only [monicDegSum]
    rw [mul_sum]
    have hper_g : ∀ g ∈ monicDegFinset F₀ n,
        (n : ℂ) * Φ g = ∑ z ∈ U_all, (((g.map ι₀).roots.count z : ℕ) : ℂ) * Φ g := by
      intro g hg
      obtain ⟨_, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
      rw [← sum_mul]
      congr 1
      rw [← Nat.cast_sum]
      congr 1
      have hcard_roots : ((g.map ι₀).roots).card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective ι₀.injective, hg_deg]
      conv_lhs => rw [← hcard_roots, ← Multiset.toFinset_sum_count_eq ((g.map ι₀).roots)]
      refine sum_subset
        (fun z hz => hroot_in_Uall g hg z (Multiset.mem_toFinset.mp hz))
        (fun z _ hz => Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz))
    rw [sum_congr rfl hper_g, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have htele_cnt : ∀ g ∈ monicDegFinset F₀ n,
        (((g.map ι₀).roots.count z : ℕ) : ℂ) * Φ g =
          ∑ k ∈ Ico 1 (n + 1), if k ≤ ((g.map ι₀).roots).count z then Φ g else 0 := by
      intro g hg
      obtain ⟨_, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
      have hcnt_le : ((g.map ι₀).roots).count z ≤ n :=
        (Multiset.count_le_card _ _).trans_eq (by
          rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective ι₀.injective,
            hg_deg])
      have hfilt_eq : (Ico 1 (n + 1)).filter (fun k => k ≤ ((g.map ι₀).roots).count z) =
          Ico 1 (((g.map ι₀).roots).count z + 1) := by
        ext k
        simp only [mem_filter, mem_Ico]
        omega
      rw [sum_ite, sum_const_zero, add_zero, hfilt_eq, sum_const, Nat.card_Ico,
        Nat.add_sub_cancel, nsmul_eq_mul]
    rw [sum_congr rfl htele_cnt, sum_comm]
    exact sum_congr rfl fun k _ => (sum_filter _ _).symm
  -- Phase 4: exchange `(z, k, m) ↦ (m, z, k)` and collapse the unique `k = m / d_z`.
  rw [hlhs_count]
  have hcongr_z : ∀ z ∈ U_all,
      (∑ k ∈ Ico 1 (n + 1),
          ∑ g ∈ (monicDegFinset F₀ n).filter (fun g => k ≤ ((g.map ι₀).roots).count z), Φ g) =
        ∑ m ∈ Ico 1 (n + 1), if z ∈ U_set m then z_val m z * monicDegSum Φ (n - m) else 0 := by
    intro z _
    set pr := frobenius_orbit_poly_props hr (z := z)
    set d_z := pr.choose
    set P_z := pr.choose_spec.choose
    obtain ⟨hd_pos, hd_iff, hPz_mon, hPz_deg, _, _, hPz_dvd⟩ := pr.choose_spec.choose_spec
    have hinner_zk : ∀ k ∈ Ico 1 (n + 1),
        (∑ g ∈ (monicDegFinset F₀ n).filter (fun g => k ≤ ((g.map ι₀).roots).count z), Φ g) =
          ∑ m ∈ Ico 1 (n + 1),
            if z ∈ U_set m ∧ k * d_z = m then z_val m z * monicDegSum Φ (n - m) else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
      by_cases hm_le : k * d_z ≤ n
      · have hm_pos : 1 ≤ k * d_z := Nat.mul_pos hk1 hd_pos
        rw [sum_eq_single (k * d_z)]
        · have hzm_p : z ^ ((p ^ r) ^ (k * d_z)) = z :=
            (hd_iff (k * d_z) hm_pos).mpr ⟨k, (Nat.mul_comm _ _).symm⟩
          have hz_in_m : z ∈ U_set (k * d_z) := (hmem_Uset hm_pos z).mpr hzm_p
          rw [ite_eq_left ⟨hz_in_m, rfl⟩]
          have hzval_eq : z_val (k * d_z) z = Φ (P_z ^ k) := by
            dsimp only [z_val]
            rw [ite_eq_left ⟨hm_pos, hzm_p⟩]
            change Φ (P_z ^ (k * d_z / d_z)) = Φ (P_z ^ k)
            rw [Nat.mul_div_cancel k hd_pos]
          rw [hzval_eq]
          dsimp only [monicDegSum]
          rw [mul_sum]
          symm
          refine sum_bij (fun h _ => P_z ^ k * h) ?_ ?_ ?_ ?_
          · intro h hh
            obtain ⟨hh_mon, hh_deg⟩ := mem_monicDegFinset_iff.mp hh
            have hg_mon : (P_z ^ k * h).Monic := (hPz_mon.pow k).mul hh_mon
            have hg_deg : (P_z ^ k * h).natDegree = n := by
              rw [natDegree_mul (hPz_mon.pow k).ne_zero hh_mon.ne_zero,
                natDegree_pow, hPz_deg, hh_deg]
              dsimp only [d_z] at hm_le ⊢
              omega
            rw [mem_filter, mem_monicDegFinset_iff]
            exact ⟨⟨hg_mon, hg_deg⟩, (hPz_dvd _ k hg_mon).mp ⟨h, rfl⟩⟩
          · intro h₁ _ h₂ _ heq
            exact mul_left_cancel₀ (hPz_mon.pow k).ne_zero heq
          · intro g hg
            rw [mem_filter, mem_monicDegFinset_iff] at hg
            obtain ⟨⟨hg_mon, hg_deg⟩, hcnt⟩ := hg
            obtain ⟨h, rfl⟩ := (hPz_dvd g k hg_mon).mpr hcnt
            have hh_ne : h ≠ 0 := right_ne_zero_of_mul hg_mon.ne_zero
            have hh_mon : h.Monic := by
              rw [Monic]
              have hlc : (P_z ^ k).leadingCoeff * h.leadingCoeff = 1 := by
                rw [← leadingCoeff_mul]
                exact hg_mon.leadingCoeff
              rwa [(hPz_mon.pow k).leadingCoeff, one_mul] at hlc
            have hh_deg : h.natDegree = n - k * d_z := by
              rw [natDegree_mul (hPz_mon.pow k).ne_zero hh_ne, natDegree_pow, hPz_deg] at hg_deg
              dsimp only [d_z] at hg_deg ⊢
              omega
            exact ⟨h, mem_monicDegFinset_iff.mpr ⟨hh_mon, hh_deg⟩, rfl⟩
          · intro h hh
            exact (hΦ_mul (P_z ^ k) h (hPz_mon.pow k) (mem_monicDegFinset_iff.mp hh).1).symm
        · intro m _ hm_ne
          exact ite_eq_right fun h => hm_ne h.2.symm
        · intro hnot
          exact absurd (mem_Ico.mpr ⟨hm_pos, by omega⟩) hnot
      · have hzero_lhs :
            (∑ g ∈ (monicDegFinset F₀ n).filter (fun g => k ≤ ((g.map ι₀).roots).count z), Φ g) =
              0 := by
          refine sum_eq_zero fun g hg => ?_
          exfalso
          rw [mem_filter, mem_monicDegFinset_iff] at hg
          have hle := (natDegree_le_of_dvd ((hPz_dvd g k hg.1.1).mpr hg.2) hg.1.1.ne_zero).trans_eq
            hg.1.2
          rw [natDegree_pow, hPz_deg] at hle
          exact hm_le hle
        rw [hzero_lhs, eq_comm]
        refine sum_eq_zero fun m hm => ite_eq_right fun h => ?_
        have := (mem_Ico.mp hm).2
        omega
    rw [sum_congr rfl hinner_zk, sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
    have hm_le_n : m ≤ n := by
      have := (mem_Ico.mp hm).2
      omega
    by_cases hzm : z ∈ U_set m
    · rw [ite_eq_left hzm]
      have hdvd : d_z ∣ m := (hd_iff m hm1).mp ((hmem_Uset hm1 z).mp hzm)
      let k₀ := m / d_z
      have hk₀_pos : 1 ≤ k₀ := Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hd_pos
      have hk₀_le : k₀ ≤ n := (Nat.div_le_self m d_z).trans hm_le_n
      rw [sum_eq_single k₀]
      · exact ite_eq_left ⟨hzm, Nat.div_mul_cancel hdvd⟩
      · intro k _ hk_ne
        refine ite_eq_right fun ⟨_, hkm⟩ => hk_ne ?_
        dsimp only [k₀]
        rw [← hkm, Nat.mul_div_cancel _ hd_pos]
      · intro hnot
        exact absurd (mem_Ico.mpr ⟨hk₀_pos, by omega⟩) hnot
    · rw [ite_eq_right hzm]
      exact sum_eq_zero fun k _ => ite_eq_right fun h => hzm h.1
  rw [sum_congr rfl hcongr_z, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hsub_m : U_set m ⊆ U_all := subset_biUnion_of_mem U_set hm
  rw [sum_ite, sum_const_zero, add_zero, ← sum_mul]
  have hfilt_U : U_all.filter (· ∈ U_set m) = U_set m := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub_m h, h⟩⟩
  rw [hfilt_U]

end Cslib.NumberTheory
