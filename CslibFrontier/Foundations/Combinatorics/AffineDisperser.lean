/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.IndependentSources
public import CslibFrontier.Foundations.LinearAlgebra.PivotSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import CslibFrontier.Tactic.FinsetCard
import Mathlib.FieldTheory.Finite.Basic

/-!
# Affine dispersers from subspace polynomials

Let `F` be a finite field with `2 ^ n` elements and `μ ∈ F` nonzero. Ben-Sasson and Kopparty's
function on `r` blocks [BenSassonKopparty2012, Theorem 7.3] is
`f(x) = Tr (μ ∑_{|I| = t} ∏_{i ∈ I} xᵢ ^ (2 ^ (r + 1 - i) - 1))`, the trace of the `t`-th elementary
symmetric polynomial of the powers `xᵢ ^ (2 ^ (r + 1 - i) - 1)` (blocks numbered from `0`).
It is nonconstant on every `𝔽₂`-affine subspace `A ⊆ Fʳ` of large dimension.

Ben-Sasson and Kopparty take `n` prime, so that `𝔽₂` is the only proper subfield of `F`. We prove
the theorem for every `F` whose proper subfields have at most `2 ^ s` elements, replacing their
threshold `r + 1` on the dimensions of the useful blocks by `M = max (r + 1) s`: `f` is
nonconstant on every affine `A` with `dim A > r M + r (r + 1) + n t + ⌊n r / t⌋`. Composite
degrees `n` with no small proper divisors keep `s` small while allowing explicit field arithmetic.

The proof: let `Yᵢ` be the pivot spaces of the direction of `A` and lift a basis of each to vectors
of `A`'s direction vanishing below their block. Averaging gives `t` blocks `I₀` with `dᵢ > M` and
`∑_{I₀} (dᵢ - kᵢ) > n`, `kᵢ = r + 1 - i`. Summing `f` over the cube spanned by `kᵢ` lifted
directions in each block `i ∈ I₀` expands every term `∏_{j ∈ J} xⱼ ^ (2 ^ kⱼ - 1)` into covering
assignments of factors to directions (`Cslib.sum_cube_prod_affine`). Because `kᵢ` decreases
strictly, a weighting argument [BenSassonKopparty2012, Claim 7.4] shows that only `J = I₀`
survives, where block-triangularity turns the sum into `∏_{I₀} Δ(uᵢ)` of Moore determinants. The
independent-sources theorem (`exists_trace_mul_prod_det_mooreMatrix_ne_zero`) chooses the `uᵢ` so
that its trace is nonzero, while a constant function would have zero cube sum.

## Main definitions

* `Cslib.AffineDisperser.traceSym`: Ben-Sasson and Kopparty's symmetric-power function;
  `Cslib.AffineDisperser.traceSym_eq_esymm` writes it with `Multiset.esymm`.

## Main results

* `Cslib.AffineDisperser.eq_of_covering`: the weighting argument [BenSassonKopparty2012,
  Claim 7.4].
* `Cslib.AffineDisperser.exists_traceSym_ne`: `traceSym` is nonconstant on affine subspaces of
  dimension greater than `r * max (r + 1) s + r * (r + 1) + n * t + n * r / t`.

## References

* [E. Ben-Sasson, S. Kopparty, *Affine dispersers from subspace polynomials*][BenSassonKopparty2012]
-/

@[expose] public section

namespace Cslib.AffineDisperser

open Module

private theorem sum_sigma_one_div_eq_card {r : ℕ} {k : Fin r → ℕ} (hk0 : ∀ i, 0 < k i)
    (S : Finset (Fin r)) :
    ∑ v : (Σ i : S, Fin (k i)), (1 / (k v.1 : ℚ)) = S.card := by
  rw [Fintype.sum_sigma]
  simp [fun i : S => mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).2 (hk0 i).ne')]

/-- **Covering assignments respect blocks** [BenSassonKopparty2012, Claim 7.4]. Blocks `i < r`
carry `k i` slots, with `k` strictly decreasing and positive. Let `I, J` be sets of `t` blocks and
`ℓ` an assignment of the slots of `J` to the slots of `I` (or to nothing) that covers every slot of
`I` and never sends a slot to a higher block. Then `J = I`. -/
theorem eq_of_covering {r : ℕ} (k : Fin r → ℕ) (hk : StrictAnti k) (hk0 : ∀ i, 0 < k i)
    (I J : Finset (Fin r)) (hcard : J.card = I.card)
    (ℓ : (Σ j : J, Fin (k j)) → Option (Σ i : I, Fin (k i)))
    (hcov : ∀ v, ∃ p, ℓ p = some v) (hmono : ∀ p v, ℓ p = some v → (v.1 : Fin r) ≤ p.1) :
    J = I := by
  classical
  choose sec hsec using hcov
  let w : Fin r → ℚ := fun i => 1 / (k i : ℚ)
  have hsec_inj : Function.Injective sec := fun v v' h =>
    Option.some_injective _ ((hsec v).symm.trans ((congrArg ℓ h).trans (hsec v')))
  have hle : ∀ v, w v.1 ≤ w (sec v).1 := fun v =>
    one_div_le_one_div_of_le (Nat.cast_pos.2 (hk0 _))
      (Nat.cast_le.2 (hk.antitone (hmono (sec v) v (hsec v))))
  have hsum : ∑ v : (Σ i : I, Fin (k i)), w v.1 = ∑ v, w (sec v).1 := le_antisymm
    (Finset.sum_le_sum fun v _ => hle v) <| by
      have h2 : ∑ v, w (sec v).1 ≤ ∑ p : (Σ j : J, Fin (k j)), w p.1 := by
        rw [← Finset.sum_image (f := fun p : (Σ j : J, Fin (k j)) => w p.1)
          fun _ _ _ _ h => hsec_inj h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
      linarith [sum_sigma_one_div_eq_card hk0 I, sum_sigma_one_div_eq_card hk0 J,
        show (J.card : ℚ) = I.card by exact_mod_cast hcard]
  have heq := (Finset.sum_eq_sum_iff_of_le fun v _ => hle v).1 hsum
  refine (Finset.eq_of_subset_of_card_le (fun i hi => ?_) hcard.le).symm
  have hwi := heq ⟨⟨i, hi⟩, ⟨0, hk0 i⟩⟩ (Finset.mem_univ _)
  rw [hk.injective (show k i = k (sec ⟨⟨i, hi⟩, ⟨0, hk0 i⟩⟩).1 by
    simpa only [w, one_div, inv_inj, Nat.cast_inj] using hwi)]
  exact (sec ⟨⟨i, hi⟩, ⟨0, hk0 i⟩⟩).1.property

/-- **Averaging**: some `t`-element subset `I` of `S` carries at least a `t / |S|` share of
`∑_{i ∈ S} d i`. -/
theorem exists_subset_card_eq_mul_sum_le {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    {t : ℕ} (ht : t ≤ S.card) :
    ∃ I ⊆ S, I.card = t ∧ t * ∑ i ∈ S, d i ≤ S.card * ∑ i ∈ I, d i := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (S.powersetCard t) (fun I => ∑ i ∈ I, d i)
    (Finset.powersetCard_nonempty.2 ht)
  obtain ⟨hIS, hIcard⟩ := Finset.mem_powersetCard.1 hI
  refine ⟨I, hIS, hIcard, ?_⟩
  have hex : ∀ i ∈ I, ∀ j ∈ S \ I, d j ≤ d i := fun i hi j hj => by
    rw [Finset.mem_sdiff] at hj
    have hjI : j ∉ I.erase i := fun h => hj.2 (Finset.mem_of_mem_erase h)
    have hle := hmax (insert j (I.erase i)) (Finset.mem_powersetCard.2
      ⟨Finset.insert_subset hj.1 ((Finset.erase_subset _ _).trans hIS), by finset_card⟩)
    rw [Finset.sum_insert hjI, ← Finset.add_sum_erase I d hi] at hle
    omega
  have h1 : t * ∑ j ∈ S \ I, d j ≤ (S \ I).card * ∑ i ∈ I, d i := by
    simpa [Finset.mul_sum, hIcard] using
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => hex i hi j hj
  rw [← Finset.sum_sdiff hIS, ← Finset.card_sdiff_add_card_eq_card hIS, hIcard, mul_add, add_mul]
  omega

/-- **Good blocks for the disperser**: when `∑ i, d i` exceeds the threshold, there is a
`t`-element set `I₀` of blocks with `M < d i` and `n < ∑ i ∈ I₀, (d i - (r + 1 - i))`. -/
private theorem exists_subset_card_eq_sum_sub_gt {n r M t : ℕ} {d : Fin r → ℕ}
    (hdn : ∀ i, d i ≤ n) (ht : 0 < t) (hM : r + 1 ≤ M)
    (hsum : r * M + r * (r + 1) + n * t + n * r / t < ∑ i, d i) :
    ∃ I₀ : Finset (Fin r), I₀.card = t ∧ (∀ i ∈ I₀, M < d i) ∧
      n < ∑ i ∈ I₀, (d i - (r + 1 - (i : ℕ))) := by
  classical
  have h2 : n * r < t * (n * r / t + 1) := Nat.lt_mul_div_succ (n * r) ht
  generalize n * r / t = q at hsum h2
  let S := Finset.univ.filter fun i => M < d i
  have hS : ∑ i, d i ≤ r * M + ∑ i ∈ S, d i := by
    have hsmall : ∑ i ∈ Finset.univ.filter (fun i => ¬ M < d i), d i ≤ r * M :=
      (Finset.sum_le_sum fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2).trans <| by
        simpa using Nat.mul_le_mul_right M
          (Finset.card_filter_le (Finset.univ : Finset (Fin r)) (fun i => ¬ M < d i))
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => M < d i) d
    change ∑ i ∈ S, d i + _ = _ at hsplit
    omega
  have hSr : S.card ≤ r := by simpa using Finset.card_filter_le Finset.univ fun i => M < d i
  have hSn : ∑ i ∈ S, d i ≤ S.card * n := (Finset.sum_le_sum fun i _ => hdn i).trans (by simp)
  obtain ⟨I₀, hI₀S, hI₀card, hI₀sum⟩ :=
    exists_subset_card_eq_mul_sum_le S d (t := t) (by_contra fun _ => by nlinarith)
  have hI₀big : ∀ i ∈ I₀, M < d i := fun i hi => (Finset.mem_filter.1 (hI₀S hi)).2
  refine ⟨I₀, hI₀card, hI₀big, ?_⟩
  have h4 := (Nat.mul_le_mul_left t
    (show r * (r + 1) + (q + 1) ≤ ∑ i ∈ S, d i by omega)).trans
    (hI₀sum.trans (Nat.mul_le_mul_right _ hSr))
  have hX : t * (r + 1) + n < ∑ i ∈ I₀, d i := Nat.lt_of_mul_lt_mul_left (a := r) (by linarith)
  have hsplit :
      ∑ i ∈ I₀, (d i - (r + 1 - (i : ℕ))) + ∑ i ∈ I₀, (r + 1 - (i : ℕ)) = ∑ i ∈ I₀, d i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      Nat.sub_add_cancel ((Nat.sub_le (r + 1) i).trans (hM.trans (hI₀big i hi).le))
  have hk : ∑ i ∈ I₀, (r + 1 - (i : ℕ)) ≤ t * (r + 1) :=
    (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans (by simp [hI₀card])
  omega

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- **Ben-Sasson and Kopparty's symmetric-power function** on `r` blocks of a field `F`
[BenSassonKopparty2012, Theorem 7.3]: the trace of `μ` times the `t`-th elementary symmetric
polynomial of `xᵢ ^ (2 ^ (r + 1 - i) - 1)`, blocks numbered from `0`. -/
noncomputable def traceSym (μ : F) (r t : ℕ) (x : Fin r → F) : ZMod 2 :=
  Algebra.trace (ZMod 2) F
    (μ * ∑ I ∈ Finset.univ.powersetCard t, ∏ i ∈ I, x i ^ (2 ^ (r + 1 - i) - 1))

omit [Finite F] in
/-- `traceSym` is the trace of `μ` times the `t`-th elementary symmetric function
(`Multiset.esymm`) of the powers `xᵢ ^ (2 ^ (r + 1 - i) - 1)`. -/
theorem traceSym_eq_esymm (μ : F) (r t : ℕ) (x : Fin r → F) :
    traceSym μ r t x = Algebra.trace (ZMod 2) F
      (μ * (Finset.univ.val.map fun i : Fin r => x i ^ (2 ^ (r + 1 - i) - 1)).esymm t) := by
  rw [traceSym, Finset.esymm_map_val]

omit [Finite F] in
/-- On an `𝔽₂`-affine cube `(∑ q, c q • w q) +ᵥ γ`, the product
`∏ j ∈ J, x c j ^ (2 ^ (r + 1 - j) - 1)` factors into a product of affine forms over the slots
`Σ j : J, Fin (r + 1 - j)`. -/
private theorem prod_pow_two_pow_sub_one_affine {r : ℕ} {κ : Type*} [Fintype κ]
    (w : κ → Fin r → F) (γ : Fin r → F) (J : Finset (Fin r)) (c : κ → ZMod 2) :
    ∏ j ∈ J, (((∑ q : κ, c q • w q) +ᵥ γ) j) ^ (2 ^ (r + 1 - (j : ℕ)) - 1) =
      ∏ p : (Σ j : J, Fin (r + 1 - (j.val : ℕ))), ((γ p.1) ^ 2 ^ (p.2 : ℕ) +
        ∑ q : κ, c q • (w q p.1 ^ 2 ^ (p.2 : ℕ))) := by
  -- the product of the powers of the coordinates, as a product of affine forms
  rw [← Finset.prod_coe_sort J, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_two_pow_sub_one_eq_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [vadd_eq_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rw [add_comm, add_pow_char_pow, sum_pow_char_pow]
  simp_rw [smul_pow, ZMod.pow_card_pow]

omit [Finite F] in
/-- Summing `traceSym μ r t` over the affine cube spanned by a block-triangular family `v` indexed
by `I₀` kills every `t`-subset `J ≠ I₀` and evaluates the `I₀` term to the product of Moore
determinants along the diagonal `u`. -/
private theorem sum_cube_traceSym_eq {r t : ℕ} (μ : F) {I₀ : Finset (Fin r)} (hI₀card : I₀.card = t)
    (u : (i : I₀) → Fin (r + 1 - (i.val : ℕ)) → F)
    (v : (i : I₀) → Fin (r + 1 - (i.val : ℕ)) → Fin r → F)
    (hvlow : ∀ (i : I₀) (l : Fin (r + 1 - (i.val : ℕ))) (j : Fin r), j < i.val → v i l j = 0)
    (hvdiag : ∀ (i : I₀) (l : Fin (r + 1 - (i.val : ℕ))), v i l i.val = u i l)
    (γ : Fin r → F) :
    ∑ c : (Σ i : I₀, Fin (r + 1 - (i.val : ℕ))) → ZMod 2,
      traceSym μ r t ((∑ q, c q • v q.1 q.2) +ᵥ γ) =
        Algebra.trace (ZMod 2) F (μ * ∏ i : I₀, (mooreMatrix (u i)).det) := by
  classical
  simp only [traceSym]
  rw [← map_sum, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_eq_single_of_mem I₀ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hI₀card⟩)]
  · simp_rw [prod_pow_two_pow_sub_one_affine
      (fun q : (Σ i : I₀, Fin (r + 1 - (i.val : ℕ))) => v q.1 q.2) γ I₀]
    rw [Cslib.sum_cube_prod_affine_eq_permanent,
      ← Cslib.ForMathlib.Matrix.det_eq_permanent_of_charTwo, ← Matrix.det_transpose]
    have hblock :
        (Matrix.of fun p q : (Σ i : I₀, Fin (r + 1 - (i.val : ℕ))) =>
          v q.1 q.2 p.1 ^ 2 ^ (p.2 : ℕ)).transpose.BlockTriangular Sigma.fst := fun q p hpq => by
      simp only [Matrix.transpose_apply, Matrix.of_apply, hvlow q.1 q.2 _ hpq,
        zero_pow (pow_ne_zero _ two_ne_zero)]
    rw [hblock.det_fintype]
    refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun i _ => ?_))
    rw [← Matrix.det_reindex_self (Equiv.sigmaSubtype i)]
    exact congrArg Matrix.det (Matrix.ext fun l m => congrArg (· ^ 2 ^ (m : ℕ)) (hvdiag i l))
  · intro J hJ hJI
    simp_rw [prod_pow_two_pow_sub_one_affine
      (fun q : (Σ i : I₀, Fin (r + 1 - (i.val : ℕ))) => v q.1 q.2) γ J]
    refine Cslib.sum_cube_prod_affine_eq_zero _ _ fun ℓ hcov => ?_
    by_contra hall
    push Not at hall
    exact hJI (eq_of_covering (fun i => r + 1 - i)
      (fun i j hij => Nat.sub_lt_sub_left (by omega) hij)
      (fun i => by omega) I₀ J ((Finset.mem_powersetCard.1 hJ).2.trans hI₀card.symm) ℓ hcov
      fun p q hpq => not_lt.1 fun hlt => hall p q hpq
        (by rw [hvlow q.1 q.2 _ hlt, zero_pow (pow_ne_zero _ two_ne_zero)]))

/-- **Affine dispersers from subspace polynomials** [BenSassonKopparty2012, Theorem 7.3], for
fields whose proper subfields have at most `2 ^ s` elements: if `μ ≠ 0` and `0 < t`, then
`traceSym μ r t` is nonconstant on every `𝔽₂`-affine subspace `A` of `Fʳ` of dimension greater
than `r * max (r + 1) s + r * (r + 1) + n * t + n * r / t`, where `F` has `2 ^ n` elements.

No relation between `n`, `r` and `t` is assumed: the summand `r * (r + 1)` replaces the
hypothesis `n * t ≥ r * (r + 1)` of the paper. For prime `n` one may take `s = 1`, and the bound
is then `2 r (r + 1) + n t + ⌊n r / t⌋`, at most `r (r + 1)` above the paper's. -/
theorem exists_traceSym_ne {n s r t : ℕ} (hn : finrank (ZMod 2) F = n)
    (hs : ∀ K : Subfield F, K ≠ ⊤ → Nat.card K ≤ 2 ^ s) {μ : F} (hμ : μ ≠ 0) (ht : 0 < t)
    (A : AffineSubspace (ZMod 2) (Fin r → F))
    (hA : r * max (r + 1) s + r * (r + 1) + n * t + n * r / t <
      finrank (ZMod 2) A.direction) :
    ∃ x ∈ A, ∃ y ∈ A, traceSym μ r t x ≠ traceSym μ r t y := by
  classical
  cases nonempty_fintype F
  let Y := pivotSpace A.direction
  let k : Fin r → ℕ := fun i => r + 1 - i
  obtain ⟨I₀, hI₀card, hI₀big, hI₀⟩ := exists_subset_card_eq_sum_sub_gt
    (d := fun i => finrank (ZMod 2) (Y i)) (fun i => hn ▸ Submodule.finrank_le _) ht
    (le_max_left _ _) ((sum_finrank_pivotSpace A.direction).symm ▸ hA)
  have hI₀ne : I₀.Nonempty := Finset.card_pos.1 (hI₀card ▸ ht)
  obtain ⟨u, huY, hu⟩ := exists_trace_mul_prod_det_mooreMatrix_ne_zero (ι := I₀) hn hs
    (fun i => Y i) (fun i => k i)
    (fun i => by dsimp only [k]; omega)
    (fun i => ((Nat.sub_le _ _).trans (le_max_left _ _)).trans_lt (hI₀big i i.property))
    (fun i => (le_max_right _ _).trans_lt (hI₀big i i.property))
    ⟨hI₀ne.choose, hI₀ne.choose_spec⟩
    ((Finset.sum_coe_sort I₀ fun i => finrank (ZMod 2) (Y i) - k i).symm ▸
      hI₀.trans_le (Nat.le_add_left _ _)) hμ
  choose v hvA hvlow hvdiag using
    fun (i : I₀) (l : Fin (k i)) => mem_pivotSpace.1 (huY i l)
  obtain ⟨γ, hγ⟩ := (AffineSubspace.nonempty_iff_ne_bot A).2 fun h => by
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hA
    exact Nat.not_lt_zero _ hA
  let κ := Σ i : I₀, Fin (k i)
  by_contra hcon
  push Not at hcon
  have hκ : 0 < Fintype.card κ :=
    Fintype.card_pos_iff.2 ⟨⟨⟨_, hI₀ne.choose_spec⟩, ⟨0, by dsimp only [k]; omega⟩⟩⟩
  refine hu ((sum_cube_traceSym_eq μ hI₀card u v hvlow hvdiag γ).symm.trans ?_)
  rw [Finset.sum_congr rfl fun c _ => hcon _
      (AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hvA _ _)) hγ) _ hγ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
    show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_pow hκ.ne', zero_mul]

end Cslib.AffineDisperser
