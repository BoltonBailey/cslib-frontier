/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Hamming

/-!
# Characteristic-2 Additive-Subspace Reed–Solomon Folding Chains

Constructs arbitrary-depth `2`-to-`1` additive-subspace folding chains over fields of
characteristic `2` (`Char2FoldChain`, `exists_char2FoldChain`) using the additive linearized
quadratic map `q_γ(x) = x (x + γ)` and canonical `Cslib.Code.reedSolomon` codes, together with
probability-`1` honest-prover completeness (`honestProver_accepts_of_forwardFold`) for any
foldable code family whose codes are closed under forward folding.

Each folding step maps an `𝔽₂`-subspace `V ≤ F` of dimension `d + 1` onto `V' = q_γ(V)` of
dimension `d` with explicit `2`-to-`1` fiber bijection `V ≃ V' × Fin 2` and invertible `2 × 2`
butterfly preserving `Cslib.Code.reedSolomon` degree bounds under both unfolding (`D ↦ 2 * D`) and
forward folding (`2 * D ↦ D`).

Instantiates the abstract foldable-code IOPP framework (`FoldableCodeFamily`) constructively in
characteristic `2` over `F = GaloisField 2 m` for every depth `k ≥ 1` and extension degree
`m ≥ k + 5` (`nonVacuity_beyondUnique_foldable_family`, Theorem 12).

Using `exists_char2FoldChain` and canonical `Cslib.Code.reedSolomon` codes of exact rate `1 / 8`,
the construction certifies simultaneously:
1. Exact domain sizes `|Dom r| = 32 * 2^(k - r)` and exact MDS dimensions `4 * 2^(k - r)`.
2. Round-by-round forward folding completeness and probability-`1` honest-prover IOPP acceptance.
3. Exact MDS minimum distance `minDist (fam.code r) = 28 * 2^(k - r) + 1` attained by an explicit
   nonzero codeword at every folding level, strictly exceeding relative distance `7 / 8`.
4. Strict exceedance of the unique-decoding radius at `e = 15 * 2^k` (`2 * e > minDist (code 0)`)
   together with a strictly positive cubic proximity-gap margin `(1 - e / |Dom 0|)^3 > 1 - 7/8`.
5. An explicit far word `f₀(x) = x^(4 * 2^k)` at Hamming distance `> 15 * 2^k` from every codeword.

## Main definitions

* `Cslib.Code.LinearCodeIOPP.Char2FoldChain`: an `r`-round characteristic-2 additive-subspace
  folding chain preserving `Cslib.Code.reedSolomon` codes of rate `1 / 8`.

## Main results

* `Cslib.Code.LinearCodeIOPP.honestProver_accepts_of_forwardFold`: forward folding completeness
  implies probability-`1` honest-prover IOPP acceptance for every codeword in `fam.code 0`.
* `Cslib.Code.LinearCodeIOPP.exists_char2FoldChain`: every `(r + 5)`-dimensional `𝔽₂`-subspace
  of a finite field of characteristic `2` initiates an `r`-round `Char2FoldChain`.
* `Cslib.Code.LinearCodeIOPP.nonVacuity_beyondUnique_foldable_family`: constructive
  characteristic-2 additive-subspace Reed–Solomon foldable family of arbitrary depth `k ≥ 1`
  strictly beyond the unique-decoding radius.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code

/-- Every polynomial `R` of degree `< 2` is linear: `R = C (R.coeff 0) + X * C (R.coeff 1)`. -/
private lemma poly_mod_quadratic_linear {F : Type*} [Field F] {R : Polynomial F}
    (hR : R.degree < ((2 : ℕ) : WithBot ℕ)) :
    R = Polynomial.C (R.coeff 0) + Polynomial.X * Polynomial.C (R.coeff 1) := by
  ext n
  rcases n with _ | _ | n
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_zero]
  · have h0 : R.coeff (n + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hR (by exact_mod_cast (show 2 ≤ n + 2 by omega)))
    simp only [h0, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]

/-- Every polynomial `P` of degree `< 2 * D` decomposes over the monic quadratic
`q(X) = X * (X + γ)` as `p₀(q(X)) + X * p₁(q(X))` with `deg p₀, deg p₁ < D`. -/
private lemma poly_decomp_quadratic {F : Type*} [Field F] (γ : F) :
    ∀ (D : ℕ) (P : Polynomial F), P.degree < ((2 * D : ℕ) : WithBot ℕ) →
      ∃ p₀ p₁ : Polynomial F,
        p₀.degree < (D : WithBot ℕ) ∧ p₁.degree < (D : WithBot ℕ) ∧
        P = p₀.comp (Polynomial.X * (Polynomial.X + Polynomial.C γ)) +
            Polynomial.X * p₁.comp (Polynomial.X * (Polynomial.X + Polynomial.C γ)) := by
  let q : Polynomial F := Polynomial.X * (Polynomial.X + Polynomial.C γ)
  have hq_monic : q.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_add_C γ)
  have hq_deg : q.degree = ((2 : ℕ) : WithBot ℕ) := by
    dsimp only [q]
    rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_X_add_C]
    rfl
  intro D
  induction D with
  | zero =>
    intro P hP
    have hP0 : P = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hP
      have : P.natDegree < 2 * 0 := WithBot.coe_lt_coe.mp hP
      omega
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · rw [Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · simp only [hP0, Polynomial.zero_comp, mul_zero, add_zero]
  | succ D ih =>
    intro P hP
    let Q : Polynomial F := P /ₘ q
    let R : Polynomial F := P %ₘ q
    have hdiv : R + q * Q = P := Polynomial.modByMonic_add_div P q
    have hR_deg : R.degree < ((2 : ℕ) : WithBot ℕ) :=
      hq_deg ▸ Polynomial.degree_modByMonic_lt P hq_monic
    have hR_eq := poly_mod_quadratic_linear hR_deg
    have hQ_deg : Q.degree < ((2 * D : ℕ) : WithBot ℕ) := by
      by_cases hQ0 : Q = 0
      · rw [hQ0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hqQ_eq : q * Q = P - R := eq_sub_of_add_eq' hdiv
        have hR_lt : R.degree < ((2 * (D + 1) : ℕ) : WithBot ℕ) :=
          lt_of_lt_of_le hR_deg (by exact_mod_cast (show 2 ≤ 2 * (D + 1) by omega))
        have hqQ_lt : (q * Q).degree < ((2 * (D + 1) : ℕ) : WithBot ℕ) := by
          rw [hqQ_eq]
          exact lt_of_le_of_lt (Polynomial.degree_sub_le P R) (max_lt hP hR_lt)
        rw [Polynomial.degree_mul, hq_deg, Polynomial.degree_eq_natDegree hQ0] at hqQ_lt
        have hnat : 2 + Q.natDegree < 2 * (D + 1) := by exact_mod_cast hqQ_lt
        rw [Polynomial.degree_eq_natDegree hQ0]
        exact_mod_cast (show Q.natDegree < 2 * D by omega)
    rcases ih Q hQ_deg with ⟨q₀, q₁, hq₀, hq₁, hQeq⟩
    have hdeg_step : ∀ (a : F) (p : Polynomial F), p.degree < (D : WithBot ℕ) →
        (Polynomial.C a + Polynomial.X * p).degree < ((D + 1 : ℕ) : WithBot ℕ) := by
      intro a p hp
      have hC : (Polynomial.C a).degree < ((D + 1 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (Nat.zero_lt_succ D))
      have hXp : (Polynomial.X * p).degree < ((D + 1 : ℕ) : WithBot ℕ) := by
        by_cases h0 : p = 0
        · rw [h0, mul_zero, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree h0]
          rw [Polynomial.degree_eq_natDegree h0] at hp
          have hnat : p.natDegree < D := WithBot.coe_lt_coe.mp hp
          exact_mod_cast (show 1 + p.natDegree < D + 1 by omega)
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hC hXp)
    refine ⟨Polynomial.C (R.coeff 0) + Polynomial.X * q₀,
            Polynomial.C (R.coeff 1) + Polynomial.X * q₁,
            hdeg_step _ _ hq₀, hdeg_step _ _ hq₁, ?_⟩
    have hQeq' : Q = q₀.comp q + Polynomial.X * q₁.comp q := hQeq
    change P = (Polynomial.C (R.coeff 0) + Polynomial.X * q₀).comp q +
        Polynomial.X * (Polynomial.C (R.coeff 1) + Polynomial.X * q₁).comp q
    rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
        ← hdiv, hQeq']
    conv_lhs => rw [hR_eq]
    ring

/-- Recursively folded honest-prover oracle at level `r ≤ k` for initial word `c₀`. -/
private def honestFoldOracle {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k)
    (c₀ : fam.Dom 0 → F) :
    ∀ (r : ℕ) (hr : r ≤ k), (Fin r → F) → (fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩ → F)
  | 0, _, _ => c₀
  | r + 1, hr, α =>
    foldWord fam ⟨r, hr⟩
      (honestFoldOracle fam c₀ r (Nat.le_of_succ_le hr)
        (fun j => α ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (α ⟨r, Nat.lt_succ_self r⟩)

/-- Forward folding completeness implies probability-`1` honest-prover IOPP acceptance for every
codeword `c₀ ∈ fam.code 0`. -/
theorem honestProver_accepts_of_forwardFold {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k)
    (hfold : ∀ (r : Fin k) (c : fam.Dom r.castSucc → F), c ∈ fam.code r.castSucc →
      ∀ β : F, foldWord fam r c β ∈ fam.code r.succ)
    {c₀ : fam.Dom 0 → F} (hc₀ : c₀ ∈ fam.code 0) :
    ∃ prover : AdaptiveFoldProver fam,
      ∀ (t : ℕ) (α : Fin k → F) (q : Fin t → fam.Dom 0),
        foldableVerifierAccepts fam c₀ prover α q := by
  let prover : AdaptiveFoldProver fam :=
    fun r α => honestFoldOracle fam c₀ (r.val + 1) r.isLt α
  have hmem : ∀ (r : ℕ) (hr : r ≤ k) (α : Fin r → F),
      honestFoldOracle fam c₀ r hr α ∈ fam.code ⟨r, Nat.lt_succ_of_le hr⟩ := by
    intro r
    induction r with
    | zero => exact fun _ _ => hc₀
    | succ r ih => exact fun hr α => hfold ⟨r, hr⟩ _ (ih (Nat.le_of_succ_le hr) _) _
  have horacle : ∀ (α : Fin k → F) (r : Fin (k + 1)),
      foldOracleAt fam c₀ prover α r =
        honestFoldOracle fam c₀ r.val (Nat.le_of_lt_succ r.isLt)
          (fun j => α ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ r.isLt)⟩) := by
    intro α r
    rcases r with ⟨_ | r, hr⟩ <;> rfl
  refine ⟨prover, fun t α q => ⟨?_, fun ℓ r => ?_⟩⟩
  · rw [horacle α ⟨k, Nat.lt_succ_self k⟩]
    exact hmem k le_rfl _
  · rw [horacle α r.succ, horacle α r.castSucc]
    rfl

private lemma char2QuadMap_add {F : Type} [Field F] [CharP F 2] (γ x y : F) :
    (x + y) * (x + y + γ) = x * (x + γ) + y * (y + γ) := by
  have h2zero : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h1 : (x + y) * (x + y + γ) - (x * (x + γ) + y * (y + γ)) = (2 : F) * (x * y) := by ring
  rw [h2zero, zero_mul] at h1
  exact sub_eq_zero.mp h1

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma char2QuadMap_smul {F : Type} [Field F] [Algebra (ZMod 2) F]
    (γ : F) (a : ZMod 2) (x : F) :
    (a • x) * (a • x + γ) = a • (x * (x + γ)) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp only [zero_smul, zero_mul]
  · simp only [one_smul]

/-- Additive linearized quadratic map `q_γ(x) = x * (x + γ)` over a field of characteristic `2`. -/
private def char2QuadMap {F : Type} [Field F] [Algebra (ZMod 2) F] [CharP F 2]
    (γ : F) : F →ₗ[ZMod 2] F where
  toFun := fun x => x * (x + γ)
  map_add' := char2QuadMap_add γ
  map_smul' := char2QuadMap_smul γ

private lemma char2Butterfly_add {F : Type} [Field F] (x0 γ : F) (a b : Fin 2 → F) :
    (fun j : Fin 2 =>
      if j = 0 then (a + b) 0 - x0 * γ⁻¹ * ((a + b) 1 - (a + b) 0)
      else γ⁻¹ * ((a + b) 1 - (a + b) 0)) =
    (fun j : Fin 2 =>
      if j = 0 then a 0 - x0 * γ⁻¹ * (a 1 - a 0) else γ⁻¹ * (a 1 - a 0)) +
    (fun j : Fin 2 =>
      if j = 0 then b 0 - x0 * γ⁻¹ * (b 1 - b 0) else γ⁻¹ * (b 1 - b 0)) := by
  ext j
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [Pi.add_apply, ↓reduceIte]
    ring
  · simp only [Pi.add_apply, one_ne_zero, ↓reduceIte]
    ring

private lemma char2Butterfly_smul {F : Type} [Field F] (x0 γ c : F) (a : Fin 2 → F) :
    (fun j : Fin 2 =>
      if j = 0 then (c • a) 0 - x0 * γ⁻¹ * ((c • a) 1 - (c • a) 0)
      else γ⁻¹ * ((c • a) 1 - (c • a) 0)) =
    c • (fun j : Fin 2 =>
      if j = 0 then a 0 - x0 * γ⁻¹ * (a 1 - a 0) else γ⁻¹ * (a 1 - a 0)) := by
  ext j
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte]
    ring

private lemma char2Butterfly_left_inv {F : Type} [Field F] (x0 : F) {γ : F} (hγ : γ ≠ 0)
    (a : Fin 2 → F) :
    (fun j : Fin 2 =>
      if j = 0 then
        (a 0 - x0 * γ⁻¹ * (a 1 - a 0)) + x0 * (γ⁻¹ * (a 1 - a 0))
      else
        (a 0 - x0 * γ⁻¹ * (a 1 - a 0)) + (x0 + γ) * (γ⁻¹ * (a 1 - a 0))) = a := by
  ext j
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [↓reduceIte]
    field_simp [hγ]
    ring
  · simp only [one_ne_zero, ↓reduceIte]
    field_simp [hγ]
    ring

private lemma char2Butterfly_right_inv {F : Type} [Field F] (x0 : F) {γ : F} (hγ : γ ≠ 0)
    (b : Fin 2 → F) :
    (fun j : Fin 2 =>
      if j = 0 then
        (b 0 + x0 * b 1) - x0 * γ⁻¹ * ((b 0 + (x0 + γ) * b 1) - (b 0 + x0 * b 1))
      else
        γ⁻¹ * ((b 0 + (x0 + γ) * b 1) - (b 0 + x0 * b 1))) = b := by
  ext j
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp only [↓reduceIte]
    field_simp [hγ]
    ring
  · simp only [one_ne_zero, ↓reduceIte]
    field_simp [hγ]
    ring

/-- Invertible `2 × 2` additive butterfly over a field `F` for fiber representative `x0` and
shift `γ ≠ 0`, inverting `b ↦ (b 0 + x0 * b 1, b 0 + (x0 + γ) * b 1)`. -/
private def char2Butterfly {F : Type} [Field F] (x0 : F) {γ : F} (hγ : γ ≠ 0) :
    (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) where
  toFun := fun a j => if j = 0 then a 0 - x0 * γ⁻¹ * (a 1 - a 0) else γ⁻¹ * (a 1 - a 0)
  map_add' := char2Butterfly_add x0 γ
  map_smul' := char2Butterfly_smul x0 γ
  invFun := fun b j => if j = 0 then b 0 + x0 * b 1 else b 0 + (x0 + γ) * b 1
  left_inv := fun a => by
    simpa only [↓reduceIte, one_ne_zero] using char2Butterfly_left_inv x0 hγ a
  right_inv := fun b => by
    simpa only [↓reduceIte, one_ne_zero] using char2Butterfly_right_inv x0 hγ b

/-- `2`-to-`1` fiber bijection `V ≃ V.map (char2QuadMap γ) × Fin 2` and dimension drop by `1`
for a nonzero element `γ_sub ∈ V` in a finite characteristic-`2` field. -/
private lemma char2QuadFiberEquiv {F : Type} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [CharP F 2] {d : ℕ} (V : Submodule (ZMod 2) F)
    (hfin : Module.finrank (ZMod 2) V = d + 1) (γ_sub : V) (hγ_sub_ne : γ_sub ≠ 0) :
    let V' := V.map (char2QuadMap γ_sub.val)
    ∃ (rep : V' → V) (feq : V ≃ V' × Fin 2),
      Module.finrank (ZMod 2) V' = d ∧
      (∀ p : V' × Fin 2, feq.symm p = if p.snd = 0 then rep p.fst else rep p.fst + γ_sub) ∧
      (∀ p : V' × Fin 2, char2QuadMap γ_sub.val (feq.symm p).val = p.fst.val) := by
  classical
  intro V'
  let γ : F := γ_sub.val
  have hadd2 : γ + γ = 0 := by
    have h2zero : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have h : γ + γ = (2 : F) * γ := by ring
    rw [h, h2zero, zero_mul]
  let qV : V →ₗ[ZMod 2] V' :=
    { toFun := fun x => ⟨char2QuadMap γ x.val, Submodule.mem_map_of_mem x.property⟩
      map_add' := fun x y => Subtype.ext ((char2QuadMap γ).map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext ((char2QuadMap γ).map_smul a x.val) }
  have hqV_surj : Function.Surjective qV := by
    rintro ⟨y, hy⟩
    rcases Submodule.mem_map.mp hy with ⟨x, hxV, rfl⟩
    exact ⟨⟨x, hxV⟩, rfl⟩
  have hker_eq : LinearMap.ker qV = Submodule.span (ZMod 2) {γ_sub} := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have h0 : x.val * (x.val + γ) = 0 := congr_arg Subtype.val hx
      rcases mul_eq_zero.mp h0 with hx0 | hxg
      · exact ⟨0, Subtype.ext (by simp only [zero_smul, Submodule.coe_zero, hx0])⟩
      · refine ⟨1, Subtype.ext ?_⟩
        simp only [one_smul]
        linear_combination hadd2 - hxg
    · rintro ⟨a, rfl⟩
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · simp only [zero_smul, map_zero]
      · apply Subtype.ext
        simp only [one_smul, qV, char2QuadMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero]
        change γ * (γ + γ) = 0
        rw [hadd2, mul_zero]
  have hfin_V' : Module.finrank (ZMod 2) V' = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker qV
    rw [LinearMap.range_eq_top.mpr hqV_surj, finrank_top, hker_eq,
      finrank_span_singleton hγ_sub_ne, hfin] at hrn
    omega
  choose rep hrep using hqV_surj
  let toV : V' × Fin 2 → V := fun p => if p.snd = 0 then rep p.fst else rep p.fst + γ_sub
  have hqV_toV : ∀ p : V' × Fin 2, qV (toV p) = p.fst := by
    rintro ⟨y, a⟩
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp only [toV, ↓reduceIte, hrep y]
    · simp only [toV, one_ne_zero, ↓reduceIte, map_add, hrep y]
      have hγ0 : qV γ_sub = 0 := by
        rw [← LinearMap.mem_ker, hker_eq]
        exact Submodule.subset_span (Set.mem_singleton γ_sub)
      rw [hγ0, add_zero]
  have htoV_bij : Function.Bijective toV := by
    constructor
    · rintro ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ heq
      have hy : y₁ = y₂ := by
        have hq := congr_arg qV heq
        rwa [hqV_toV, hqV_toV] at hq
      subst hy
      have hne : rep y₁ ≠ rep y₁ + γ_sub :=
        fun h => hγ_sub_ne (add_left_cancel (h.symm.trans (add_zero (rep y₁)).symm))
      rcases fin2_eq_zero_or_one a₁ with rfl | rfl <;>
        rcases fin2_eq_zero_or_one a₂ with rfl | rfl
      · rfl
      · exact (hne (by simpa only [toV, ↓reduceIte, one_ne_zero] using heq)).elim
      · exact (hne (by simpa only [toV, ↓reduceIte, one_ne_zero] using heq.symm)).elim
      · rfl
    · intro x
      set y := qV x
      have hdiff : x - rep y ∈ LinearMap.ker qV := by
        rw [LinearMap.mem_ker, map_sub, hrep y, sub_self]
      rw [hker_eq, Submodule.mem_span_singleton] at hdiff
      rcases hdiff with ⟨a, ha⟩
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · refine ⟨(y, 0), ?_⟩
        simp only [toV, ↓reduceIte]
        rw [zero_smul] at ha
        exact (sub_eq_zero.mp ha.symm).symm
      · refine ⟨(y, 1), ?_⟩
        simp only [toV, one_ne_zero, ↓reduceIte]
        rw [one_smul] at ha
        exact (sub_eq_iff_eq_add'.mp ha.symm).symm
  let feq : V ≃ V' × Fin 2 := (Equiv.ofBijective toV htoV_bij).symm
  exact ⟨rep, feq, hfin_V', fun _ => rfl, fun p => congr_arg Subtype.val (hqV_toV p)⟩

/-- Unfolding a pair of Reed–Solomon codewords on `V'` of degree `< D` through `char2Butterfly`
produces a Reed–Solomon codeword on `V` of degree `< 2 * D`. -/
private lemma reedSolomon_unfold_char2 {F : Type} [Field F] [Algebra (ZMod 2) F] [CharP F 2]
    {V V' : Submodule (ZMod 2) F} {γ_sub : V} (hγ_ne : γ_sub.val ≠ 0)
    (rep : V' → V) (feq : V ≃ V' × Fin 2)
    (hfeq : ∀ p : V' × Fin 2, feq.symm p = if p.snd = 0 then rep p.fst else rep p.fst + γ_sub)
    (hq : ∀ p : V' × Fin 2, char2QuadMap γ_sub.val (feq.symm p).val = p.fst.val)
    (D : ℕ) (v : Fin 2 → V' → F)
    (hv : ∀ a : Fin 2, v a ∈ reedSolomon (fun y : V' => y.val) D) :
    (fun x : V =>
      (char2Butterfly (rep (feq x).fst).val hγ_ne).symm (fun a => v a (feq x).fst) (feq x).snd) ∈
      reedSolomon (fun x : V => x.val) (2 * D) := by
  rcases mem_reedSolomon.mp (hv 0) with ⟨p₀, hp₀deg, hp₀eq⟩
  rcases mem_reedSolomon.mp (hv 1) with ⟨p₁, hp₁deg, hp₁eq⟩
  let qPoly : Polynomial F := Polynomial.X * (Polynomial.X + Polynomial.C γ_sub.val)
  have hqPoly_deg : qPoly.natDegree = 2 := by
    rw [Polynomial.monic_X.natDegree_mul (Polynomial.monic_X_add_C _),
      Polynomial.natDegree_X, Polynomial.natDegree_X_add_C]
  have hqPoly_eval : ∀ x : F, qPoly.eval x = char2QuadMap γ_sub.val x := fun x => by
    simp only [qPoly, char2QuadMap, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
  let P : Polynomial F := p₀.comp qPoly + Polynomial.X * p₁.comp qPoly
  have hP_deg : P.degree < ((2 * D : ℕ) : WithBot ℕ) := by
    have hdeg_comp : ∀ p : Polynomial F, p.degree < D →
        (p.comp qPoly).degree < ((2 * D : ℕ) : WithBot ℕ) := by
      intro p hp
      by_cases hpc : p.comp qPoly = 0
      · rw [hpc, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hp0 : p ≠ 0 := fun h0 => hpc (by rw [h0, Polynomial.zero_comp])
        rw [Polynomial.degree_eq_natDegree hp0] at hp
        have hpn : p.natDegree < D := WithBot.coe_lt_coe.mp hp
        rw [Polynomial.degree_eq_natDegree hpc, Polynomial.natDegree_comp, hqPoly_deg]
        exact_mod_cast (by omega : p.natDegree * 2 < 2 * D)
    have hdeg_term2 : (Polynomial.X * p₁.comp qPoly).degree < ((2 * D : ℕ) : WithBot ℕ) := by
      by_cases hpc : p₁.comp qPoly = 0
      · rw [hpc, mul_zero, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hp10 : p₁ ≠ 0 := fun h0 => hpc (by rw [h0, Polynomial.zero_comp])
        rw [Polynomial.degree_eq_natDegree hp10] at hp₁deg
        have hpn : p₁.natDegree < D := WithBot.coe_lt_coe.mp hp₁deg
        refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hpc, Polynomial.natDegree_comp,
          hqPoly_deg]
        exact_mod_cast (by omega : 1 + p₁.natDegree * 2 < 2 * D)
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (hdeg_comp p₀ hp₀deg) hdeg_term2)
  refine mem_reedSolomon.mpr ⟨P, hP_deg, funext fun x => ?_⟩
  generalize hp : feq x = p
  have hx_eq : x = feq.symm p := by
    rw [← hp]
    exact (feq.symm_apply_apply x).symm
  have hqx : char2QuadMap γ_sub.val x.val = p.fst.val := by
    rw [hx_eq]
    exact hq p
  have hP_eval : P.eval x.val = v 0 p.fst + x.val * v 1 p.fst := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, hqPoly_eval, hqx, congr_fun hp₀eq p.fst, congr_fun hp₁eq p.fst]
  rw [hP_eval]
  rcases p with ⟨y, a⟩
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · have hxval : x.val = (rep y).val := by
      rw [hx_eq, hfeq (y, 0)]
      simp only [↓reduceIte]
    simp only [char2Butterfly, LinearEquiv.coe_symm_mk, ↓reduceIte, hxval]
  · have hxval : x.val = (rep y).val + γ_sub.val := by
      rw [hx_eq, hfeq (y, 1)]
      simp only [one_ne_zero, ↓reduceIte]
      rfl
    simp only [char2Butterfly, LinearEquiv.coe_symm_mk, one_ne_zero, ↓reduceIte, hxval]

/-- Forward folding a Reed–Solomon codeword on `V` of degree `< 2 * D` through `char2Butterfly`
produces two Reed–Solomon codewords on `V'` of degree `< D`. -/
private lemma reedSolomon_fold_char2 {F : Type} [Field F] [Algebra (ZMod 2) F] [CharP F 2]
    {V V' : Submodule (ZMod 2) F} {γ_sub : V} (hγ_ne : γ_sub.val ≠ 0)
    (rep : V' → V) (feq : V ≃ V' × Fin 2)
    (hfeq : ∀ p : V' × Fin 2, feq.symm p = if p.snd = 0 then rep p.fst else rep p.fst + γ_sub)
    (hq : ∀ p : V' × Fin 2, char2QuadMap γ_sub.val (feq.symm p).val = p.fst.val)
    (D : ℕ) (c : V → F) (hc : c ∈ reedSolomon (fun x : V => x.val) (2 * D)) (a : Fin 2) :
    (fun y : V' => char2Butterfly (rep y).val hγ_ne (fun b => c (feq.symm (y, b))) a) ∈
      reedSolomon (fun y : V' => y.val) D := by
  rcases mem_reedSolomon.mp hc with ⟨P, hPdeg, hPc⟩
  rcases poly_decomp_quadratic γ_sub.val D P hPdeg with ⟨p₀, p₁, hp₀deg, hp₁deg, hPeq⟩
  have hbfly_eq : ∀ y : V',
      char2Butterfly (rep y).val hγ_ne (fun b => c (feq.symm (y, b))) =
        fun j => if j = 0 then p₀.eval y.val else p₁.eval y.val := by
    intro y
    have hsymm : (fun b : Fin 2 => c (feq.symm (y, b))) =
        (char2Butterfly (rep y).val hγ_ne).symm
          (fun j => if j = 0 then p₀.eval y.val else p₁.eval y.val) := by
      ext b
      have hqx : (feq.symm (y, b)).val * ((feq.symm (y, b)).val + γ_sub.val) = y.val := hq (y, b)
      have hcb : c (feq.symm (y, b)) = p₀.eval y.val + (feq.symm (y, b)).val * p₁.eval y.val := by
        rw [← congr_fun hPc (feq.symm (y, b)), hPeq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_C, hqx]
      rw [hcb]
      rcases fin2_eq_zero_or_one b with rfl | rfl
      · have hxval : (feq.symm (y, 0)).val = (rep y).val := by
          rw [hfeq (y, 0)]
          simp only [↓reduceIte]
        simp only [char2Butterfly, LinearEquiv.coe_symm_mk, ↓reduceIte, one_ne_zero, hxval]
      · have hxval : (feq.symm (y, 1)).val = (rep y).val + γ_sub.val := by
          rw [hfeq (y, 1)]
          simp only [one_ne_zero, ↓reduceIte]
          rfl
        simp only [char2Butterfly, LinearEquiv.coe_symm_mk, one_ne_zero, ↓reduceIte, hxval]
    rw [hsymm, LinearEquiv.apply_symm_apply]
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · refine mem_reedSolomon.mpr ⟨p₀, hp₀deg, funext fun y => ?_⟩
    rw [congr_fun (hbfly_eq y) 0]
    simp only [↓reduceIte]
  · refine mem_reedSolomon.mpr ⟨p₁, hp₁deg, funext fun y => ?_⟩
    rw [congr_fun (hbfly_eq y) 1]
    simp only [one_ne_zero, ↓reduceIte]

/-- Characteristic-2 additive folding step: given an `𝔽₂`-subspace `V ≤ F` of `finrank = d + 1`
over a finite field `F` of characteristic `2`, constructs the image subspace `V' = q_γ(V)` of
`finrank = d`, an explicit `2`-to-`1` fiber bijection `V ≃ V' × Fin 2`, and an invertible `2 × 2`
butterfly preserving `Cslib.Code.reedSolomon` degree `< D` under both unfolding and forward
folding. -/
private lemma char2_additive_fold_step {F : Type} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [CharP F 2]
    {d : ℕ} (V : Submodule (ZMod 2) F) (hfin : Module.finrank (ZMod 2) V = d + 1) :
    ∃ (V' : Submodule (ZMod 2) F)
      (feq : V ≃ V' × Fin 2)
      (bfly : V' → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)),
      Module.finrank (ZMod 2) V' = d ∧
      (∀ (D : ℕ) (v : Fin 2 → V' → F),
        (∀ a : Fin 2, v a ∈ reedSolomon (fun y : V' => y.val) D) →
        (fun x : V => (bfly (feq x).fst).symm (fun a => v a (feq x).fst) (feq x).snd) ∈
          reedSolomon (fun x : V => x.val) (2 * D)) ∧
      (∀ (D : ℕ) (c : V → F),
        c ∈ reedSolomon (fun x : V => x.val) (2 * D) →
        ∀ a : Fin 2, (fun y : V' => bfly y (fun b => c (feq.symm (y, b))) a) ∈
          reedSolomon (fun y : V' => y.val) D) := by
  have hV_nt : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank (ZMod 2) V)
  obtain ⟨γ_sub, hγ_sub_ne⟩ := exists_ne (0 : V)
  have hγ_ne : γ_sub.val ≠ 0 := fun h0 => hγ_sub_ne (Subtype.ext h0)
  obtain ⟨rep, feq, hfin_V', hfeq, hq⟩ := char2QuadFiberEquiv V hfin γ_sub hγ_sub_ne
  exact ⟨V.map (char2QuadMap γ_sub.val), feq, fun y => char2Butterfly (rep y).val hγ_ne, hfin_V',
    reedSolomon_unfold_char2 hγ_ne rep feq hfeq hq,
    reedSolomon_fold_char2 hγ_ne rep feq hfeq hq⟩

/-- An `r`-round characteristic-2 additive-subspace folding chain of `𝔽₂`-subspaces `V i ≤ F` of
dimension `(r - i) + 5`, equipped with `2`-to-`1` fiber bijections and invertible `2 × 2`
butterflies preserving `Cslib.Code.reedSolomon` codes of dimension `4 * 2 ^ (r - i)` under both
unfolding and forward folding. -/
structure Char2FoldChain (F : Type) [Field F] [Algebra (ZMod 2) F] (r : ℕ) where
  /-- `𝔽₂`-subspace evaluation domain at folding level `i ∈ {0, …, r}`. -/
  V : Fin (r + 1) → Submodule (ZMod 2) F
  /-- Dimension `(r - i) + 5` of `V i` over `𝔽₂`. -/
  hfin : ∀ i : Fin (r + 1), Module.finrank (ZMod 2) (V i) = (r - i.val) + 5
  /-- `2`-to-`1` additive fiber bijection from level `i` to level `i + 1`. -/
  feq : ∀ i : Fin r, V i.castSucc ≃ V i.succ × Fin 2
  /-- Per-fiber invertible `2 × 2` butterfly over `F`. -/
  bfly : ∀ i : Fin r, V i.succ → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)
  /-- Unfolding a pair of level-`(i + 1)` Reed–Solomon codewords yields a level-`i` codeword. -/
  hunfold : ∀ (i : Fin r) (v : Fin 2 → V i.succ → F),
    (∀ a : Fin 2, v a ∈ reedSolomon (fun y : V i.succ => y.val) (4 * 2 ^ (r - (i.val + 1)))) →
    (fun x : V i.castSucc =>
      (bfly i (feq i x).fst).symm (fun a => v a (feq i x).fst) (feq i x).snd) ∈
      reedSolomon (fun x : V i.castSucc => x.val) (4 * 2 ^ (r - i.val))
  /-- Each butterfly fiber component of a level-`i` Reed–Solomon codeword lies in the
  level-`(i + 1)` Reed–Solomon code. -/
  hfold : ∀ (i : Fin r) (c : V i.castSucc → F),
    c ∈ reedSolomon (fun x : V i.castSucc => x.val) (4 * 2 ^ (r - i.val)) →
    ∀ a : Fin 2, (fun y : V i.succ => bfly i y (fun b => c ((feq i).symm (y, b))) a) ∈
      reedSolomon (fun y : V i.succ => y.val) (4 * 2 ^ (r - (i.val + 1)))

/-- Prepend a single additive folding step from `V₀` onto a tail `r`-round `Char2FoldChain`. -/
private lemma char2FoldChain_cons {F : Type} [Field F] [Algebra (ZMod 2) F] {r : ℕ}
    (V₀ V₁ : Submodule (ZMod 2) F) (hfin : Module.finrank (ZMod 2) V₀ = (r + 1) + 5)
    (feq0 : V₀ ≃ V₁ × Fin 2) (bfly0 : V₁ → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F))
    (hunfold0 : ∀ (D : ℕ) (v : Fin 2 → V₁ → F),
      (∀ a : Fin 2, v a ∈ reedSolomon (fun y : V₁ => y.val) D) →
      (fun x : V₀ => (bfly0 (feq0 x).fst).symm (fun a => v a (feq0 x).fst) (feq0 x).snd) ∈
        reedSolomon (fun x : V₀ => x.val) (2 * D))
    (hfold0 : ∀ (D : ℕ) (c : V₀ → F),
      c ∈ reedSolomon (fun x : V₀ => x.val) (2 * D) →
      ∀ a : Fin 2, (fun y : V₁ => bfly0 y (fun b => c (feq0.symm (y, b))) a) ∈
        reedSolomon (fun y : V₁ => y.val) D)
    (ch_tail : Char2FoldChain F r) (hV0_tail : ch_tail.V 0 = V₁) :
    ∃ ch : Char2FoldChain F (r + 1), ch.V 0 = V₀ := by
  let e0 : V₁ ≃ ch_tail.V 0 := Equiv.subtypeEquivRight (fun x => by rw [hV0_tail])
  let feq_step0 : V₀ ≃ ch_tail.V 0 × Fin 2 := feq0.trans (Equiv.prodCongr e0 (Equiv.refl (Fin 2)))
  let bfly_step0 : ch_tail.V 0 → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := fun y => bfly0 (e0.symm y)
  let V' : Fin (r + 2) → Submodule (ZMod 2) F := fun i =>
    match i with
    | ⟨0, _⟩ => V₀
    | ⟨j + 1, hj⟩ => ch_tail.V ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  have hpow_eq : 4 * 2 ^ (r + 1 - 0) = 2 * (4 * 2 ^ r) := by
    simp only [Nat.sub_zero, pow_succ]
    ring
  refine ⟨{
    V := V'
    hfin := fun i => by
      rcases i with ⟨_ | j, hj⟩
      · exact hfin
      · have hsub : r + 1 - (j + 1) = r - j := by omega
        simpa only [V', hsub] using ch_tail.hfin ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    feq := fun i =>
      match i with
      | ⟨0, _⟩ => feq_step0
      | ⟨j + 1, hj⟩ => ch_tail.feq ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    bfly := fun i =>
      match i with
      | ⟨0, _⟩ => bfly_step0
      | ⟨j + 1, hj⟩ => ch_tail.bfly ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    hunfold := fun i => by
      rcases i with ⟨_ | j, hj⟩
      · intro v hv
        have hv1 : ∀ a : Fin 2, (fun y : V₁ => v a (e0 y)) ∈
            reedSolomon (fun y : V₁ => y.val) (4 * 2 ^ r) := fun a => by
          rcases mem_reedSolomon.mp (hv a) with ⟨p, hpdeg, hpeq⟩
          refine mem_reedSolomon.mpr ⟨p, ?_, funext fun y => congr_fun hpeq (e0 y)⟩
          simpa only [show r + 1 - (0 + 1) = r by omega] using hpdeg
        have hu := hunfold0 (4 * 2 ^ r) (fun a y => v a (e0 y)) hv1
        rwa [← hpow_eq] at hu
      · intro v hv
        have htail := ch_tail.hunfold (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin r) v (fun a => by
          have hva := hv a
          dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hva ⊢
          simpa only [show r + 1 - (j + 1 + 1) = r - (j + 1) by omega] using hva)
        dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at htail ⊢
        simpa only [show r + 1 - (j + 1) = r - j by omega] using htail
    hfold := fun i => by
      rcases i with ⟨_ | j, hj⟩
      · intro c hc a
        have hc' : c ∈ reedSolomon (fun x : V₀ => x.val) (2 * (4 * 2 ^ r)) := by
          dsimp only [V', Fin.castSucc, Fin.castAdd, Fin.castLE] at hc
          rwa [← hpow_eq]
        rcases mem_reedSolomon.mp (hfold0 (4 * 2 ^ r) c hc' a) with ⟨p, hpdeg, hpeq⟩
        refine mem_reedSolomon.mpr ⟨p, ?_, funext fun y => congr_fun hpeq (e0.symm y)⟩
        simpa only [show r + 1 - (0 + 1) = r by omega] using hpdeg
      · intro c hc a
        have htail := ch_tail.hfold (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin r) c (by
          have hc' := hc
          dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hc' ⊢
          simpa only [show r + 1 - (j + 1) = r - j by omega] using hc') a
        dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at htail ⊢
        simpa only [show r + 1 - (j + 1 + 1) = r - (j + 1) by omega] using htail
  }, rfl⟩

/-- Every `(r + 5)`-dimensional `𝔽₂`-subspace `V₀` of a finite field `F` of characteristic `2`
initiates an `r`-round characteristic-2 additive-subspace folding chain. -/
theorem exists_char2FoldChain {F : Type} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [CharP F 2] :
    ∀ (r : ℕ) (V₀ : Submodule (ZMod 2) F), Module.finrank (ZMod 2) V₀ = r + 5 →
      ∃ ch : Char2FoldChain F r, ch.V 0 = V₀ := by
  intro r
  induction r with
  | zero =>
    intro V₀ hfin
    refine ⟨{
      V := fun _ => V₀
      hfin := fun ⟨i, hi⟩ => by
        have hi0 : i = 0 := by omega
        subst hi0
        exact hfin
      feq := fun i => Fin.elim0 i
      bfly := fun i => Fin.elim0 i
      hunfold := fun i => Fin.elim0 i
      hfold := fun i => Fin.elim0 i
    }, rfl⟩
  | succ r ih =>
    intro V₀ hfin
    obtain ⟨V₁, feq0, bfly0, hfin1, hunfold0, hfold0⟩ :=
      char2_additive_fold_step V₀ (by omega : Module.finrank (ZMod 2) V₀ = (r + 5) + 1)
    obtain ⟨ch_tail, hV0_tail⟩ := ih V₁ hfin1
    exact char2FoldChain_cons V₀ V₁ hfin feq0 bfly0 hunfold0 hfold0 ch_tail hV0_tail

/-- Every finite-dimensional vector space `E` over `K` with `d ≤ finrank K E` contains a
subspace of exact dimension `d`. -/
private lemma exists_subspace_finrank (K E : Type*) [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {d : ℕ} (hd : d ≤ Module.finrank K E) :
    ∃ V : Submodule K E, Module.finrank K V = d := by
  let b := Module.finBasis K E
  let S : Set E := Set.range (fun i : Fin d => b ⟨i.val, by omega⟩)
  refine ⟨Submodule.span K S, ?_⟩
  have hlin : LinearIndependent K (fun i : Fin d => b ⟨i.val, by omega⟩) :=
    b.linearIndependent.comp (fun i : Fin d => (⟨i.val, by omega⟩ : Fin (Module.finrank K E)))
      (fun _ _ hij => Fin.ext (Fin.mk.inj hij))
  rw [finrank_span_eq_card hlin, Fintype.card_fin]

/-- The degree-`D` monomial evaluation `x ↦ (α x)^D` has Hamming distance at least `|ι| - D` from
every codeword of `reedSolomon α D` for any injective evaluation map `α : ι → F`. -/
private lemma monomial_far_from_reedSolomon {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (D : ℕ)
    {c : ι → F} (hc : c ∈ reedSolomon α D) :
    Fintype.card ι - D ≤ hammingDist (fun x : ι => (α x) ^ D) c := by
  obtain ⟨p, hpdeg, hpc⟩ := mem_reedSolomon.mp hc
  let Q : Polynomial F := Polynomial.X ^ D - p
  have hXdeg : (Polynomial.X ^ D : Polynomial F).degree = (D : ℕ) := Polynomial.degree_X_pow D
  have hQ_d : Q.degree = (D : ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (hXdeg.symm ▸ hpdeg), hXdeg]
  have hQne : Q ≠ 0 := fun h0 => WithBot.bot_ne_coe (by rwa [h0, Polynomial.degree_zero] at hQ_d)
  have hQ_deg : Q.natDegree = D :=
    WithBot.coe_injective (by rwa [Polynomial.degree_eq_natDegree hQne] at hQ_d)
  have hagr_eq : Finset.univ.filter (fun x : ι => (α x) ^ D = c x) =
      Finset.univ.filter (fun x : ι => Q.eval (α x) = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, ← congr_fun hpc x]
  have hagr_le : (Finset.univ.filter (fun x : ι => (α x) ^ D = c x)).card ≤ D := by
    rw [hagr_eq, ← hQ_deg]
    exact card_filter_eval_eq_zero_le hα hQne
  have hcompl := card_filter_eq_add_hammingDist (fun x : ι => (α x) ^ D) c
  omega

/-- **Theorem 12 (Constructive Characteristic-2 Non-Vacuity Witness Beyond Unique Decoding).**
For every depth `k ≥ 1` and extension degree `m ≥ k + 5`, there exist an explicit `k`-round
`2`-foldable additive-subspace Reed–Solomon family `fam` over `F = GaloisField 2 m` of rate `1 / 8`
and a far word `f₀ : fam.Dom 0 → F` satisfying exact domain scaling, exact MDS dimension and
minimum distance `28 * 2^(k - r) + 1` (attained at every level, with strict relative distance
`> 7 / 8`), forward-folding and honest-prover completeness, strict exceedance of the
unique-decoding radius at `e = 15 * 2^k`, strictly positive cubic proximity-gap margin, and
`hammingDist f₀ c > 15 * 2^k` for every level-`0` codeword `c`. -/
theorem nonVacuity_beyondUnique_foldable_family
    {k m : ℕ} [DecidableEq (GaloisField 2 m)] (hk : 1 ≤ k) (hm : k + 5 ≤ m) :
    let F := GaloisField 2 m
    ∃ (fam : FoldableCodeFamily F 2 k) (f₀ : fam.Dom 0 → F),
      (∀ r : Fin (k + 1), Fintype.card (fam.Dom r) = 32 * 2 ^ (k - r.val)) ∧
      (∀ r : Fin (k + 1), Module.finrank F (fam.code r) = 4 * 2 ^ (k - r.val)) ∧
      (∀ (r : Fin k) (c : fam.Dom r.castSucc → F), c ∈ fam.code r.castSucc →
        ∀ β : F, foldWord fam r c β ∈ fam.code r.succ) ∧
      (∀ c ∈ fam.code 0, ∃ prover : AdaptiveFoldProver fam,
        ∀ (t : ℕ) (α : Fin k → F) (q : Fin t → fam.Dom 0),
          foldableVerifierAccepts fam c prover α q) ∧
      (∀ r : Fin (k + 1),
        minDist (fam.code r : Set (fam.Dom r → F)) = (28 * 2 ^ (k - r.val) + 1 : ℕ) ∧
        (∃ c ∈ fam.code r, c ≠ 0 ∧ hammingDist c 0 = 28 * 2 ^ (k - r.val) + 1) ∧
        (7 : ℝ) / 8 < ((28 * 2 ^ (k - r.val) + 1 : ℕ) : ℝ) / (Fintype.card (fam.Dom r) : ℝ)) ∧
      (∃ c₀ ∈ fam.code 0, c₀ ≠ 0 ∧ hammingDist c₀ 0 = 28 * 2 ^ k + 1 ∧
        2 * (15 * 2 ^ k) > hammingDist c₀ 0) ∧
      (0 < (1 - ((15 * 2 ^ k : ℕ) : ℝ) / Fintype.card (fam.Dom 0)) ^ 3 - (1 - (7 : ℝ) / 8)) ∧
      (∀ c ∈ fam.code 0, 15 * 2 ^ k < hammingDist f₀ c) := by
  classical
  intro F
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨V₀, hV₀_fin⟩ := exists_subspace_finrank (ZMod 2) F
    ((GaloisField.finrank (p := 2) (n := m) (by omega)).symm ▸ hm)
  obtain ⟨ch, _⟩ := exists_char2FoldChain k V₀ hV₀_fin
  let fam : FoldableCodeFamily F 2 k :=
    { Dom := fun r => ch.V r
      fintypeDom := fun _ => inferInstance
      decEqDom := fun _ => inferInstance
      fiberEquiv := ch.feq
      butterfly := ch.bfly
      code := fun r => reedSolomon (fun x : ch.V r => x.val) (4 * 2 ^ (k - r.val))
      unfold_mem := fun r v hv => ch.hunfold r v hv }
  have hcard_r : ∀ r : Fin (k + 1), Fintype.card (fam.Dom r) = 32 * 2 ^ (k - r.val) := by
    intro r
    have hcardV : Fintype.card (ch.V r) =
        (Fintype.card (ZMod 2)) ^ (Module.finrank (ZMod 2) (ch.V r)) :=
      Module.card_eq_pow_finrank (K := ZMod 2) (V := ch.V r)
    rw [show Fintype.card (fam.Dom r) = Fintype.card (ch.V r) from rfl, hcardV, ZMod.card,
      ch.hfin r, pow_add]
    ring
  have hc0 : Fintype.card (fam.Dom 0) = 32 * 2 ^ k := by
    simpa only [Fin.val_zero, Nat.sub_zero] using hcard_r 0
  have hfold_fam : ∀ (r : Fin k) (c : fam.Dom r.castSucc → F), c ∈ fam.code r.castSucc →
      ∀ β : F, foldWord fam r c β ∈ fam.code r.succ := by
    intro r c hc β
    have hfold_eq : foldWord fam r c β = fiberDecomp fam r c 0 + β • fiberDecomp fam r c 1 := by
      ext y
      simp only [foldWord, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_mul,
        Fin.val_one, pow_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfold_eq]
    exact (fam.code r.succ).add_mem (ch.hfold r c hc 0)
      ((fam.code r.succ).smul_mem β (ch.hfold r c hc 1))
  have hmd_all : ∀ r : Fin (k + 1),
      minDist (fam.code r : Set (fam.Dom r → F)) = (28 * 2 ^ (k - r.val) + 1 : ℕ) ∧
      (∃ c ∈ fam.code r, c ≠ 0 ∧ hammingDist c 0 = 28 * 2 ^ (k - r.val) + 1) ∧
      (7 : ℝ) / 8 < ((28 * 2 ^ (k - r.val) + 1 : ℕ) : ℝ) / (Fintype.card (fam.Dom r) : ℝ) := by
    intro r
    have hpow_ge1 : 1 ≤ 2 ^ (k - r.val) := Nat.one_le_two_pow
    have hcardV : Fintype.card (ch.V r) = 32 * 2 ^ (k - r.val) := hcard_r r
    have hmd : minDist (fam.code r : Set (fam.Dom r → F)) = (28 * 2 ^ (k - r.val) + 1 : ℕ) := by
      have hle_V : 4 * 2 ^ (k - r.val) ≤ Fintype.card (ch.V r) := by
        rw [hcardV]
        omega
      have hd_eq : Fintype.card (ch.V r) - 4 * 2 ^ (k - r.val) + 1 = 28 * 2 ^ (k - r.val) + 1 := by
        rw [hcardV]
        omega
      have h := minDist_reedSolomon (α := fun x : ch.V r => x.val) (k := 4 * 2 ^ (k - r.val))
        Subtype.val_injective (by omega) hle_V
      rwa [hd_eq] at h
    refine ⟨hmd, exists_minDist_witness_of_nontrivial hmd, ?_⟩
    rw [hcard_r r, div_lt_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
    push_cast
    linarith
  let f₀ : fam.Dom 0 → F := fun x => x.val ^ (4 * 2 ^ k)
  refine ⟨fam, f₀, hcard_r, fun r => ?_, hfold_fam,
    fun c hc => honestProver_accepts_of_forwardFold fam hfold_fam hc, hmd_all, ?_, ?_, ?_⟩
  · have hpow_ge1 : 1 ≤ 2 ^ (k - r.val) := Nat.one_le_two_pow
    have hcardV : Fintype.card (ch.V r) = 32 * 2 ^ (k - r.val) := hcard_r r
    exact finrank_reedSolomon (α := fun x : ch.V r => x.val) Subtype.val_injective (by omega)
  · obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_wt⟩ := (hmd_all 0).right.left
    have hwt_eq : hammingDist c₀ 0 = 28 * 2 ^ k + 1 := by
      simpa only [Fin.val_zero, Nat.sub_zero] using hc₀_wt
    have hpow_ge2 : 2 ≤ 2 ^ k := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    exact ⟨c₀, hc₀_mem, hc₀_ne, hwt_eq, by omega⟩
  · rw [hc0]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [show ((15 * 2 ^ k : ℕ) : ℝ) / ((32 * 2 ^ k : ℕ) : ℝ) = (15 : ℝ) / 32 by
      push_cast
      field_simp [hpow_pos.ne']]
    norm_num
  · intro c hc
    have hc' : c ∈ reedSolomon (fun x : ch.V 0 => x.val) (4 * 2 ^ k) := by
      simpa only [fam, Fin.val_zero, Nat.sub_zero] using hc
    have hge : Fintype.card (ch.V 0) - 4 * 2 ^ k ≤ hammingDist f₀ c :=
      monomial_far_from_reedSolomon (α := fun x : ch.V 0 => x.val) Subtype.val_injective
        (4 * 2 ^ k) hc'
    have hpow_pos : 0 < 2 ^ k := Nat.one_le_two_pow
    have hcard0 : Fintype.card (ch.V 0) = 32 * 2 ^ k := hc0
    omega

end Cslib.Code.LinearCodeIOPP
