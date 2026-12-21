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
  ext (_ | _ | n)
  · simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_degree_lt
      (hR.trans_le (by exact_mod_cast (by omega : 2 ≤ n + 2)))]
    simp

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
    rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_X_add_C]
    rfl
  intro D
  induction D with
  | zero =>
    intro P hP
    have hP0 : P = 0 := Polynomial.degree_eq_bot.mp (by cases h : P.degree <;> simp_all)
    exact ⟨0, 0, by simp, by simp, by simp [hP0]⟩
  | succ D ih =>
    intro P hP
    let Q : Polynomial F := P /ₘ q
    let R : Polynomial F := P %ₘ q
    have hdiv : R + q * Q = P := Polynomial.modByMonic_add_div P q
    have hR_deg : R.degree < ((2 : ℕ) : WithBot ℕ) :=
      hq_deg ▸ Polynomial.degree_modByMonic_lt P hq_monic
    have hQ_deg : Q.degree < ((2 * D : ℕ) : WithBot ℕ) := by
      rcases eq_or_ne Q 0 with hQ0 | hQ0
      · exact (hQ0 ▸ Polynomial.degree_zero) ▸ WithBot.bot_lt_coe _
      · have hqQ_lt : (q * Q).degree < ((2 * (D + 1) : ℕ) : WithBot ℕ) :=
          (eq_sub_of_add_eq' hdiv).symm ▸ (Polynomial.degree_sub_le P R).trans_lt
            (max_lt hP (hR_deg.trans_le (by exact_mod_cast (by omega : 2 ≤ 2 * (D + 1)))))
        rw [Polynomial.degree_mul, hq_deg, Polynomial.degree_eq_natDegree hQ0] at hqQ_lt
        have hnat : 2 + Q.natDegree < 2 * (D + 1) := by exact_mod_cast hqQ_lt
        rw [Polynomial.degree_eq_natDegree hQ0]
        exact_mod_cast (by omega : Q.natDegree < 2 * D)
    rcases ih Q hQ_deg with ⟨q₀, q₁, hq₀, hq₁, hQeq⟩
    have hdeg_step (a : F) {p : Polynomial F} (hp : p.degree < (D : WithBot ℕ)) :
        (Polynomial.C a + Polynomial.X * p).degree < ((D + 1 : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_add_le _ _).trans_lt (max_lt
        (Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr (Nat.zero_lt_succ D)))
        ((Polynomial.degree_mul_le _ _).trans_lt <| by
          rw [Polynomial.degree_X]
          cases hp' : p.degree with
          | bot => simp
          | coe n =>
            have hn : n < D := WithBot.coe_lt_coe.mp (hp' ▸ hp)
            exact Nat.cast_lt.mpr (by omega : 1 + n < D + 1)))
    refine ⟨Polynomial.C (R.coeff 0) + Polynomial.X * q₀,
      Polynomial.C (R.coeff 1) + Polynomial.X * q₁, hdeg_step _ hq₀, hdeg_step _ hq₁, ?_⟩
    simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
    conv_lhs => rw [← hdiv, poly_mod_quadratic_linear hR_deg, hQeq]
    dsimp only [q]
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
  let prover : AdaptiveFoldProver fam := fun r α => honestFoldOracle fam c₀ (r.val + 1) r.isLt α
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
    rintro α ⟨_ | r, hr⟩ <;> rfl
  refine ⟨prover, fun t α q => ⟨?_, fun ℓ r => ?_⟩⟩
  · exact (horacle α ⟨k, Nat.lt_succ_self k⟩).symm ▸ hmem k le_rfl _
  · rw [horacle α r.succ, horacle α r.castSucc]
    rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Additive linearized quadratic map `q_γ(x) = x * (x + γ)` over a field of characteristic `2`. -/
private def char2QuadMap {F : Type} [Field F] [Algebra (ZMod 2) F] [CharP F 2]
    (γ : F) : F →ₗ[ZMod 2] F where
  toFun := fun x => x * (x + γ)
  map_add' := fun x y => by linear_combination (CharP.cast_eq_zero F 2) * (x * y)
  map_smul' := fun a x => by rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Invertible `2 × 2` additive butterfly over a field `F` for fiber representative `x0` and
shift `γ ≠ 0`, inverting `b ↦ (b 0 + x0 * b 1, b 0 + (x0 + γ) * b 1)`. -/
private def char2Butterfly {F : Type} [Field F] (x0 : F) {γ : F} (hγ : γ ≠ 0) :
    (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) where
  toFun := fun a j => if j = 0 then a 0 - x0 * γ⁻¹ * (a 1 - a 0) else γ⁻¹ * (a 1 - a 0)
  map_add' := fun a b => by ext j; fin_cases j <;> simp <;> ring
  map_smul' := fun c a => by ext j; fin_cases j <;> simp <;> ring
  invFun := fun b j => if j = 0 then b 0 + x0 * b 1 else b 0 + (x0 + γ) * b 1
  left_inv := fun a => by ext j; fin_cases j <;> simp <;> field_simp [hγ] <;> ring
  right_inv := fun b => by ext j; fin_cases j <;> simp <;> field_simp [hγ] <;> ring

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
  have hadd2 : γ + γ = 0 := by linear_combination (CharP.cast_eq_zero F 2) * γ
  let qV : V →ₗ[ZMod 2] V' :=
    { toFun := fun x => ⟨char2QuadMap γ x.val, Submodule.mem_map_of_mem x.property⟩
      map_add' := fun x y => Subtype.ext ((char2QuadMap γ).map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext ((char2QuadMap γ).map_smul a x.val) }
  have hqV_surj : Function.Surjective qV := fun ⟨_, hy⟩ =>
    let ⟨x, hxV, h⟩ := Submodule.mem_map.mp hy
    ⟨⟨x, hxV⟩, Subtype.ext h⟩
  have hker_eq : LinearMap.ker qV = Submodule.span (ZMod 2) {γ_sub} := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases mul_eq_zero.mp (congr_arg Subtype.val hx) with hx0 | hxg
      · exact ⟨0, Subtype.ext (by simp [hx0])⟩
      · exact ⟨1, Subtype.ext (by simp only [one_smul]; linear_combination hadd2 - hxg)⟩
    · rw [← ha]
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · simp
      · exact Subtype.ext (by simp [qV, char2QuadMap, γ, hadd2])
  have hfin_V' : Module.finrank (ZMod 2) V' = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker qV
    rw [LinearMap.range_eq_top.mpr hqV_surj, finrank_top, hker_eq,
      finrank_span_singleton hγ_sub_ne, hfin] at hrn
    omega
  choose rep hrep using hqV_surj
  let toV : V' × Fin 2 → V := fun p => if p.snd = 0 then rep p.fst else rep p.fst + γ_sub
  have hqV_toV : ∀ p : V' × Fin 2, qV (toV p) = p.fst := fun ⟨y, a⟩ => by
    have hγ0 : qV γ_sub = 0 := LinearMap.mem_ker.mp (hker_eq ▸ Submodule.subset_span rfl)
    fin_cases a <;> simp [toV, hrep y, hγ0]
  have htoV_bij : Function.Bijective toV := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ heq
      obtain rfl : y₁ = y₂ := by simpa [hqV_toV] using congrArg qV heq
      fin_cases a₁ <;> fin_cases a₂ <;> simp_all [toV]
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hker_eq ▸
        LinearMap.mem_ker.mpr (by rw [map_sub, hrep, sub_self] : qV (x - rep (qV x)) = 0))
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · exact ⟨(qV x, 0), by simpa [toV, eq_sub_iff_add_eq'] using ha⟩
      · exact ⟨(qV x, 1), by simpa [toV, eq_sub_iff_add_eq'] using ha⟩
  exact ⟨rep, (Equiv.ofBijective toV htoV_bij).symm, hfin_V', fun _ => rfl,
    fun p => congr_arg Subtype.val (hqV_toV p)⟩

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
  have hdeg : ∀ (k : ℕ) (p : Polynomial F), k ≤ 1 → p.degree < D →
      (Polynomial.X ^ k * p.comp qPoly).degree < ((2 * D : ℕ) : WithBot ℕ) := fun k p hk hp => by
    rcases eq_or_ne (p.comp qPoly) 0 with h0 | hne
    · rw [h0, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hp0 : p ≠ 0 := fun h => hne (by simp [h])
      have hpn : p.natDegree < D := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp
        exact_mod_cast hp
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_comp,
        hqPoly_deg]
      exact_mod_cast (by omega : k + p.natDegree * 2 < 2 * D)
  let P : Polynomial F := p₀.comp qPoly + Polynomial.X * p₁.comp qPoly
  have hP_deg : P.degree < ((2 * D : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (by simpa using hdeg 0 p₀ (by omega) hp₀deg) (by simpa using hdeg 1 p₁ le_rfl hp₁deg))
  refine mem_reedSolomon.mpr ⟨P, hP_deg, funext fun x => ?_⟩
  obtain ⟨y, a, rfl⟩ : ∃ y a, x = feq.symm (y, a) :=
    ⟨(feq x).1, (feq x).2, (feq.symm_apply_apply x).symm⟩
  have hqx : (feq.symm (y, a)).val * ((feq.symm (y, a)).val + γ_sub.val) = y.val := hq (y, a)
  rw [Equiv.apply_symm_apply]
  simp only [P, qPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_C, hqx, congr_fun hp₀eq y, congr_fun hp₁eq y]
  fin_cases a <;> simp [char2Butterfly, hfeq]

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
        fun j => if j = 0 then p₀.eval y.val else p₁.eval y.val := fun y => by
    apply (char2Butterfly (rep y).val hγ_ne).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    ext b
    have hqx : (feq.symm (y, b)).val * ((feq.symm (y, b)).val + γ_sub.val) = y.val := hq (y, b)
    rw [← congr_fun hPc (feq.symm (y, b)), hPeq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_C, hqx]
    fin_cases b <;> simp [char2Butterfly, hfeq]
  fin_cases a
  · exact mem_reedSolomon.mpr ⟨p₀, hp₀deg, funext fun y => by simp [congr_fun (hbfly_eq y) 0]⟩
  · exact mem_reedSolomon.mpr ⟨p₁, hp₁deg, funext fun y => by simp [congr_fun (hbfly_eq y) 1]⟩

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
  let V' : Fin (r + 2) → Submodule (ZMod 2) F
    | ⟨0, _⟩ => V₀
    | ⟨j + 1, hj⟩ => ch_tail.V ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  have hpow_eq : 4 * 2 ^ (r + 1 - 0) = 2 * (4 * 2 ^ r) := by
    rw [Nat.sub_zero, pow_succ', mul_left_comm]
  refine ⟨{
    V := V'
    hfin := fun
      | ⟨0, _⟩ => hfin
      | ⟨j + 1, hi⟩ => by
          simpa [V', Nat.add_sub_add_right] using ch_tail.hfin ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    feq := fun
      | ⟨0, _⟩ => feq0.trans (Equiv.prodCongr e0 (Equiv.refl (Fin 2)))
      | ⟨j + 1, hj⟩ => ch_tail.feq ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    bfly := fun
      | ⟨0, _⟩ => fun y => bfly0 (e0.symm y)
      | ⟨j + 1, hj⟩ => ch_tail.bfly ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    hunfold := fun
      | ⟨0, _⟩, v, hv =>
          hpow_eq ▸ hunfold0 (4 * 2 ^ r) (fun a y => v a (e0 y)) fun a =>
            let ⟨p, hp, hpeq⟩ := mem_reedSolomon.mp (hv a)
            mem_reedSolomon.mpr ⟨p, by simpa using hp, funext fun y => congr_fun hpeq (e0 y)⟩
      | ⟨j + 1, hj⟩, v, hv => by
          simpa [V', Nat.add_sub_add_right] using
            ch_tail.hunfold ⟨j, Nat.lt_of_succ_lt_succ hj⟩ v fun a => by
              simpa [V', Nat.add_sub_add_right] using hv a
    hfold := fun
      | ⟨0, _⟩, c, hc, a =>
          let ⟨p, hp, hpeq⟩ := mem_reedSolomon.mp (hfold0 (4 * 2 ^ r) c (hpow_eq ▸ hc) a)
          mem_reedSolomon.mpr ⟨p, by simpa using hp, funext fun y => congr_fun hpeq (e0.symm y)⟩
      | ⟨j + 1, hj⟩, c, hc, a => by
          simpa [V', Nat.add_sub_add_right] using
            ch_tail.hfold ⟨j, Nat.lt_of_succ_lt_succ hj⟩ c
              (by simpa [V', Nat.add_sub_add_right] using hc) a
  }, rfl⟩

/-- Every `(r + 5)`-dimensional `𝔽₂`-subspace `V₀` of a finite field `F` of characteristic `2`
initiates an `r`-round characteristic-2 additive-subspace folding chain. -/
theorem exists_char2FoldChain {F : Type} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [CharP F 2] :
    ∀ (r : ℕ) (V₀ : Submodule (ZMod 2) F), Module.finrank (ZMod 2) V₀ = r + 5 →
      ∃ ch : Char2FoldChain F r, ch.V 0 = V₀
  | 0, V₀, hfin => ⟨{
      V := fun _ => V₀
      hfin := fun ⟨i, hi⟩ => by
        obtain rfl : i = 0 := by omega
        simpa using hfin
      feq := fun i => Fin.elim0 i
      bfly := fun i => Fin.elim0 i
      hunfold := fun i => Fin.elim0 i
      hfold := fun i => Fin.elim0 i
    }, rfl⟩
  | r + 1, V₀, hfin =>
    let ⟨V₁, feq0, bfly0, hfin1, hunfold0, hfold0⟩ :=
      char2_additive_fold_step V₀ (by omega : Module.finrank (ZMod 2) V₀ = (r + 5) + 1)
    let ⟨ch_tail, hV0_tail⟩ := exists_char2FoldChain r V₁ hfin1
    char2FoldChain_cons V₀ V₁ hfin feq0 bfly0 hunfold0 hfold0 ch_tail hV0_tail

/-- Every finite-dimensional vector space `E` over `K` with `d ≤ finrank K E` contains a
subspace of exact dimension `d`. -/
private lemma exists_subspace_finrank (K E : Type*) [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {d : ℕ} (hd : d ≤ Module.finrank K E) :
    ∃ V : Submodule K E, Module.finrank K V = d := by
  let b := Module.finBasis K E
  refine ⟨Submodule.span K (Set.range (b ∘ Fin.castLE hd)), ?_⟩
  rw [finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective hd)), Fintype.card_fin]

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
  have hagr_le : (Finset.univ.filter (fun x : ι => (α x) ^ D = c x)).card ≤ D := by
    calc (Finset.univ.filter (fun x : ι => (α x) ^ D = c x)).card
        = (Finset.univ.filter (fun x : ι => Q.eval (α x) = 0)).card := by
          congr 1
          ext x
          simp [Q, sub_eq_zero, ← congr_fun hpc x]
      _ ≤ Q.natDegree := card_filter_eval_eq_zero_le hα hQne
      _ = D := WithBot.coe_injective (by rwa [Polynomial.degree_eq_natDegree hQne] at hQ_d)
  have := card_filter_eq_add_hammingDist (fun x : ι => (α x) ^ D) c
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
  have hcard_r : ∀ r : Fin (k + 1), Fintype.card (fam.Dom r) = 32 * 2 ^ (k - r.val) := fun r => by
    change Fintype.card (ch.V r) = _
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, ch.hfin r, pow_add]
    ring
  have hfold_fam : ∀ (r : Fin k) (c : fam.Dom r.castSucc → F), c ∈ fam.code r.castSucc →
      ∀ β : F, foldWord fam r c β ∈ fam.code r.succ := fun r c hc β => by
    convert (fam.code r.succ).add_mem (ch.hfold r c hc 0)
      ((fam.code r.succ).smul_mem β (ch.hfold r c hc 1)) using 1
    ext y
    simp [foldWord, fiberDecomp, Fin.sum_univ_two, fam]
  have hmd : ∀ r : Fin (k + 1),
      minDist (fam.code r : Set (fam.Dom r → F)) = (28 * 2 ^ (k - r.val) + 1 : ℕ) := fun r => by
    have hpow : 1 ≤ 2 ^ (k - r.val) := Nat.one_le_two_pow
    have hcardV : Fintype.card (ch.V r) = 32 * 2 ^ (k - r.val) := hcard_r r
    convert minDist_reedSolomon (α := fun x : ch.V r => x.val) (k := 4 * 2 ^ (k - r.val))
      Subtype.val_injective (by omega) (by omega) using 2
    omega
  refine ⟨fam, fun x => x.val ^ (4 * 2 ^ k), hcard_r, fun r => ?_, hfold_fam,
    fun c hc => honestProver_accepts_of_forwardFold fam hfold_fam hc, fun r =>
      ⟨hmd r, exists_minDist_witness_of_nontrivial (hmd r), ?_⟩, ?_, ?_, ?_⟩
  · have hpow : 1 ≤ 2 ^ (k - r.val) := Nat.one_le_two_pow
    have hcardV : Fintype.card (ch.V r) = 32 * 2 ^ (k - r.val) := hcard_r r
    exact finrank_reedSolomon (α := fun x : ch.V r => x.val) Subtype.val_injective (by omega)
  · have hpow : 1 ≤ 2 ^ (k - r.val) := Nat.one_le_two_pow
    rw [hcard_r r, div_lt_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
    push_cast
    linarith
  · obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_wt⟩ := exists_minDist_witness_of_nontrivial (hmd 0)
    have hwt : hammingDist c₀ 0 = 28 * 2 ^ k + 1 := by simpa using hc₀_wt
    have hpow : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    exact ⟨c₀, hc₀_mem, hc₀_ne, hwt, by omega⟩
  · rw [show Fintype.card (fam.Dom 0) = 32 * 2 ^ k by simpa using hcard_r 0]
    push_cast
    rw [mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
    norm_num
  · intro c hc
    have hge : Fintype.card (ch.V 0) - 4 * 2 ^ k ≤
        hammingDist (fun x : fam.Dom 0 => x.val ^ (4 * 2 ^ k)) c :=
      monomial_far_from_reedSolomon (α := fun x : ch.V 0 => x.val) Subtype.val_injective
        (4 * 2 ^ k) (by simpa [fam] using hc)
    have hpow : 0 < 2 ^ k := Nat.one_le_two_pow
    have hcard0 : Fintype.card (ch.V 0) = 32 * 2 ^ k := by simpa using hcard_r 0
    omega

end Cslib.Code.LinearCodeIOPP
