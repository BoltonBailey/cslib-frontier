/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.Folding
public import CslibFrontier.Crypto.Protocols.ZK.Folding

/-!
# Reed–Solomon Linear Folding as a `ZK.FoldingScheme`

Instantiates `Cslib.Crypto.Protocols.ZK.FoldingScheme` for two-to-one random linear combination
folding of Reed–Solomon codewords `Cslib.Code.reedSolomon α k` ([ReedSolomon1960];
[BenSassonBentovHoreshRiabzev2018], Section 2.1, Eq. (3), pp. 14:10-14:11 / PDF pp. 10-11;
[BenSassonCarmonIshaiKoppartySaraf2020], locator not verified):

* **Instances**: received words `U : ι → F` over evaluation points `α : ι → F`.
* **Witnesses**: low-degree polynomials `p : F[X]` with `p.degree < k` evaluating to `U` on `α`
  (matching `Cslib.Code.mem_reedSolomon` for all `k : ℕ`).
* **Folding map**: `(U₁, U₂) ↦ U₁ + r • U₂` on words and `(p₁, p₂) ↦ p₁ + C r * p₂` on witnesses.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.rsLinearFoldingScheme`: two-to-one Reed–Solomon random linear
  combination `ZK.FoldingScheme`.
* `Cslib.Crypto.Protocols.FRI.rsLinearExtract`: algebraic two-point Vandermonde extractor
  recovering `(p₁, p₂)` from two distinct accepting challenges.

## Main results

* `Cslib.Crypto.Protocols.FRI.rsLinearFoldingScheme_exists_rel_iff_mem_reedSolomon`: witness
  existence for `rsLinearFoldingScheme α k` coincides with `Cslib.Code.reedSolomon α k`.
* `Cslib.Crypto.Protocols.FRI.rsLinearFoldingScheme_complete`: folding completeness over any
  field `F`.
* `Cslib.Crypto.Protocols.FRI.rsLinearFoldingScheme_twoSpecialSoundness`: unconditional
  `2`-special soundness over any field `F` via `rsLinearExtract`.
* `Cslib.Crypto.Protocols.FRI.rsLinearFoldingScheme_soundness`: interactive folding soundness
  error `≤ 1 / |F|` in `ℝ≥0` over any finite field `F`.
* `Cslib.Crypto.Protocols.FRI.rsLinearFoldingScheme_accumFold_invariant`: iterated `N`-step batch
  folding preserves membership in `Cslib.Code.reedSolomon α k`.
* `Cslib.Crypto.Protocols.FRI.mem_reedSolomon_of_fold2_mem_reedSolomon`: two-point soundness
  converse to `FRI.fold2_mem_reedSolomon`, lifting two folded codewords via
  `rsLinearFoldingScheme_twoSpecialSoundness` back to the unfolded Reed–Solomon coset.

## References

* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960].
* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev, *Fast Reed–Solomon Interactive Oracle Proofs
  of Proximity*][BenSassonBentovHoreshRiabzev2018], ICALP 2018, LIPIcs vol. 107, Art. 14,
  Section 2.1 (FRI overview and random linear folding
  `Q^{(1)}(x^{(0)}, Y) = P_0^{(1)}(Y) + x^{(0)} P_1^{(1)}(Y)`, Eq. (3), printed pp. 14:10-14:11 /
  PDF pp. 10-11).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020] (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.FRI

open Polynomial Cslib.Code Cslib.Crypto.Protocols
open scoped NNReal

section RSLinearFolding

variable {F ι : Type*} [Field F]

/-- Two-to-one random linear combination folding scheme for the Reed–Solomon code
`Cslib.Code.reedSolomon α k`: instances are words `U : ι → F`, witnesses are polynomials `p : F[X]`
with `p.degree < k` and `∀ i, p.eval (α i) = U i`, and folding forms `U₁ + r • U₂` with witness
`p₁ + C r * p₂`. -/
noncomputable def rsLinearFoldingScheme (α : ι → F) (k : ℕ) :
    ZK.FoldingScheme (ι → F) F[X] Unit F Unit where
  Rel U p := p.degree < k ∧ ∀ i, p.eval (α i) = U i
  proverMsg _ _ _ _ _ := ()
  foldInstance U₁ U₂ _ r := U₁ + r • U₂
  foldWitness _ _ p₁ p₂ _ r := p₁ + C r * p₂
  foldVerify U₁ U₂ _ r U := U = U₁ + r • U₂

/-- Defining equation for `(rsLinearFoldingScheme α k).foldInstance`. -/
@[simp, scoped grind =]
theorem rsLinearFoldingScheme_foldInstance (α : ι → F) (k : ℕ) (U₁ U₂ : ι → F) (msg : Unit)
    (r : F) :
    (rsLinearFoldingScheme α k).foldInstance U₁ U₂ msg r = U₁ + r • U₂ := rfl

/-- Defining equation for `(rsLinearFoldingScheme α k).foldWitness`. -/
@[simp, scoped grind =]
theorem rsLinearFoldingScheme_foldWitness (α : ι → F) (k : ℕ) (U₁ U₂ : ι → F) (p₁ p₂ : F[X])
    (rand : Unit) (r : F) :
    (rsLinearFoldingScheme α k).foldWitness U₁ U₂ p₁ p₂ rand r = p₁ + C r * p₂ := rfl

/-- Defining equation for `(rsLinearFoldingScheme α k).foldVerify`. -/
@[simp, scoped grind =]
theorem rsLinearFoldingScheme_foldVerify (α : ι → F) (k : ℕ) (U₁ U₂ : ι → F) (msg : Unit)
    (r : F) (U : ι → F) :
    (rsLinearFoldingScheme α k).foldVerify U₁ U₂ msg r U ↔ U = U₁ + r • U₂ := Iff.rfl

/-- Witness existence for `rsLinearFoldingScheme α k` coincides with membership in
`Cslib.Code.reedSolomon α k`. -/
theorem rsLinearFoldingScheme_exists_rel_iff_mem_reedSolomon (α : ι → F) (k : ℕ) (U : ι → F) :
    (∃ p : F[X], (rsLinearFoldingScheme α k).Rel U p) ↔ U ∈ reedSolomon α k := by
  rw [mem_reedSolomon]
  exact ⟨fun ⟨p, hdeg, heval⟩ => ⟨p, hdeg, funext heval⟩,
    fun ⟨p, hdeg, heval⟩ => ⟨p, hdeg, fun i => congrFun heval i⟩⟩

/-- Algebraic two-point Vandermonde witness extractor for `rsLinearFoldingScheme`: from two folded
polynomials `q₀ = (resps 0).wit` and `q₁ = (resps 1).wit` at distinct challenges `r₀ ≠ r₁`,
recovers `p₂ = C (r₁ - r₀)⁻¹ * (q₁ - q₀)` and `p₁ = q₀ - C r₀ * p₂`. -/
noncomputable def rsLinearExtract (_ _ : ι → F) (_ : Unit) (chals : Fin 2 → F)
    (resps : Fin 2 → ZK.FoldedPair (ι → F) F[X]) : ZK.WitnessPair F[X] :=
  let p₂ := C (chals 1 - chals 0)⁻¹ * ((resps 1).wit - (resps 0).wit)
  let p₁ := (resps 0).wit - C (chals 0) * p₂
  ⟨p₁, p₂⟩

/-- **Reed–Solomon linear folding completeness**: every random linear combination `p₁ + C r * p₂`
of degree `< k` polynomials has degree `< k` and evaluates to `U₁ + r • U₂`. -/
theorem rsLinearFoldingScheme_complete (α : ι → F) (k : ℕ) :
    (rsLinearFoldingScheme α k).FoldingComplete := by
  intro U₁ U₂ p₁ p₂ ⟨hd₁, he₁⟩ ⟨hd₂, he₂⟩ _ r
  refine ⟨rfl, ?_, fun i => ?_⟩
  · exact lt_of_le_of_lt (degree_add_le p₁ (C r * p₂))
      (max_lt hd₁ (lt_of_le_of_lt (smul_eq_C_mul r ▸ degree_smul_le r p₂) hd₂))
  · simp only [rsLinearFoldingScheme_foldWitness, rsLinearFoldingScheme_foldInstance, eval_add,
      eval_mul, eval_C, he₁ i, he₂ i, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Reed–Solomon linear folding `2`-special soundness**: given any two distinct field challenges
and accepting folded polynomial pairs, `rsLinearExtract` recovers valid degree-`< k` witnesses for
both `U₁` and `U₂` unconditionally over any field `F`. -/
theorem rsLinearFoldingScheme_twoSpecialSoundness (α : ι → F) (k : ℕ) :
    (rsLinearFoldingScheme α k).FoldingKSpecialSoundness 2 rsLinearExtract := by
  intro U₁ U₂ _ chals resps hinj hacc
  have hne : chals 1 - chals 0 ≠ 0 :=
    sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
  have ⟨hv₀, hd₀, he₀⟩ := hacc 0
  have ⟨hv₁, hd₁, he₁⟩ := hacc 1
  simp only [rsLinearFoldingScheme_foldVerify] at hv₀ hv₁
  have hdeg₂ : (rsLinearExtract U₁ U₂ () chals resps).right.degree < k := by
    dsimp only [rsLinearExtract]
    exact lt_of_le_of_lt (smul_eq_C_mul (chals 1 - chals 0)⁻¹ ▸ degree_smul_le _ _)
      (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hd₁ hd₀))
  have heval₂ : ∀ i, (rsLinearExtract U₁ U₂ () chals resps).right.eval (α i) = U₂ i := by
    intro i
    have h0 := he₀ i
    have h1 := he₁ i
    rw [hv₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [hv₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [rsLinearExtract, eval_mul, eval_C, eval_sub, h0, h1]
    have hdiff : U₁ i + chals 1 * U₂ i - (U₁ i + chals 0 * U₂ i) = (chals 1 - chals 0) * U₂ i := by
      ring
    rw [hdiff, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  refine ⟨⟨?_, fun i => ?_⟩, ⟨hdeg₂, heval₂⟩⟩
  · dsimp only [rsLinearExtract]
    exact lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt hd₀ (lt_of_le_of_lt (smul_eq_C_mul (chals 0) ▸ degree_smul_le _ _) hdeg₂))
  have h0 := he₀ i
  rw [hv₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  have h2 := heval₂ i
  simp only [rsLinearExtract, eval_sub, eval_mul, eval_C] at h2 ⊢
  rw [h2, h0]
  ring

/-- **Reed–Solomon linear folding soundness `≤ 1 / |F|` in `ℝ≥0`**: over any finite field `F`,
follows in one step from `rsLinearFoldingScheme_twoSpecialSoundness` and
`ZK.FoldingScheme.kSpecialSoundness_implies_soundness`. -/
theorem rsLinearFoldingScheme_soundness [Fintype F] (α : ι → F) (k : ℕ) :
    (rsLinearFoldingScheme α k).FoldingSoundness ((1 : ℝ≥0) / (Fintype.card F : ℝ≥0)) := by
  simpa only [Nat.reduceSub, Nat.cast_one] using
    ZK.FoldingScheme.kSpecialSoundness_implies_soundness
      (rsLinearFoldingScheme_twoSpecialSoundness α k)

/-- **Iterated `N`-step Reed–Solomon batch folding invariant**: folding any list of `N` valid
Reed–Solomon codeword-polynomial steps into a valid accumulator preserves exact membership in
`Cslib.Code.reedSolomon α k` and verifier transcript acceptance. -/
theorem rsLinearFoldingScheme_accumFold_invariant (α : ι → F) (k : ℕ)
    (acc : ZK.Accumulator (ι → F) F[X]) (steps : List (ZK.AccumStep (ι → F) F[X] F Unit))
    (hacc : (rsLinearFoldingScheme α k).Rel acc.inst acc.wit)
    (hsteps : ∀ st ∈ steps, (rsLinearFoldingScheme α k).Rel st.inst st.wit) :
    ((rsLinearFoldingScheme α k).accumFold acc steps).inst ∈ reedSolomon α k ∧
      (rsLinearFoldingScheme α k).accumVerifierAccepts acc.inst
        ((rsLinearFoldingScheme α k).accumProverTranscript acc steps) := by
  have ⟨hrel, hver⟩ := ZK.FoldingScheme.accumFold_invariant
    (rsLinearFoldingScheme_complete α k) acc steps hacc hsteps
  exact ⟨(rsLinearFoldingScheme_exists_rel_iff_mem_reedSolomon α k _).mp ⟨_, hrel⟩, hver⟩

/-- **2-to-1 FRI coset folding two-point soundness**: converse to `FRI.fold2_mem_reedSolomon`.
If `FRI.fold2 g ω f` lands in `reedSolomon (cosetPoint (g ^ 2) (ω ^ 2) N) k` at two distinct
challenges `z₀ ≠ z₁`, then `rsLinearFoldingScheme_twoSpecialSoundness` extracts degree-`< k`
witnesses for `fold2Even f` and `fold2Odd g ω f`, reconstructing
`f ∈ reedSolomon (cosetPoint g ω (2 * N)) (2 * k)`. -/
theorem mem_reedSolomon_of_fold2_mem_reedSolomon {g ω : F} {N k : ℕ}
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (2 * N))
    {f : Fin (2 * N) → F} {z₀ z₁ : F} (hne : z₀ ≠ z₁)
    (hz₀ : fold2 g ω f z₀ ∈ reedSolomon (cosetPoint (g ^ 2) (ω ^ 2) N) k)
    (hz₁ : fold2 g ω f z₁ ∈ reedSolomon (cosetPoint (g ^ 2) (ω ^ 2) N) k) :
    f ∈ reedSolomon (cosetPoint g ω (2 * N)) (2 * k) := by
  obtain ⟨q₀, hq₀⟩ := (rsLinearFoldingScheme_exists_rel_iff_mem_reedSolomon _ k _).mpr hz₀
  obtain ⟨q₁, hq₁⟩ := (rsLinearFoldingScheme_exists_rel_iff_mem_reedSolomon _ k _).mpr hz₁
  let resps : Fin 2 → ZK.FoldedPair (Fin N → F) F[X] :=
    ![⟨fold2 g ω f z₀, q₀⟩, ⟨fold2 g ω f z₁, q₁⟩]
  let ext := rsLinearExtract (fold2Even f) (fold2Odd g ω f) () ![z₀, z₁] resps
  have ⟨⟨hd₀, he₀⟩, ⟨hd₁, he₁⟩⟩ :=
    rsLinearFoldingScheme_twoSpecialSoundness (cosetPoint (g ^ 2) (ω ^ 2) N) k
      (fold2Even f) (fold2Odd g ω f) () ![z₀, z₁] resps
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact absurd hij hne | exact absurd hij.symm hne)
      (Fin.forall_fin_two.mpr ⟨⟨rfl, hq₀⟩, ⟨rfl, hq₁⟩⟩)
  refine mem_reedSolomon.mpr ⟨reconstructPoly 2 ![ext.left, ext.right],
    degree_reconstructPoly_lt two_pos (Fin.forall_fin_two.mpr ⟨hd₀, hd₁⟩), funext fun i => ?_⟩
  let j : Fin N := ⟨i.val % N, Nat.mod_lt i.val hN⟩
  let t : Fin 2 := ⟨i.val / N, (Nat.div_lt_iff_lt_mul hN).mpr i.isLt⟩
  have hi : fiberIdx j t = i := Fin.ext <| by
    simp only [fiberIdx, j, t]
    rw [mul_comm (i.val / N), add_comm, Nat.div_add_mod]
  have h0 : foldComp g ω f 0 j = fold2Even f j :=
    congrFun (fold2Even_eq_foldComp (g := g) (ω := ω) f).symm j
  have h1 : foldComp g ω f 1 j = fold2Odd g ω f j :=
    congrFun (fold2Odd_eq_foldComp hN hω f).symm j
  rw [← hi, ← reconstruct_foldComp hg (by simpa only [Nat.cast_ofNat] using h2) hN hω f j t,
    eval_reconstructPoly]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    cosetPoint_pow_eq g ω hN hω, fiberIdx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt,
    Fin.eta, ext, he₀, he₁, h0, h1]

end RSLinearFolding

-- Non-vacuity check over any finite field `F` with `α = ![0, 1, 2]` and `k = 2`: witnesses
-- completeness, `FoldingSoundness (1 / |F|)`, an unsatisfiable word `![0, 0, 1] ∉ RS[α, 2]`, and
-- accumulator folding with verifier transcript replay.
private example {F : Type} [Field F] [Fintype F] :
    let α : Fin 3 → F := ![0, 1, 2]
    let S := rsLinearFoldingScheme α 2
    let acc0 : ZK.Accumulator (Fin 3 → F) F[X] := ⟨![1, 1, 1], C 1⟩
    let step1 : ZK.AccumStep (Fin 3 → F) F[X] F Unit := ⟨![0, 1, 2], X, 2, ()⟩
    S.FoldingComplete ∧ S.FoldingSoundness ((1 : ℝ≥0) / (Fintype.card F : ℝ≥0)) ∧
      (¬ ∃ p, S.Rel ![0, 0, 1] p) ∧
      (S.accumFold acc0 [step1]).inst ∈ reedSolomon α 2 ∧
      (S.accumFold acc0 [step1]).inst =
        S.accumVerifierFold acc0.inst (S.accumProverTranscript acc0 [step1]) := by
  let α : Fin 3 → F := ![0, 1, 2]
  let acc0 : ZK.Accumulator (Fin 3 → F) F[X] := ⟨![1, 1, 1], C 1⟩
  let step1 : ZK.AccumStep (Fin 3 → F) F[X] F Unit := ⟨![0, 1, 2], X, 2, ()⟩
  have hacc0 : (rsLinearFoldingScheme α 2).Rel acc0.inst acc0.wit :=
    ⟨lt_of_le_of_lt degree_C_le (by decide), fun i => by fin_cases i <;> simp [acc0]⟩
  have hst1 : (rsLinearFoldingScheme α 2).Rel step1.inst step1.wit :=
    ⟨by
        rw [degree_X]
        decide,
      fun i => by fin_cases i <;> simp [step1, α]⟩
  refine ⟨rsLinearFoldingScheme_complete α 2, rsLinearFoldingScheme_soundness α 2, ?_,
    (rsLinearFoldingScheme_accumFold_invariant α 2 acc0 [step1] hacc0 (by simp [hst1])).1,
    (rsLinearFoldingScheme α 2).accumFold_inst_eq_verifierFold acc0 [step1]⟩
  rintro ⟨p, hdeg, heval⟩
  have hp0 := heval 0
  have hp1 := heval 1
  have hp2 := heval 2
  have hlin : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hgt : (2 : WithBot ℕ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      simp [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg hgt)]
  rw [hlin] at hp0 hp1 hp2
  simp only [eval_add, eval_C, eval_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, mul_zero, add_zero, mul_one] at hp0 hp1 hp2
  rw [hp0, zero_add] at hp1 hp2
  rw [hp1, zero_mul] at hp2
  exact zero_ne_one hp2

end Cslib.Crypto.Protocols.FRI
