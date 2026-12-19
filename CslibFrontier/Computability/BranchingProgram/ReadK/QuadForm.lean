/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadK.RectangleCover
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticForm
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean quadratic-form lower bounds for syntactic read-`k` branching programs

Combines the balanced rectangle cover (`NBP.exists_balancedRectangle_cover_of_isReadK`) with a
three-block quadratic form decomposition (`quadForm_split_three`) and Lindsey's lemma over `𝔽₂`
(`Matrix.sq_sum_bilinear_mul_two_pow_rank_le`) to prove general read-`k` lower bounds for Boolean
quadratic forms `BitString.quadForm Q` whose polar matrix `Q + Qᵀ` has high `blockRank` on every
balanced disjoint pair [Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993].

## Main results

* `Cslib.BranchingPrograms.card_quadForm_true_ge`: any quadratic form with nonzero polar matrix
  accepts at least `2 ^ m / 4` inputs.
* `Cslib.BranchingPrograms.quadForm_split_three`: three-block decomposition of `v ⬝ᵥ Q *ᵥ v`.
* `Cslib.BranchingPrograms.BalancedRectangle.card_mul_two_pow_blockRank_le_of_subset_quadForm`:
  Lindsey's lemma rectangle bound for quadratic forms.
* `Cslib.BranchingPrograms.quadForm_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.quadForm_readK_bp_lower_bound`: general Boolean quadratic-form read-`k`
  `NBP` and `BranchingProgram` lower bounds from `blockRank`.

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix Cslib.BitString
open scoped BigOperators

/-! ### Explicit Boolean quadratic forms and Lindsey's lemma -/

/-- Polarization identity over `𝔽₂`: summing a quadratic form over a 4-point affine translate
`{v, v + u, v + w, v + u + w}` recovers the polar bilinear pairing `u ⬝ᵥ (Q + Qᵀ) *ᵥ w`. -/
private theorem quadForm_polar_sum {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (v u w : Fin m → ZMod 2) :
    v ⬝ᵥ Q *ᵥ v + (v + u) ⬝ᵥ Q *ᵥ (v + u) + (v + w) ⬝ᵥ Q *ᵥ (v + w) +
      (v + u + w) ⬝ᵥ Q *ᵥ (v + u + w) = u ⬝ᵥ (Q + Qᵀ) *ᵥ w := by
  have hadd (a b : Fin m → ZMod 2) :
      (a + b) ⬝ᵥ Q *ᵥ (a + b) = a ⬝ᵥ Q *ᵥ a + b ⬝ᵥ Q *ᵥ b + a ⬝ᵥ (Q + Qᵀ) *ᵥ b := by
    have hcomm : b ⬝ᵥ Q *ᵥ a = a ⬝ᵥ Qᵀ *ᵥ b := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, Matrix.add_mulVec, hcomm]
    ring
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [hadd (v + u) w, hadd v u, hadd v w, add_dotProduct]
  linear_combination (2 * (v ⬝ᵥ Q *ᵥ v) + u ⬝ᵥ Q *ᵥ u + w ⬝ᵥ Q *ᵥ w +
    v ⬝ᵥ (Q + Qᵀ) *ᵥ u + v ⬝ᵥ (Q + Qᵀ) *ᵥ w) * h2

/-- Any quadratic form `BitString.quadForm Q` over `𝔽₂` with nonzero polar matrix `Q + Qᵀ ≠ 0`
accepts at least a quarter of all Boolean inputs: `2 ^ m ≤ 4 * #{x | quadForm Q x = true}`. -/
theorem card_quadForm_true_ge {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (hQ : Q + Qᵀ ≠ 0) :
    2 ^ m ≤ 4 * #{x : Fin m → Bool | BitString.quadForm Q x = true} := by
  classical
  obtain ⟨i, j, hij_nz⟩ : ∃ i j : Fin m, (Q + Qᵀ) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Matrix.ext h)
  have hij_one : (Q + Qᵀ) i j = 1 := ZMod.eq_one_of_ne_zero hij_nz
  let T : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v => v ⬝ᵥ Q *ᵥ v = 1
  have hcard_eq : #{x : Fin m → Bool | BitString.quadForm Q x = true} = #T :=
    card_equiv (toZModSpace (Fin m)).toEquiv fun x => by
      simp only [T, mem_filter, mem_univ, true_and, BitString.quadForm_eq_bitEquiv, bitEquiv,
        RingEquiv.coe_mk, Equiv.coe_fn_mk, decide_eq_true_iff]
      rfl
  let ei : Fin m → ZMod 2 := Pi.single i 1
  let ej : Fin m → ZMod 2 := Pi.single j 1
  let shifts : Finset (Fin m → ZMod 2) := {0, ei, ej, ei + ej}
  have huniv : (Finset.univ : Finset (Fin m → ZMod 2)) ⊆
      shifts.biUnion fun s => T.image (· + s) := fun v _ => by
    have hpolar : v ⬝ᵥ Q *ᵥ v + (v + ei) ⬝ᵥ Q *ᵥ (v + ei) + (v + ej) ⬝ᵥ Q *ᵥ (v + ej) +
        (v + ei + ej) ⬝ᵥ Q *ᵥ (v + ei + ej) = 1 := by
      rw [quadForm_polar_sum, single_dotProduct, mulVec_single]
      simpa only [one_mul, mul_one, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, col_apply] using hij_one
    have hhit : ∃ s ∈ shifts, v + s ∈ T := by
      by_contra hnone
      push Not at hnone
      have h0 (s) (hs : s ∈ shifts) : (v + s) ⬝ᵥ Q *ᵥ (v + s) = 0 :=
        ZMod.ne_one_iff_eq_zero.mp (by simpa [T] using hnone s hs)
      have h00 : v ⬝ᵥ Q *ᵥ v = 0 := by simpa using h0 0 (by simp [shifts])
      have h0ij : (v + ei + ej) ⬝ᵥ Q *ᵥ (v + ei + ej) = 0 := by
        simpa [add_assoc] using h0 (ei + ej) (by simp [shifts])
      rw [h00, h0 ei (by simp [shifts]), h0 ej (by simp [shifts]), h0ij] at hpolar
      exact absurd hpolar (by decide)
    obtain ⟨s, hs, hvs⟩ := hhit
    have hadd_self : (v + s) + s = v := funext fun t => by
      rcases ZMod.eq_zero_or_one (s t) with h | h <;>
        simp [Pi.add_apply, add_assoc, h, show (1 : ZMod 2) + 1 = 0 by decide]
    exact mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨v + s, hvs, hadd_self⟩⟩
  have hshifts_card : #shifts ≤ 4 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) 1)) 1)
  rw [hcard_eq]
  calc 2 ^ m = #(Finset.univ : Finset (Fin m → ZMod 2)) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    _ ≤ #(shifts.biUnion fun s => T.image (· + s)) := card_le_card huniv
    _ ≤ #shifts * #T :=
        card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans_eq (by simp))
    _ ≤ 4 * #T := Nat.mul_le_mul_right _ hshifts_card

/-- Quadratic form decomposition into three disjoint coordinate blocks `A`, `B`, `C = (A ∪ B)ᶜ`:
`v ⬝ᵥ Q *ᵥ v = g(u, z) + h(w, z) + u ⬝ᵥ (Q + Qᵀ)_{A,B} *ᵥ w`. -/
theorem quadForm_split_three {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (A B : Finset (Fin m)) (hAB : Disjoint A B) (v : Fin m → ZMod 2)
    (u : A → ZMod 2) (w : B → ZMod 2) (z : ↥(A ∪ B)ᶜ → ZMod 2)
    (hvA : ∀ i : A, v i.val = u i) (hvB : ∀ j : B, v j.val = w j)
    (hvC : ∀ k : ↥(A ∪ B)ᶜ, v k.val = z k) :
    v ⬝ᵥ Q *ᵥ v =
      ((∑ i : A, ∑ j : A, u i * Q i.val j.val * u j) +
       (∑ i : A, ∑ j : ↥(A ∪ B)ᶜ, u i * (Q + Qᵀ) i.val j.val * z j) +
       (∑ i : ↥(A ∪ B)ᶜ, ∑ j : ↥(A ∪ B)ᶜ, z i * Q i.val j.val * z j)) +
      ((∑ i : B, ∑ j : B, w i * Q i.val j.val * w j) +
       (∑ i : B, ∑ j : ↥(A ∪ B)ᶜ, w i * (Q + Qᵀ) i.val j.val * z j)) +
      u ⬝ᵥ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m)) *ᵥ w := by
  have hsplit (f : Fin m → ZMod 2) :
      ∑ i : Fin m, f i = (∑ i : A, f i.val) + (∑ j : B, f j.val) + (∑ k : ↥(A ∪ B)ᶜ, f k.val) := by
    rw [Finset.sum_coe_sort A, Finset.sum_coe_sort B, Finset.sum_coe_sort (A ∪ B)ᶜ,
      ← Finset.sum_union hAB, ← Finset.sum_union disjoint_compl_right, union_compl]
  sum_ring [dotProduct, mulVec, hsplit, submatrix_apply, Matrix.add_apply, transpose_apply,
    hvA, hvB, hvC]

/-- **Balanced rectangle bound for quadratic forms via Lindsey's lemma**: if a balanced
`s`-rectangle `R` is contained in `{x | BitString.quadForm Q x = true}`, then
`R.toSet.ncard * 2 ^ ((Q + Qᵀ).blockRank R.left R.right) ≤ 2 ^ m`. -/
theorem BalancedRectangle.card_mul_two_pow_blockRank_le_of_subset_quadForm
    {m s : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (R : BalancedRectangle m Bool s)
    (hsub : R.toSet ⊆ {x | BitString.quadForm Q x = true}) :
    R.toSet.ncard *
      2 ^ ((Q + Qᵀ).blockRank (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m))) ≤ 2 ^ m := by
  classical
  let R' : BalancedRectangle m (ZMod 2) s := R.mapEquiv bitEquiv.symm.toEquiv
  let A := R'.left
  let B := R'.right
  let C : Finset (Fin m) := (A ∪ B)ᶜ
  let M : Matrix A B (ZMod 2) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  have hrank : M.rank = (Q + Qᵀ).blockRank (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m)) :=
    ((Q + Qᵀ).blockRank_eq_rank (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m))).symm
  have hsub' : ∀ v ∈ R'.toSet, v ⬝ᵥ Q *ᵥ v = 1 := fun v hv => by
    have hq : BitString.quadForm Q (bitEquiv ∘ v) = true := hsub hv
    rw [BitString.quadForm_eq_bitEquiv] at hq
    have hvec : toZModSpace (Fin m) (bitEquiv ∘ v) = v :=
      funext fun i => bitEquiv.symm_apply_apply _
    rw [hvec] at hq
    simpa [bitEquiv] using hq
  have hslice_bound (z : C → ZMod 2) :
      #(R'.leftSlice z) * #(R'.rightSlice z) * 2 ^ M.rank ≤ 2 ^ #A * 2 ^ #B := by
    let gZ (u : A → ZMod 2) : ZMod 2 := (∑ i : A, ∑ j : A, u i * Q i.val j.val * u j) +
      (∑ i : A, ∑ j : C, u i * (Q + Qᵀ) i.val j.val * z j) +
      (∑ i : C, ∑ j : C, z i * Q i.val j.val * z j)
    let hZ (w : B → ZMod 2) : ZMod 2 := (∑ i : B, ∑ j : B, w i * Q i.val j.val * w j) +
      (∑ i : B, ∑ j : C, w i * (Q + Qᵀ) i.val j.val * z j)
    have hlindsey := Matrix.sq_sum_bilinear_mul_two_pow_rank_le M (R'.leftSlice z) (R'.rightSlice z)
      (fun u => (-1 : ℝ) ^ (gZ u).val) (fun w => (-1 : ℝ) ^ (hZ w).val) (by simp) (by simp)
    have hsum_eq : ∑ u ∈ R'.leftSlice z, ∑ w ∈ R'.rightSlice z,
        (-1 : ℝ) ^ (gZ u).val * (-1 : ℝ) ^ (hZ w).val * (-1 : ℝ) ^ (u ⬝ᵥ M *ᵥ w).val =
        -((#(R'.leftSlice z) : ℝ) * #(R'.rightSlice z)) := by
      rw [sum_congr rfl fun u hu => sum_congr rfl fun w hw =>
        show (-1 : ℝ) ^ (gZ u).val * (-1 : ℝ) ^ (hZ w).val * (-1 : ℝ) ^ (u ⬝ᵥ M *ᵥ w).val = -1 by
          have hsum1 : gZ u + hZ w + u ⬝ᵥ M *ᵥ w = 1 :=
            (quadForm_split_three Q A B R.disjoint (R'.glue z u w) u w z
              (R'.glue_left z u w) (R'.glue_right z u w) (R'.glue_compl z u w)).symm.trans
              (hsub' _ ((R'.mem_glue_iff z u w).mpr ⟨hu, hw⟩))
          simp only [← ZMod.neg_one_pow_val_add, hsum1, show (1 : ZMod 2).val = 1 from rfl,
            pow_one]]
      simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_mul,
        mul_comm (#(R'.leftSlice z) : ℝ)]
    rw [hsum_eq, neg_sq, Fintype.card_coe, Fintype.card_coe,
      mul_assoc ((#(R'.leftSlice z) : ℝ) * _)] at hlindsey
    have hnat : (#(R'.leftSlice z) * #(R'.rightSlice z)) ^ 2 * 2 ^ M.rank ≤
        #(R'.leftSlice z) * #(R'.rightSlice z) * (2 ^ #A * 2 ^ #B) := by
      exact_mod_cast hlindsey
    rcases Nat.eq_zero_or_pos (#(R'.leftSlice z) * #(R'.rightSlice z)) with h0 | hpos
    · simp [h0]
    · exact Nat.le_of_mul_le_mul_left (by rwa [← mul_assoc, ← sq]) hpos
  have hcards : #C + #A + #B = m := by
    rw [add_assoc, ← card_union_of_disjoint R'.disjoint, card_compl_add_card, Fintype.card_fin]
  rw [← R.ncard_mapEquiv bitEquiv.symm.toEquiv, R'.ncard_eq_sum_slice, ← hrank, Finset.sum_mul]
  calc ∑ z : C → ZMod 2, #(R'.leftSlice z) * #(R'.rightSlice z) * 2 ^ M.rank
      ≤ ∑ _z : C → ZMod 2, (2 ^ #A * 2 ^ #B) := sum_le_sum fun z _ => hslice_bound z
    _ = 2 ^ (#C + #A + #B) := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_coe, ZMod.card,
          pow_add, pow_add, mul_assoc]
    _ = 2 ^ m := by rw [hcards]

/-- **General Boolean quadratic-form read-`k` NBP lower bound**
[Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993]: if the polar matrix `Q + Qᵀ`
over `𝔽₂` has `blockRank ≥ r ≥ 1` across every disjoint pair of coordinate sets of size at least
`m / (16 * 4 ^ k)`, then every syntactic read-`k`-times Boolean `NBP` computing
`BitString.quadForm Q` satisfies `2 ^ r ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem quadForm_readK_nbp_lower_bound
    {m n k r : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (P : NBP (Fin m) Bool n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B →
      m / (16 * 4 ^ k) ≤ A.card → m / (16 * 4 ^ k) ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (hcomp : ∀ x, P.Accepts x ↔ BitString.quadForm Q x = true) :
    2 ^ r ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2) := by
  classical
  set s := m / (16 * 4 ^ k)
  have h2s : 2 * s ≤ m :=
    (Nat.mul_le_mul_right s (le_trans (by decide : 2 ≤ 16)
      (Nat.le_mul_of_pos_right 16 (by positivity)))).trans (Nat.mul_div_le m _)
  have hQ_nz : Q + Qᵀ ≠ 0 := by
    intro h0
    obtain ⟨A, _, hAcard⟩ := exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (n := s)
      (by
        rw [card_univ, Fintype.card_fin]
        omega)
    have hAc_ge : s ≤ #Aᶜ := by
      have := card_compl_add_card A
      rw [hAcard, Fintype.card_fin] at this
      omega
    obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hAc_ge
    have hr0 := hrank A B (disjoint_of_subset_right hBsub disjoint_compl_right)
      (le_of_eq hAcard.symm) (le_of_eq hBcard.symm)
    rw [h0, Matrix.blockRank_eq_rank] at hr0
    change r ≤ (0 : Matrix (↑A : Set (Fin m)) (↑B : Set (Fin m)) (ZMod 2)).rank at hr0
    rw [Matrix.rank_zero] at hr0
    omega
  obtain ⟨cover, hlen, hsub, hcov⟩ := P.exists_balancedRectangle_cover_of_isReadK hk hread hm
  have hT_ge : 2 ^ m ≤ 4 * ({x : Fin m → Bool | P.Accepts x} : Set _).ncard := by
    rw [Set.ncard_eq_toFinset_card', show ({x : Fin m → Bool | P.Accepts x} : Set _).toFinset =
      Finset.univ.filter fun x : Fin m → Bool => BitString.quadForm Q x = true from
      Finset.ext fun x => by simp [hcomp x]]
    exact card_quadForm_true_ge Q hQ_nz
  have hcov_mul :
      ({x : Fin m → Bool | P.Accepts x} : Set _).ncard * 2 ^ r ≤ cover.length * 2 ^ m :=
    BalancedRectangle.ncard_mul_le_of_cover {x | P.Accepts x} cover (2 ^ r) (2 ^ m) hcov
      fun R hR =>
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (hrank R.left R.right R.disjoint R.card_left R.card_right))).trans
          (R.card_mul_two_pow_blockRank_le_of_subset_quadForm Q
            fun x hx => (hcomp x).mp (hsub R hR hx))
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ m)
  calc 2 ^ r * 2 ^ m = 2 ^ m * 2 ^ r := mul_comm _ _
    _ ≤ (4 * ({x : Fin m → Bool | P.Accepts x} : Set _).ncard) * 2 ^ r :=
        Nat.mul_le_mul_right _ hT_ge
    _ = 4 * (({x : Fin m → Bool | P.Accepts x} : Set _).ncard * 2 ^ r) := by ring
    _ ≤ 4 * (cover.length * 2 ^ m) := Nat.mul_le_mul_left _ hcov_mul
    _ ≤ 4 * ((P.wireCount + 1) ^ (4 * k ^ 2) * 2 ^ m) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlen)
    _ = 4 * (P.wireCount + 1) ^ (4 * k ^ 2) * 2 ^ m := by ring

/-- **General Boolean quadratic-form read-`k` deterministic branching program lower bound**:
under the same block-rank hypothesis on `Q + Qᵀ`, every syntactic read-`k`-times deterministic
Boolean `BranchingProgram` computing `BitString.quadForm Q` satisfies
`2 ^ r ≤ 4 * (3 * P.size + 2) ^ (4 * k ^ 2)`. -/
theorem quadForm_readK_bp_lower_bound
    {m k r : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (P : BranchingProgram (Fin m) Bool)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B →
      m / (16 * 4 ^ k) ≤ A.card → m / (16 * 4 ^ k) ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (hcomp : ∀ x, P.eval x = BitString.quadForm Q x) :
    2 ^ r ≤ 4 * (3 * P.size + 2) ^ (4 * k ^ 2) := by
  have hlb := quadForm_readK_nbp_lower_bound Q P.toNBP hk hread.toNBP hm hr_pos hrank
    fun x => by rw [P.accepts_toNBP_iff, hcomp x]
  have hwc : P.toNBP.wireCount + 1 ≤ 3 * P.size + 2 := by
    have := P.wireCount_toNBP_le_card_add_one
    simp only [Fintype.card_bool] at this
    omega
  exact hlb.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hwc _))

end Cslib.BranchingPrograms
