/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.Basic
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.MiddleState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block unification for depth-2 `QAC⁰` circuits computing `Fanout_n`

This internal module proves Steps 2 and 4 of the Padé–Fenner–Grier–Thierauf (2020) depth-2 `QAC⁰`
lower bound for clean `Fanout_n` when `n ≥ 3`:

1. **Rank-2 product-state dichotomy for `czOn`** (`czSign_factor_dichotomy`): an elementary `2 × 2`
   determinant test shows that if `czSign D · ∏ α` factors across `D = U ⊔ V`, then either some
   coordinate has vanishing `true`-amplitude or all coordinates on one side have vanishing
   `false`-amplitude.
2. **Outside-control target structure** (`fanout_outsideControl_structure`): at most one target
   wire `j` can lie outside the control wire's `L₁`-block `S₁ = ctrlBlock1 C`; moreover, any such
   target must share the control wire's `L₂`-block `Dc = ctrlBlock2 C`, and no target in `S₁` can
   then belong to `Dc`.
3. **Split-`L₂`-block overlap contradiction** (`fanout_case1_contradiction`): when `n ≥ 3`, at
   least two targets lie in `S₁`, giving an input `yStar` with `lhsDelta C yStar ≤ 1/4`. For any
   target `t ∈ S₁` with `blockOf C.l2 t ≠ Dc`, the right-hand reduced overlap vanishes by single-
   qubit orthogonality on `t`, whereas the left-hand bilinear Parseval norm is strictly positive.
4. **Block unification** (`fanout_all_targets_in_ctrlBlocks`): combining Steps 2 and 4 forces
   every target wire into `ctrlBlock1 C ∩ ctrlBlock2 C` (`TargetsInCtrlBlocks C`).

## Main results

* `Cslib.Quantum.QAC0Depth2Parity.fanout_all_targets_in_ctrlBlocks`: for `n ≥ 3`, any depth-2
  `QAC⁰` circuit cleanly computing `Fanout_n` places every target wire in both `ctrlBlock1 C` and
  `ctrlBlock2 C`.

## Implementation notes

All intermediate helpers (`rhsBlock`, `OutsideControlData`, `OutsideControlStructure`, `case1MkZ`)
are `private` to this module; only `fanout_all_targets_in_ctrlBlocks` is exported for the top-level
`QAC0Depth2Parity` driver. Multi-part invariants for outside-control targets are packaged in
`Prop`-valued structures (`OutsideControlWitness`, `OutsideControlData`, `OutsideControlSingle`,
`OutsideControlStructure`) rather than nested conjunctions.

## References

* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
-/

public section

namespace Cslib.Quantum.QAC0Depth2Parity

open Matrix Finset Cslib.Quantum

/-! ### 1. Rank-2 product-state dichotomy for `czOn` and local helpers -/

section DichotomyHelpers

variable {N : ℕ}

private lemma gate1_true_eq_zero_of_false_eq_zero (u : Gate 1) (b : Bool)
    (h0 : gate1Entry u false b = 0) : gate1Entry u true (!b) = 0 := by
  have hcol := gate1_orth_cols u
  have hunit := gate1_unit_vec u b
  have hne : gate1Entry u true b ≠ 0 := fun h => by simp [h0, h] at hunit
  cases b
  · rw [h0, star_zero, zero_mul, zero_add] at hcol
    exact (mul_eq_zero.mp hcol).resolve_left (star_ne_zero.mpr hne)
  · rw [h0, mul_zero, zero_add] at hcol
    exact star_eq_zero.mp ((mul_eq_zero.mp hcol).resolve_right hne)

private lemma prod_mergeSub {M : Type*} [CommMonoid M]
    (S : Finset (Fin N)) (f : Fin N → Bool → M) (u v : Fin N → Bool) :
    (∏ q : Fin N, f q (mergeSub S u v q)) =
      (∏ q ∈ S, f q (u q)) * (∏ q ∈ Sᶜ, f q (v q)) := by
  rw [← Finset.prod_mul_prod_compl S]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ hq => by rw [mergeSub_mem hq])
    (Finset.prod_congr rfl fun _ hq => by rw [mergeSub_not_mem (Finset.mem_compl.mp hq)])

private lemma exists_nonzero_prod_unit (S : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∃ z : Fin N → Bool, ∏ q ∈ S, α q (z q) ≠ 0 := by
  classical
  refine ⟨fun q => if α q false ≠ 0 then false else true,
    Finset.prod_ne_zero_iff.mpr fun q hq => ?_⟩
  dsimp only
  split_ifs with h
  · exact h
  · push Not at h
    intro ht
    have hu := hunit q hq
    simp [h, ht] at hu

private lemma prod_sub_eq_extend (V : Finset (Fin N)) (f : Fin N → Bool → ℂ)
    (v : {q // q ∈ V} → Bool) :
    (∏ q : {q // q ∈ V}, f q.val (v q)) =
      ∏ q ∈ V, f q (if h : q ∈ V then v ⟨q, h⟩ else false) := by
  rw [← Finset.prod_coe_sort V]
  exact Finset.prod_congr rfl fun q _ => by simp [q.property]

/-- Elementary `2 × 2` determinant proof of the rank-2 product-state dichotomy for `czOn`. -/
private lemma czSign_factor_dichotomy {D U V : Finset (Fin N)}
    (hUV : U ∪ V = D) (hdisj : Disjoint U V) (α : Fin N → Bool → ℂ)
    (g h : (Fin N → Bool) → ℂ)
    (hg : ∀ z₁ z₂, (∀ q ∈ U, z₁ q = z₂ q) → g z₁ = g z₂)
    (hh : ∀ z₁ z₂, (∀ q ∈ V, z₁ q = z₂ q) → h z₁ = h z₂)
    (hfac : ∀ z : Fin N → Bool, czSign D z * (∏ q ∈ D, α q (z q)) = g z * h z) :
    (∃ q ∈ U, α q true = 0) ∨ (∃ q ∈ V, α q true = 0) ∨
      (∀ q ∈ U, α q false = 0) ∨ (∀ q ∈ V, α q false = 0) := by
  by_contra! hnot
  rcases hnot with ⟨hU1, hV1, ⟨qU, hqU, hqU0⟩, ⟨qV, hqV, hqV0⟩⟩
  let z11 : Fin N → Bool := fun _ => true
  let z01 : Fin N → Bool := fun q => if q = qU then false else true
  let z10 : Fin N → Bool := fun q => if q = qV then false else true
  let z00 : Fin N → Bool := fun q => if q = qU ∨ q = qV then false else true
  have hqUV : qU ≠ qV := fun heq => Finset.disjoint_left.mp hdisj hqU (heq ▸ hqV)
  have hneV : ∀ q ∈ U, q ≠ qV := fun q hq heq => Finset.disjoint_left.mp hdisj hq (heq ▸ hqV)
  have hneU : ∀ q ∈ V, q ≠ qU := fun q hq heq => Finset.disjoint_right.mp hdisj hq (heq ▸ hqU)
  have hdet : (czSign D z00 * ∏ q ∈ D, α q (z00 q)) * (czSign D z11 * ∏ q ∈ D, α q (z11 q)) =
      (czSign D z01 * ∏ q ∈ D, α q (z01 q)) * (czSign D z10 * ∏ q ∈ D, α q (z10 q)) := by
    rw [hfac, hfac, hfac, hfac,
      hg z00 z01 fun q hq => by simp [z00, z01, hneV q hq],
      hg z10 z11 fun q hq => by simp [z10, z11, hneV q hq],
      hh z00 z10 fun q hq => by simp [z00, z10, hneU q hq],
      hh z01 z11 fun q hq => by simp [z01, z11, hneU q hq]]
    ring
  have hqUD : qU ∈ D := hUV ▸ Finset.mem_union_left V hqU
  have hqVD : qV ∈ D := hUV ▸ Finset.mem_union_right U hqV
  have hprod : (∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q)) =
      (∏ q ∈ D, α q (z01 q)) * (∏ q ∈ D, α q (z10 q)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases h1 : q = qU
    · subst h1
      simp [z00, z11, z01, z10, hqUV]
    · by_cases h2 : q = qV
      · subst h2
        simp [z00, z11, z01, z10, h1, mul_comm]
      · simp [z00, z11, z01, z10, h1, h2]
  have hs : czSign D z11 = -1 ∧ czSign D z01 = 1 ∧ czSign D z10 = 1 ∧ czSign D z00 = 1 := by
    refine ⟨by simp [czSign, z11], ite_eq_right fun hall => ?_,
      ite_eq_right fun hall => ?_, ite_eq_right fun hall => ?_⟩
    · simpa [z01] using hall qU hqUD
    · simpa [z10] using hall qV hqVD
    · simpa [z00] using hall qU hqUD
  have hD1 : ∀ q ∈ D, α q true ≠ 0 := fun q hq =>
    (Finset.mem_union.mp (hUV.symm ▸ hq)).elim (hU1 q) (hV1 q)
  have hne0 : (∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => by
      by_cases h1 : q = qU
      · simpa [z00, h1] using hqU0
      · by_cases h2 : q = qV
        · simpa [z00, h2] using hqV0
        · simpa [z00, h1, h2] using hD1 q hq)
      (Finset.prod_ne_zero_iff.mpr hD1)
  have h2 : (2 : ℂ) * ((∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q))) = 0 := by
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2] at hdet
    linear_combination hprod - hdet
  exact hne0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))

private lemma parseval_gate1_bilin (u : Gate 1) (A : Bool → Bool → ℂ) :
    ∑ bc0 : Bool, ∑ bc1 : Bool,
        ‖∑ r : Bool, ∑ s : Bool, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s‖ ^ 2 =
      ∑ r : Bool, ∑ s : Bool, ‖A r s‖ ^ 2 := by
  have hinner : ∀ bc0 : Bool,
      ∑ bc1 : Bool, ‖∑ r, ∑ s, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s‖ ^ 2 =
        ∑ s : Bool, ‖∑ r, star (gate1Entry u bc0 r) * A r s‖ ^ 2 := fun bc0 => by
    convert parseval_gate1_single u (∑ r, star (gate1Entry u bc0 r) * A r false)
      (∑ r, star (gate1Entry u bc0 r) * A r true) using 1
    · refine Finset.sum_congr rfl fun bc1 _ => congrArg (‖·‖ ^ 2) ?_
      simp only [Fintype.sum_bool]
      ring
    · simp only [Fintype.sum_bool, add_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r s => ‖A r s‖ ^ 2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hconj := parseval_gate1_single u (star (A false s)) (star (A true s))
  have hrew : ∀ bc : Bool,
      ‖gate1Entry u bc false * star (A false s) + gate1Entry u bc true * star (A true s)‖ =
        ‖star (gate1Entry u bc false) * A false s + star (gate1Entry u bc true) * A true s‖ :=
    fun bc => by
      rw [← norm_star (star (gate1Entry u bc false) * A false s + _)]
      simp [star_add, star_mul', mul_comm]
  simp_rw [hrew] at hconj
  simpa [Fintype.sum_bool, add_comm] using hconj

end DichotomyHelpers

/-! ### 2. Step 2 of PFGT: Outside-control block intersection and uniqueness -/

section OutsideControl

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev blockInter (q₀ : Fin (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 q₀ ∩ ctrlBlock1 C

private noncomputable abbrev blockDiff (q₀ : Fin (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 q₀ \ ctrlBlock1 C

private noncomputable def rhsBlock (D : Finset (Fin (n + 1 + a)))
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  open Classical in
  (if D ∈ C.l2.blocks then czSign D z else 1) * ∏ q ∈ D, rhsAlpha C y b q (z q)

private lemma rhsBlock_factor_UV (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) :
    ∃ (g h : (Fin (n + 1 + a) → Bool) → ℂ),
      (∀ z₁ z₂, (∀ q ∈ blockInter C q₀, z₁ q = z₂ q) → g z₁ = g z₂) ∧
      (∀ z₁ z₂, (∀ q ∈ blockDiff C q₀, z₁ q = z₂ q) → h z₁ = h z₂) ∧
      (∀ z, rhsBlock C (blockOf C.l2 q₀) y b z = g z * h z) := by
  classical
  let D := blockOf C.l2 q₀
  obtain ⟨zext, hzext⟩ := exists_nonzero_prod_unit Dᶜ (rhsAlpha C y b)
    fun q _ => rhsAlpha_unit C y b q
  let K : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zext) *
    ∏ q ∈ Dᶜ, rhsAlpha C y b q (zext q)
  have hK_ne : K ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun B _ => czSign_ne_zero B zext) hzext
  refine ⟨fun z => K⁻¹ * phiIn C y b (mergeSub D z zext),
    fun z => phiOut C y (mergeSub D z zext),
    fun _ _ hz => congrArg (K⁻¹ * ·) <| phiIn_congr C y b fun q hq => by
      by_cases hqD : q ∈ D
      · simp [mergeSub, hqD, hz q (Finset.mem_inter.mpr ⟨hqD, hq⟩)]
      · simp [mergeSub, hqD],
    fun _ _ hz => phiOut_congr C y fun q hq => by
      by_cases hqD : q ∈ D
      · simp [mergeSub, hqD, hz q (Finset.mem_sdiff.mpr ⟨hqD, hq⟩)]
      · simp [mergeSub, hqD],
    fun z => ?_⟩
  have hm := phiIn_mul_phiOut_eq_rhs C hC y b (mergeSub D z zext)
  rw [l2_blocks_split C.l2 q₀ z zext, prod_mergeSub] at hm
  have hkey : rhsBlock C D y b z * K =
      phiIn C y b (mergeSub D z zext) * phiOut C y (mergeSub D z zext) := by
    dsimp only [rhsBlock, K]
    linear_combination -hm
  change rhsBlock C D y b z = K⁻¹ * phiIn C y b (mergeSub D z zext) * phiOut C y (mergeSub D z zext)
  rw [mul_assoc, ← hkey]
  field_simp [hK_ne]

private lemma rhsBlock_mid_split (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (zb v : Fin (n + 1 + a) → Bool) :
    phiIn C y b zb * phiOut C y (mergeSub (blockDiff C q₀) v zb) =
      rhsBlock C (blockOf C.l2 q₀) y b (mergeSub (blockInter C q₀) zb v) *
        ((∏ B ∈ C.l2.blocks.filter (· ≠ blockOf C.l2 q₀), czSign B zb) *
          ∏ q ∈ (blockOf C.l2 q₀)ᶜ, rhsAlpha C y b q (zb q)) := by
  classical
  have hmerge : mergeSub (blockDiff C q₀) v zb =
      mergeSub (blockOf C.l2 q₀) (mergeSub (blockInter C q₀) zb v) zb := funext fun q => by
    by_cases h1 : q ∈ blockOf C.l2 q₀ <;> by_cases h2 : q ∈ ctrlBlock1 C <;>
      simp [mergeSub, h1, h2]
  have hm := phiIn_mul_phiOut_eq_rhs C hC y b (mergeSub (blockDiff C q₀) v zb)
  rw [phiIn_congr C y b (z₂ := zb) fun _ hq =>
    mergeSub_not_mem fun hv => (Finset.mem_sdiff.mp hv).2 hq] at hm
  rw [hm, hmerge, l2_blocks_split C.l2 q₀ _ zb, prod_mergeSub]
  dsimp only [rhsBlock]
  ring

private lemma rhsBlock_slice_prop (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    {y₁ y₂ : Fin n → Bool} (b₁ b₂ : Bool)
    (hy : ∀ i : Fin n, inWire (a := a) i ∉ ctrlBlock1 C → y₁ i = y₂ i) :
    ∃ (u₁ u₂ : Fin (n + 1 + a) → Bool) (c : ℂ), c ≠ 0 ∧
      (∃ v : Fin (n + 1 + a) → Bool,
        rhsBlock C (blockOf C.l2 q₀) y₁ b₁ (mergeSub (blockInter C q₀) u₁ v) ≠ 0) ∧
      (∀ v : Fin (n + 1 + a) → Bool,
        rhsBlock C (blockOf C.l2 q₀) y₁ b₁ (mergeSub (blockInter C q₀) u₁ v) =
          c * rhsBlock C (blockOf C.l2 q₀) y₂ b₂ (mergeSub (blockInter C q₀) u₂ v)) := by
  classical
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 q₀
  let U := blockInter C q₀
  let V := blockDiff C q₀
  obtain ⟨zIn1, hzIn1⟩ := phiIn_exists_ne_zero C y₁ b₁
  obtain ⟨zIn2, hzIn2⟩ := phiIn_exists_ne_zero C y₂ b₂
  obtain ⟨zOut, hzOut⟩ := phiOut_exists_ne_zero C y₁
  let zb1 := mergeSub S₁ zIn1 zOut
  let zb2 := mergeSub S₁ zIn2 zOut
  have hφ1 : phiIn C y₁ b₁ zb1 ≠ 0 := by rwa [phiIn_congr C y₁ b₁ fun _ => mergeSub_mem]
  have hφ2 : phiIn C y₂ b₂ zb2 ≠ 0 := by rwa [phiIn_congr C y₂ b₂ fun _ => mergeSub_mem]
  have hφO_eq : ∀ v, phiOut C y₁ (mergeSub V v zb1) = phiOut C y₂ (mergeSub V v zb2) := fun v =>
    (phiOut_congr_y C _ hy).trans <| phiOut_congr C y₂ fun q hq => by
      by_cases hv : q ∈ V <;> simp [mergeSub, hv, zb1, zb2, S₁, hq]
  have hφOz : phiOut C y₁ (mergeSub V zOut zb1) ≠ 0 := by
    rwa [phiOut_congr C y₁ (z₂ := zOut) fun q hq => by
      by_cases hv : q ∈ V <;> simp [mergeSub, hv, zb1, S₁, hq]]
  let K1 : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zb1) *
    ∏ q ∈ Dᶜ, rhsAlpha C y₁ b₁ q (zb1 q)
  let K2 : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zb2) *
    ∏ q ∈ Dᶜ, rhsAlpha C y₂ b₂ q (zb2 q)
  have hnz1 : rhsBlock C D y₁ b₁ (mergeSub U zb1 zOut) * K1 ≠ 0 :=
    rhsBlock_mid_split C hC q₀ y₁ b₁ zb1 zOut ▸ mul_ne_zero hφ1 hφOz
  have hnz2 : rhsBlock C D y₂ b₂ (mergeSub U zb2 zOut) * K2 ≠ 0 :=
    rhsBlock_mid_split C hC q₀ y₂ b₂ zb2 zOut ▸ mul_ne_zero hφ2 (hφO_eq zOut ▸ hφOz)
  have hden : phiIn C y₂ b₂ zb2 * K1 ≠ 0 := mul_ne_zero hφ2 (right_ne_zero_of_mul hnz1)
  refine ⟨zb1, zb2, (phiIn C y₁ b₁ zb1 * K2) * (phiIn C y₂ b₂ zb2 * K1)⁻¹,
    mul_ne_zero (mul_ne_zero hφ1 (right_ne_zero_of_mul hnz2)) (inv_ne_zero hden),
    ⟨zOut, left_ne_zero_of_mul hnz1⟩, fun v => ?_⟩
  have hm1 := rhsBlock_mid_split C hC q₀ y₁ b₁ zb1 v
  have hm2 := rhsBlock_mid_split C hC q₀ y₂ b₂ zb2 v
  have hO := hφO_eq v
  rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ hden]
  linear_combination -phiIn C y₂ b₂ zb2 * hm1 + phiIn C y₁ b₁ zb1 * hm2 +
    phiIn C y₁ b₁ zb1 * phiIn C y₂ b₂ zb2 * hO

private lemma rhsBlock_eval_V (D S₁ : Finset (Fin (n + 1 + a))) (y : Fin n → Bool) (b : Bool)
    (u v : Fin (n + 1 + a) → Bool) :
    rhsBlock C D y b (mergeSub (D ∩ S₁) u v) =
      (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (u q)) *
      ((if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u q = true then czSign (D \ S₁) v else 1) *
        ∏ q ∈ D \ S₁, rhsAlpha C y b q (v q)) := by
  classical
  have hdisj : Disjoint (D ∩ S₁) (D \ S₁) :=
    disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
  have hprod : (∏ q ∈ D, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q)) =
      (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (u q)) * (∏ q ∈ D \ S₁, rhsAlpha C y b q (v q)) := by
    nth_rw 1 [← Finset.sdiff_union_inter D S₁, Finset.union_comm]
    rw [Finset.prod_union hdisj]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ hq => by rw [mergeSub_mem hq])
      (Finset.prod_congr rfl fun _ hq => by
        rw [mergeSub_not_mem (Finset.disjoint_right.mp hdisj hq)])
  have hall : (∀ q ∈ D, mergeSub (D ∩ S₁) u v q = true) ↔
      (∀ q ∈ D ∩ S₁, u q = true) ∧ (∀ q ∈ D \ S₁, v q = true) := by
    nth_rw 1 [← Finset.sdiff_union_inter D S₁, Finset.union_comm]
    simp only [Finset.mem_union, or_imp, forall_and]
    exact and_congr (forall₂_congr fun _ hq => by rw [mergeSub_mem hq])
      (forall₂_congr fun _ hq => by rw [mergeSub_not_mem (Finset.disjoint_right.mp hdisj hq)])
  dsimp only [rhsBlock]
  rw [hprod]
  have hs : (if D ∈ C.l2.blocks then czSign D (mergeSub (D ∩ S₁) u v) else 1) =
      if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u q = true then czSign (D \ S₁) v else 1 := by
    by_cases h1 : D ∈ C.l2.blocks <;> by_cases h2 : ∀ q ∈ D ∩ S₁, u q = true
    · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
      simp only [czSign, hall, eq_true h2, true_and]
    · rw [ite_eq_left h1, ite_eq_right fun h => h2 h.2]
      simp only [czSign, hall, h2, false_and, ↓reduceIte]
    · simp [h1]
    · simp [h1]
  rw [hs]
  ring

private lemma rhsBlock_rel_cancel_U (D S₁ : Finset (Fin (n + 1 + a)))
    {y₁ y₂ : Fin n → Bool} {b₁ b₂ : Bool} {u₁ u₂ : Fin (n + 1 + a) → Bool} {c : ℂ}
    (hU1 : (∏ q ∈ D ∩ S₁, rhsAlpha C y₁ b₁ q (u₁ q)) ≠ 0)
    (hrel : ∀ v, rhsBlock C D y₁ b₁ (mergeSub (D ∩ S₁) u₁ v) =
      c * rhsBlock C D y₂ b₂ (mergeSub (D ∩ S₁) u₂ v)) (v : Fin (n + 1 + a) → Bool) :
    (if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u₁ q = true then czSign (D \ S₁) v else 1) *
        ∏ q ∈ D \ S₁, rhsAlpha C y₁ b₁ q (v q) =
      (c * (∏ q ∈ D ∩ S₁, rhsAlpha C y₂ b₂ q (u₂ q)) *
        (∏ q ∈ D ∩ S₁, rhsAlpha C y₁ b₁ q (u₁ q))⁻¹) *
      ((if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u₂ q = true then czSign (D \ S₁) v else 1) *
        ∏ q ∈ D \ S₁, rhsAlpha C y₂ b₂ q (v q)) := by
  have hv := hrel v
  rw [rhsBlock_eval_V, rhsBlock_eval_V] at hv
  apply mul_left_cancel₀ hU1
  rw [hv]
  field_simp [hU1]

private lemma prod_rhsAlpha_inner_self (V : Finset (Fin (n + 1 + a)))
    (y : Fin n → Bool) (b : Bool) :
    (1 : ℂ) = ∑ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) := by
  change (1 : ℂ) = cInner (fun v : {q // q ∈ V} → Bool => ∏ q, rhsAlpha C y b q.val (v q)) _
  rw [cInner_self, cNormSq, prod_norm_sq_unit V (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q,
    Complex.ofReal_one]

private lemma not_prop_prod_V {V : Finset (Fin (n + 1 + a))} {j : Fin n}
    (hjV : inWire (a := a) j ∈ V) (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * ∏ q ∈ V, rhsAlpha C y (!b) q (v q)) : False := by
  have hL := prod_rhsAlpha_inner_self C V y b
  have hrew : ∀ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
      c * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) := fun v => by
    have hv := hprop (fun q => if h : q ∈ V then v ⟨q, h⟩ else false)
    rw [← prod_sub_eq_extend, ← prod_sub_eq_extend] at hv
    nth_rw 2 [hv]
    ring
  simp_rw [hrew, ← Finset.mul_sum, orth_prod_V C hjV y b, mul_zero] at hL
  exact one_ne_zero hL

private lemma flip_V_inner_eq {V : Finset (Fin (n + 1 + a))} {j : Fin n}
    (hjV : inWire (a := a) j ∈ V) (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * (czSign V v * ∏ q ∈ V, rhsAlpha C y (!b) q (v q))) :
    (1 : ℂ) =
      c * (-2 * ∏ q ∈ V, (star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true)) := by
  rw [prod_rhsAlpha_inner_self C V y b]
  have hrew : ∀ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
      c * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
          (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) +
        c * if ∀ q : {q // q ∈ V}, v q = true then (-2 : ℂ) *
          (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
            (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) else 0 := fun v => by
    have hv : (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
        c * ((1 + if ∀ q : {q // q ∈ V}, v q = true then (-2 : ℂ) else 0) *
          ∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q)) := by
      have h := hprop (fun q => if h : q ∈ V then v ⟨q, h⟩ else false)
      rw [← prod_sub_eq_extend, ← prod_sub_eq_extend, czSign_eq_one_add_neg_two] at h
      have hiff : (∀ q ∈ V, (if h : q ∈ V then v ⟨q, h⟩ else false) = true) ↔
          ∀ q : {q // q ∈ V}, v q = true :=
        ⟨fun ha q => by simpa [q.property] using ha q.val q.property,
         fun ha q hq => by simp [hq, ha ⟨q, hq⟩]⟩
      simpa only [hiff] using h
    nth_rw 2 [hv]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, orth_prod_V C hjV y b, mul_zero,
    zero_add, sum_ite_all_true, star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.prod_coe_sort V fun q => star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true]

private structure FlipVSummary (V : Finset (Fin (n + 1 + a))) (j : Fin n)
    (y : Fin n → Bool) (b : Bool) (c : ℂ) : Prop where
  norm_c : ‖c‖ = 1
  unique_target : ∀ j' : Fin n, inWire (a := a) j' ∈ V → j' = j
  sq_b : ‖rhsAlpha C y b (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹
  sq_not_b : ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹

private lemma flip_V_inner {V : Finset (Fin (n + 1 + a))} {j : Fin n}
    (hjV : inWire (a := a) j ∈ V) (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * (czSign V v * ∏ q ∈ V, rhsAlpha C y (!b) q (v q))) :
    FlipVSummary C V j y b c := by
  let f : Fin (n + 1 + a) → ℝ := fun q => ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖
  have hnorm : (1 : ℝ) = ‖c‖ ^ 2 * 1 := by
    conv_lhs => rw [← prod_norm_sq_unit V (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q]
    conv_rhs => rw [← prod_norm_sq_unit V (rhsAlpha C y (!b)) fun q _ => rhsAlpha_unit C y (!b) q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [prod_sub_eq_extend, hprop, norm_mul, norm_mul, mul_pow, mul_pow, ← prod_sub_eq_extend,
      norm_czSign, one_pow, one_mul]
  have hc1 : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  have habs : (1 : ℝ) = 2 * ∏ q ∈ V, f q := by
    simpa [hc1, norm_prod, f] using congrArg (‖·‖) (flip_V_inner_eq C hjV y b c hprop)
  have hf1 : ∀ q, f q ≤ 1 := fun q => by
    have h1 : ‖rhsAlpha C y b q true‖ ≤ 1 := by
      nlinarith [rhsAlpha_norm_sq_le_one C y b true q, norm_nonneg (rhsAlpha C y b q true)]
    have h2 : ‖rhsAlpha C y (!b) q true‖ ≤ 1 := by
      nlinarith [rhsAlpha_norm_sq_le_one C y (!b) true q, norm_nonneg (rhsAlpha C y (!b) q true)]
    nlinarith [norm_nonneg (rhsAlpha C y b q true), norm_nonneg (rhsAlpha C y (!b) q true)]
  have hprod_le : ∀ S : Finset (Fin (n + 1 + a)), ∏ q ∈ S, f q ≤ 1 := fun _ =>
    Finset.prod_le_one₀ (fun _ _ => by positivity) fun q _ => hf1 q
  have hle_half : ∀ q : Fin (n + 1 + a), q.val ≤ n → f q ≤ (2 : ℝ)⁻¹ := fun q hqn => by
    nlinarith [rhsAlpha_true_sq_sum C y b hqn,
      sq_nonneg (‖rhsAlpha C y b q true‖ - ‖rhsAlpha C y (!b) q true‖)]
  have hj_half : f (inWire (a := a) j) = (2 : ℝ)⁻¹ := by
    rw [← Finset.mul_prod_erase V f hjV] at habs
    nlinarith [hle_half (inWire (a := a) j) (Nat.le_of_lt j.isLt),
      hprod_le (V.erase (inWire (a := a) j)), show 0 ≤ f (inWire (a := a) j) by positivity]
  have hj_eq : ‖rhsAlpha C y b (inWire (a := a) j) true‖ =
      ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    dsimp only [f] at hj_half
    nlinarith [rhsAlpha_true_sq_sum C y b (q := inWire (a := a) j) (Nat.le_of_lt j.isLt)]
  have hj_sq1 : ‖rhsAlpha C y b (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
    dsimp only [f] at hj_half
    rw [← hj_eq] at hj_half
    rw [sq]
    exact hj_half
  have hj_sq2 : ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [← hj_eq, hj_sq1]
  refine ⟨hc1, fun j' hj'V => by_contra fun hne => ?_, hj_sq1, hj_sq2⟩
  have hj'er : inWire (a := a) j' ∈ V.erase (inWire (a := a) j) :=
    Finset.mem_erase.mpr ⟨fun h => hne (inWire_injective h), hj'V⟩
  rw [← Finset.mul_prod_erase V f hjV, ← Finset.mul_prod_erase _ f hj'er, hj_half] at habs
  nlinarith [hle_half (inWire (a := a) j') (Nat.le_of_lt j'.isLt),
    hprod_le ((V.erase (inWire (a := a) j)).erase (inWire (a := a) j')),
    show 0 ≤ f (inWire (a := a) j') by positivity]

private lemma rhsBlock_slice_ne_zero (D S₁ : Finset (Fin (n + 1 + a)))
    {y₁ y₂ : Fin n → Bool} {b₁ b₂ : Bool} {u₁ u₂ v₀ : Fin (n + 1 + a) → Bool} {c : ℂ}
    (hv₀ : rhsBlock C D y₁ b₁ (mergeSub (D ∩ S₁) u₁ v₀) ≠ 0)
    (hrel : rhsBlock C D y₁ b₁ (mergeSub (D ∩ S₁) u₁ v₀) =
      c * rhsBlock C D y₂ b₂ (mergeSub (D ∩ S₁) u₂ v₀)) :
    (∏ q ∈ D ∩ S₁, rhsAlpha C y₁ b₁ q (u₁ q)) ≠ 0 ∧
      (∏ q ∈ D ∩ S₁, rhsAlpha C y₂ b₂ q (u₂ q)) ≠ 0 := by
  rw [rhsBlock_eval_V] at hv₀
  rw [rhsBlock_eval_V, rhsBlock_eval_V] at hrel
  refine ⟨left_ne_zero_of_mul hv₀, fun h0 => ?_⟩
  rw [h0, zero_mul, mul_zero] at hrel
  exact hv₀ hrel

private lemma outsideControl_dichotomy (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (y : Fin n → Bool) (b' : Bool) (hDin : blockOf C.l2 (inWire (a := a) j) ∈ C.l2.blocks) :
    (∃ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b' q true = 0) ∨
      (∃ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b' q true = 0) ∨
      (∀ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b' q false = 0) ∨
      (∀ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b' q false = 0) := by
  classical
  obtain ⟨g, h, hg, hh, hfac⟩ := rhsBlock_factor_UV C hC (inWire (a := a) j) y b'
  exact czSign_factor_dichotomy
    ((Finset.union_comm _ _).trans (Finset.sdiff_union_inter _ _))
    (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right)
    (rhsAlpha C y b') g h hg hh fun z => by
      simpa [rhsBlock, hDin] using hfac z

private structure OutsideControlBranch (j : Fin n) (y : Fin n → Bool) (b_on : Bool)
    (c' : ℂ) : Prop where
  unique_in_diff : ∀ j' : Fin n, inWire (a := a) j' ∈ blockDiff C (inWire (a := a) j) → j' = j
  on_false_zero : ∀ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b_on q false = 0
  off_true_zero : ∃ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y (!b_on) q true = 0
  norm_c : ‖c'‖ = 1

private lemma outsideControl_branch (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) (y : Fin n → Bool)
    (hDin : blockOf C.l2 (inWire (a := a) j) ∈ C.l2.blocks)
    (b_on : Bool) (u_on u_off : Fin (n + 1 + a) → Bool) (c' : ℂ)
    (hu_on : ∀ q ∈ blockInter C (inWire (a := a) j), u_on q = true)
    (hu_off : ¬∀ q ∈ blockInter C (inWire (a := a) j), u_off q = true)
    (hUon_ne : (∏ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b_on q (u_on q)) ≠ 0)
    (hUoff_ne : (∏ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y (!b_on) q (u_off q)) ≠ 0)
    (hVprop : ∀ v,
      (∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y (!b_on) q (v q)) =
      c' * (czSign (blockDiff C (inWire (a := a) j)) v *
        ∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b_on q (v q))) :
    OutsideControlBranch C j y b_on c' := by
  classical
  let U := blockInter C (inWire (a := a) j)
  let V := blockDiff C (inWire (a := a) j)
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 (inWire (a := a) j), hjS1⟩
  have hflip := flip_V_inner C hjV y (!b_on) c' (by simpa using hVprop)
  have hjV_nz : ∀ b' : Bool, rhsAlpha C y b' (inWire (a := a) j) true ≠ 0 ∧
      rhsAlpha C y b' (inWire (a := a) j) false ≠ 0 := fun b' => by
    have hsq : ‖rhsAlpha C y b' (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
      cases b_on <;> cases b' <;> first | simpa using hflip.sq_b | simpa using hflip.sq_not_b
    have hunitj := rhsAlpha_unit C y b' (inWire (a := a) j)
    exact ⟨fun h0 => by simp [h0] at hsq, fun h0 => by simp [h0, hsq] at hunitj⟩
  have hV_all_true_on : ∀ q ∈ V, rhsAlpha C y b_on q true ≠ 0 := fun q hq h0 =>
    not_prop_prod_V C hjV y (!b_on) c' fun v => by
      have hcz : czSign V v * ∏ r ∈ V, rhsAlpha C y b_on r (v r) =
          ∏ r ∈ V, rhsAlpha C y b_on r (v r) := by
        unfold czSign
        split_ifs with hall
        · rw [Finset.prod_eq_zero hq (hall q hq ▸ h0), mul_zero]
        · rw [one_mul]
      have hv : ∏ r ∈ V, rhsAlpha C y (!b_on) r (v r) =
          c' * (czSign V v * ∏ r ∈ V, rhsAlpha C y b_on r (v r)) := hVprop v
      simpa [hcz] using hv
  refine ⟨hflip.unique_target, ?_, ?_, hflip.norm_c⟩
  · rcases outsideControl_dichotomy C hC y b_on hDin with ⟨q, hq, h0⟩ | ⟨q, hq, h0⟩ | hU0 | hV0
    · exact absurd h0 (hu_on q hq ▸ (Finset.prod_ne_zero_iff.mp hUon_ne) q hq)
    · exact absurd h0 (hV_all_true_on q hq)
    · exact hU0
    · exact absurd (hV0 _ hjV) (hjV_nz b_on).2
  · rcases outsideControl_dichotomy C hC y (!b_on) hDin with hU1 | ⟨q, hq, h0⟩ | hU0 | hV0
    · exact hU1
    · exfalso
      have hv := hVprop (fun _ => true)
      rw [Finset.prod_eq_zero hq h0] at hv
      exact mul_ne_zero (fun hc0 => by simpa [hc0] using hflip.norm_c)
        (mul_ne_zero (czSign_ne_zero _ _) (Finset.prod_ne_zero_iff.mpr hV_all_true_on)) hv.symm
    · exfalso
      push Not at hu_off
      obtain ⟨q, hq, hqf⟩ := hu_off
      exact (Finset.prod_ne_zero_iff.mp hUoff_ne) q hq
        ((Bool.eq_false_iff.mpr hqf).symm ▸ hU0 q hq)
    · exact absurd (hV0 _ hjV) (hjV_nz (!b_on)).2

private structure OutsideControlWitness (j : Fin n) (y : Fin n → Bool) (b_on : Bool) : Prop where
  on_false_zero : ∀ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b_on q false = 0
  off_true_zero : ∃ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y (!b_on) q true = 0
  exists_v_prop : ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y (!b_on) q (v q)) =
        c * (czSign (blockDiff C (inWire (a := a) j)) v *
          ∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b_on q (v q))

private structure OutsideControlData (j : Fin n) (y : Fin n → Bool) : Prop where
  block_mem : blockOf C.l2 (inWire (a := a) j) ∈ C.l2.blocks
  unique_in_diff : ∀ j' : Fin n, inWire (a := a) j' ∈ blockDiff C (inWire (a := a) j) → j' = j
  exists_witness : ∃ b_on : Bool, OutsideControlWitness C j y b_on

private lemma outsideControl_main_y (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) (y : Fin n → Bool) :
    OutsideControlData C j y := by
  classical
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 (inWire (a := a) j)
  let U := blockInter C (inWire (a := a) j)
  let V := blockDiff C (inWire (a := a) j)
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 (inWire (a := a) j), hjS1⟩
  obtain ⟨u0, u1, c, hc_ne, ⟨v0, hv0⟩, hrel⟩ :=
    rhsBlock_slice_prop C hC (inWire (a := a) j) (y₁ := y) (y₂ := y) false true (fun _ _ => rfl)
  obtain ⟨hU0_ne, hU1_ne⟩ := rhsBlock_slice_ne_zero C D S₁ hv0 (hrel v0)
  let on0 : Prop := D ∈ C.l2.blocks ∧ ∀ q ∈ U, u0 q = true
  let on1 : Prop := D ∈ C.l2.blocks ∧ ∀ q ∈ U, u1 q = true
  have hnot_same : ¬(on0 ↔ on1) := fun hiff =>
    not_prop_prod_V C hjV y false _ fun v => by
      have hv := rhsBlock_rel_cancel_U C D S₁ hU0_ne hrel v
      by_cases hon0 : on0
      · rw [ite_eq_left hon0, ite_eq_left (hiff.mp hon0)] at hv
        rw [mul_left_comm] at hv
        exact mul_left_cancel₀ (czSign_ne_zero V v) hv
      · rw [ite_eq_right hon0, ite_eq_right fun h => hon0 (hiff.mpr h), one_mul, one_mul] at hv
        simpa only [Bool.not_false] using hv
  have hDin : D ∈ C.l2.blocks := by_contra fun h =>
    hnot_same ⟨fun h0 => absurd h0.1 h, fun h1 => absurd h1.1 h⟩
  have hbuild : ∀ b_on u_on u_off c0,
      (∀ q ∈ U, u_on q = true) → (¬∀ q ∈ U, u_off q = true) →
      (∏ q ∈ U, rhsAlpha C y b_on q (u_on q)) ≠ 0 →
      (∏ q ∈ U, rhsAlpha C y (!b_on) q (u_off q)) ≠ 0 →
      (∀ v, rhsBlock C D y (!b_on) (mergeSub U u_off v) =
        c0 * rhsBlock C D y b_on (mergeSub U u_on v)) →
      OutsideControlData C j y := fun b_on u_on u_off c0 hon hoff hUon hUoff hr => by
    have hVprop : ∀ v, (∏ q ∈ V, rhsAlpha C y (!b_on) q (v q)) =
        (c0 * (∏ q ∈ U, rhsAlpha C y b_on q (u_on q)) *
          (∏ q ∈ U, rhsAlpha C y (!b_on) q (u_off q))⁻¹) *
        (czSign V v * ∏ q ∈ V, rhsAlpha C y b_on q (v q)) := fun v => by
      have hv := rhsBlock_rel_cancel_U C D S₁ hUoff hr v
      rw [ite_eq_right fun h => hoff h.2, ite_eq_left ⟨hDin, hon⟩, one_mul] at hv
      exact hv
    have hbr := outsideControl_branch C hC hjS1 y hDin b_on u_on u_off _ hon hoff hUon hUoff hVprop
    exact ⟨hDin, hbr.unique_in_diff, b_on, hbr.on_false_zero, hbr.off_true_zero, _,
      hbr.norm_c, hVprop⟩
  by_cases hon0 : on0
  · exact hbuild false u0 u1 c⁻¹ hon0.2 (fun h => hnot_same ⟨fun _ => ⟨hDin, h⟩, fun _ => hon0⟩)
      hU0_ne hU1_ne fun v => by
        have h := congrArg (c⁻¹ * ·) (hrel v)
        rw [inv_mul_cancel_left₀ hc_ne] at h
        exact h.symm
  · have hon1 : on1 := by_contra fun h1 => hnot_same ⟨fun h => absurd h hon0, fun h => absurd h h1⟩
    exact hbuild true u1 u0 c hon1.2 (fun h => hon0 ⟨hDin, h⟩) hU1_ne hU0_ne hrel

private lemma outsideControl_no_target_in_U (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) {t : Fin n}
    (htS1 : inWire (a := a) t ∈ ctrlBlock1 C) :
    inWire (a := a) t ∉ blockOf C.l2 (inWire (a := a) j) := by
  classical
  intro htD
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 (inWire (a := a) j)
  let U := blockInter C (inWire (a := a) j)
  let V := blockDiff C (inWire (a := a) j)
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 (inWire (a := a) j), hjS1⟩
  have htU : inWire (a := a) t ∈ U := Finset.mem_inter.mpr ⟨htD, htS1⟩
  let y0 : Fin n → Bool := fun _ => false
  let y1 : Fin n → Bool := Function.update y0 t true
  have hmain0 := outsideControl_main_y C hC hjS1 y0
  obtain ⟨b0, hUon0, _, c0, _, hVprop0⟩ := hmain0.exists_witness
  have ht_nb0_t := gate1_true_eq_zero_of_false_eq_zero (star (C.w3 (inWire (a := a) t))) b0
    (by simpa [rhsAlpha, y0] using hUon0 (inWire (a := a) t) htU)
  obtain ⟨u0, u1, c, _, ⟨v0, hv0⟩, hrel⟩ :=
    rhsBlock_slice_prop C hC (inWire (a := a) j) b0 b0 (y₁ := y0) (y₂ := y1) fun i hi => by
      simp [y1, Function.update_of_ne (fun h : i = t => hi (h ▸ htS1))]
  obtain ⟨hU0_ne, hU1_ne⟩ := rhsBlock_slice_ne_zero C D S₁ hv0 (hrel v0)
  have hu0_all : ∀ q ∈ U, u0 q = true := fun q hq => by
    cases huq : u0 q
    · exact absurd (huq.symm ▸ hUon0 q hq) ((Finset.prod_ne_zero_iff.mp hU0_ne) q hq)
    · rfl
  have hu1_not : ¬∀ q ∈ U, u1 q = true := fun hall =>
    (Finset.prod_ne_zero_iff.mp hU1_ne) (inWire (a := a) t) htU
      (by simpa [hall _ htU, rhsAlpha, y1, Bool.true_xor] using ht_nb0_t)
  have hαV_eq : ∀ q ∈ V, ∀ d : Bool, rhsAlpha C y1 b0 q d = rhsAlpha C y0 b0 q d := fun q hq _ => by
    have hqS : q ∉ S₁ := (Finset.mem_sdiff.mp hq).2
    by_cases hlt : q.val < n
    · have hne : (⟨q.val, hlt⟩ : Fin n) ≠ t := fun h =>
        hqS ((show q = inWire (a := a) t from
          Fin.ext (by simpa [inWire] using congrArg Fin.val h)) ▸ htS1)
      simp [rhsAlpha, parityInput, hlt, y1, Function.update_of_ne hne]
    · simp [rhsAlpha, parityInput, hlt]
  refine not_prop_prod_V C hjV y0 (!b0)
    (c0 * (c * (∏ q ∈ U, rhsAlpha C y1 b0 q (u1 q)) * (∏ q ∈ U, rhsAlpha C y0 b0 q (u0 q))⁻¹))
    fun v => ?_
  have hcz := rhsBlock_rel_cancel_U C D S₁ hU0_ne hrel v
  rw [ite_eq_left ⟨hmain0.block_mem, hu0_all⟩, ite_eq_right fun h => hu1_not h.2, one_mul,
    Finset.prod_congr rfl fun q hq => hαV_eq q hq (v q)] at hcz
  have hv : ∏ q ∈ V, rhsAlpha C y0 (!b0) q (v q) =
      c0 * (czSign V v * ∏ q ∈ V, rhsAlpha C y0 b0 q (v q)) := hVprop0 v
  rw [hcz] at hv
  simpa only [mul_assoc, Bool.not_not] using hv

private structure OutsideControlSingle (j : Fin n) : Prop where
  block_eq_ctrl : blockOf C.l2 (inWire (a := a) j) = ctrlBlock2 C
  unique_in_ctrlDiff : ∀ j' : Fin n, inWire (a := a) j' ∈ ctrlBlock2 C \ ctrlBlock1 C → j' = j
  disjoint_in_ctrlBlock2 : ∀ t : Fin n, inWire (a := a) t ∈ ctrlBlock1 C →
    inWire (a := a) t ∉ ctrlBlock2 C

private lemma fanout_outsideControl_single (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) : OutsideControlSingle C j := by
  classical
  let D := blockOf C.l2 (inWire (a := a) j)
  have hmain0 := outsideControl_main_y C hC hjS1 (fun _ => false)
  have hno_T1_in_U : ∀ t : Fin n, inWire (a := a) t ∈ ctrlBlock1 C → inWire (a := a) t ∉ D :=
    fun _ htS1 => outsideControl_no_target_in_U C hC hjS1 htS1
  have hctrl_in_D : ctrlWire n a ∈ D := by
    obtain ⟨b0, hUon0, ⟨q0, hq0U, hq0_zero⟩, _⟩ := hmain0.exists_witness
    have hq0_le : q0.val ≤ n := by
      by_contra! hgt
      have h1 := hUon0 q0 hq0U
      rw [rhsAlpha_anc C _ _ false hgt] at h1
      rw [rhsAlpha_anc C _ _ true hgt] at hq0_zero
      simpa [h1, hq0_zero] using rhsAlpha_unit C (fun _ => false) false q0
    have hq0_not_lt : ¬(q0.val < n) := fun hlt =>
      hno_T1_in_U ⟨q0.val, hlt⟩ ((show q0 = inWire ⟨q0.val, hlt⟩ from Fin.ext rfl) ▸
        (Finset.mem_inter.mp hq0U).2)
        ((show q0 = inWire ⟨q0.val, hlt⟩ from Fin.ext rfl) ▸ (Finset.mem_inter.mp hq0U).1)
    have hq0_ctrl : q0 = ctrlWire n a := Fin.ext (by
      change q0.val = n
      omega)
    exact hq0_ctrl ▸ (Finset.mem_inter.mp hq0U).1
  have hD_eq_Dc : D = ctrlBlock2 C := (blockOf_eq_of_mem_blockOf C.l2 hctrl_in_D).symm
  exact ⟨hD_eq_Dc,
    fun j' hj' => hmain0.unique_in_diff j' (by simpa [blockDiff, D, hD_eq_Dc] using hj'),
    fun t htS1 => hD_eq_Dc ▸ hno_T1_in_U t htS1⟩

private structure OutsideControlStructure (j : Fin n) : Prop where
  block_eq_ctrl : blockOf C.l2 (inWire (a := a) j) = ctrlBlock2 C
  unique_outside : ∀ j' : Fin n, inWire (a := a) j' ∉ ctrlBlock1 C → j' = j
  disjoint_in_ctrlBlock2 : ∀ t : Fin n, inWire (a := a) t ∈ ctrlBlock1 C →
    inWire (a := a) t ∉ ctrlBlock2 C

private lemma fanout_outsideControl_structure (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hj : inWire (a := a) j ∉ ctrlBlock1 C) : OutsideControlStructure C j := by
  have h1 := fanout_outsideControl_single C hC hj
  exact ⟨h1.block_eq_ctrl, fun j' hj' => h1.unique_in_ctrlDiff j' <| Finset.mem_sdiff.mpr
    ⟨(fanout_outsideControl_single C hC hj').block_eq_ctrl ▸ mem_blockOf C.l2 _, hj'⟩,
    h1.disjoint_in_ctrlBlock2⟩

end OutsideControl

/-! ### 3. Step 4 of PFGT: Case 1 split-`L₂`-block overlap contradiction and unification -/

section Case1Overlap

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev case1Inter (t : Fin n) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 (inWire (a := a) t) ∩ ctrlBlock1Rest C

private noncomputable abbrev case1Rest (t : Fin n) : Finset (Fin (n + 1 + a)) :=
  ctrlBlock1Rest C \ case1Inter C t

private noncomputable def case1MkZ (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) : Fin (n + 1 + a) → Bool :=
  fun q =>
    if q = ctrlWire n a then bc
    else if h2 : q ∈ ctrlBlock1Rest C then u ⟨q, h2⟩
    else zOut q

private noncomputable def case1ZRef {t : Fin n} (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) : Fin (n + 1 + a) → Bool :=
  case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (fun _ => false, uR))

@[local simp] private lemma case1MkZ_ctrl (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) :
    case1MkZ C zOut bc u (ctrlWire n a) = bc := by
  simp [case1MkZ]

@[local simp] private lemma case1MkZ_mem_rest (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) {q : Fin (n + 1 + a)} (hq : q ∈ ctrlBlock1Rest C) :
    case1MkZ C zOut bc u q = u ⟨q, hq⟩ := by
  simp [case1MkZ, (Finset.mem_erase.mp hq).1, hq]

@[local simp] private lemma case1MkZ_notMem_ctrlBlock1 (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) {q : Fin (n + 1 + a)} (hq : q ∉ ctrlBlock1 C) :
    case1MkZ C zOut bc u q = zOut q := by
  have h1 : q ≠ ctrlWire n a := fun h => hq (h ▸ mem_blockOf C.l1 (ctrlWire n a))
  have h2 : q ∉ ctrlBlock1Rest C := fun h => hq (Finset.mem_of_mem_erase h)
  simp [case1MkZ, h1, h2]

private lemma case1MkZ_eq_inU {t : Fin n} (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) (uU : {q // q ∈ case1Inter C t} → Bool)
    (q : {q // q ∈ case1Inter C t}) :
    case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)) q.val =
      uU q := by
  rw [case1MkZ_mem_rest C zOut bc _ (Finset.mem_inter.mp q.property).2]
  exact dite_eq_left q.property

private lemma case1MkZ_eq_offU {t : Fin n} (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) (uU₁ uU₂ : {q // q ∈ case1Inter C t} → Bool)
    {q : Fin (n + 1 + a)} (hq : q ∉ case1Inter C t) :
    case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU₁, uR)) q =
      case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU₂, uR)) q := by
  by_cases h1 : q = ctrlWire n a
  · rw [h1, case1MkZ_ctrl, case1MkZ_ctrl]
  · by_cases h2 : q ∈ ctrlBlock1Rest C
    · rw [case1MkZ_mem_rest C zOut bc _ h2, case1MkZ_mem_rest C zOut bc _ h2]
      dsimp only [splitSubsetEquiv, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right hq, dite_eq_right hq]
    · have hq1 : q ∉ ctrlBlock1 C := fun hmem => h2 (Finset.mem_erase.mpr ⟨h1, hmem⟩)
      rw [case1MkZ_notMem_ctrlBlock1 C zOut bc _ hq1, case1MkZ_notMem_ctrlBlock1 C zOut bc _ hq1]

private lemma case1_rhs_term_factor {t : Fin n}
    (htNotDc : blockOf C.l2 (inWire (a := a) t) ≠ ctrlBlock2 C)
    (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool) (bc0 bc1 : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) (uU : {q // q ∈ case1Inter C t} → Bool) :
    star ((∏ B ∈ C.l2.blocks,
        czSign B (case1MkZ C zOut bc0
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)))) *
      ∏ q : Fin (n + 1 + a),
        rhsAlpha C yStar false q (case1MkZ C zOut bc0
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)) q)) *
    ((∏ B ∈ C.l2.blocks,
        czSign B (case1MkZ C zOut bc1
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)))) *
      ∏ q : Fin (n + 1 + a),
        rhsAlpha C yStar true q (case1MkZ C zOut bc1
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)) q)) =
    (star ((∏ B ∈ C.l2.blocks.filter (· ≠ blockOf C.l2 (inWire (a := a) t)),
          czSign B (case1ZRef C zOut bc0 uR)) *
        ∏ q ∈ (case1Inter C t)ᶜ, rhsAlpha C yStar false q (case1ZRef C zOut bc0 uR q)) *
      ((∏ B ∈ C.l2.blocks.filter (· ≠ blockOf C.l2 (inWire (a := a) t)),
          czSign B (case1ZRef C zOut bc1 uR)) *
        ∏ q ∈ (case1Inter C t)ᶜ, rhsAlpha C yStar true q (case1ZRef C zOut bc1 uR q))) *
    ∏ q : {q // q ∈ case1Inter C t},
      star (rhsAlpha C yStar false q.val (uU q)) * rhsAlpha C yStar true q.val (uU q) := by
  classical
  let D := blockOf C.l2 (inWire (a := a) t)
  let U := case1Inter C t
  let eqvU := splitSubsetEquiv (Finset.inter_subset_right : U ⊆ ctrlBlock1Rest C)
  have hD_same : czSign D (case1MkZ C zOut bc0 (eqvU.symm (uU, uR))) =
      czSign D (case1MkZ C zOut bc1 (eqvU.symm (uU, uR))) := czSign_congr fun q hqD => by
    have hne : q ≠ ctrlWire n a :=
      fun h => htNotDc (blockOf_eq_of_mem_blockOf C.l2 (h ▸ hqD)).symm
    by_cases h2 : q ∈ ctrlBlock1Rest C
    · rw [case1MkZ_mem_rest C zOut bc0 _ h2, case1MkZ_mem_rest C zOut bc1 _ h2]
    · have hq1 : q ∉ ctrlBlock1 C := fun h => h2 (Finset.mem_erase.mpr ⟨hne, h⟩)
      rw [case1MkZ_notMem_ctrlBlock1 C zOut bc0 _ hq1,
        case1MkZ_notMem_ctrlBlock1 C zOut bc1 _ hq1]
  have hblocks_eq : ∀ bc,
      (∏ B ∈ C.l2.blocks, czSign B (case1MkZ C zOut bc (eqvU.symm (uU, uR)))) =
      (if D ∈ C.l2.blocks then czSign D (case1MkZ C zOut bc (eqvU.symm (uU, uR))) else 1) *
        ∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B (case1ZRef C zOut bc uR) := fun bc => by
    rw [prod_czSign_split_blockOf C.l2 (inWire (a := a) t)]
    refine congrArg _ (Finset.prod_congr rfl fun B hB => czSign_congr fun q hq => ?_)
    have hdisj := (block_eq_or_disjoint_blockOf C.l2 (Finset.mem_filter.mp hB).1
      (inWire (a := a) t)).resolve_left (Finset.mem_filter.mp hB).2
    exact case1MkZ_eq_offU C zOut bc uR uU (fun _ => false) fun hu =>
      Finset.disjoint_left.mp hdisj hq (Finset.mem_inter.mp hu).1
  have hpr_split : ∀ b bc,
      (∏ q : Fin (n + 1 + a), rhsAlpha C yStar b q (case1MkZ C zOut bc (eqvU.symm (uU, uR)) q)) =
      (∏ q : {q // q ∈ U}, rhsAlpha C yStar b q.val (uU q)) *
        (∏ q ∈ Uᶜ, rhsAlpha C yStar b q (case1ZRef C zOut bc uR q)) := fun b bc => by
    rw [← Finset.prod_mul_prod_compl U, ← Finset.prod_coe_sort U]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun q _ => by rw [case1MkZ_eq_inU])
      (Finset.prod_congr rfl fun _ hq => by
        rw [case1MkZ_eq_offU C zOut bc uR uU (fun _ => false) (Finset.mem_compl.mp hq)]
        rfl)
  have hD_cancel :
      star (if D ∈ C.l2.blocks then czSign D (case1MkZ C zOut bc0 (eqvU.symm (uU, uR))) else 1) *
      (if D ∈ C.l2.blocks then czSign D (case1MkZ C zOut bc1 (eqvU.symm (uU, uR))) else 1) = 1 := by
    rw [hD_same]
    split_ifs
    · rw [star_czSign, czSign_mul_self]
    · rw [star_one, one_mul]
  have hrearr : ∀ s0 s1 a0 b0 a1 b1 q0 q1 : ℂ, s0 * s1 = 1 →
      b0 * q0 * (a0 * s0) * (s1 * a1 * (q1 * b1)) = (b0 * a0 * (a1 * b1)) * (q0 * q1) :=
    fun s0 s1 a0 b0 a1 b1 q0 q1 hs => by linear_combination (a0 * b0 * a1 * b1 * q0 * q1) * hs
  rw [hblocks_eq bc0, hblocks_eq bc1, hpr_split false bc0, hpr_split true bc1,
    Finset.prod_mul_distrib, ← star_prod, star_mul, star_mul, star_mul, star_mul]
  exact hrearr _ _ _ _ _ _ _ _ hD_cancel

private lemma case1_rhs_zero (hC : CleanlyComputesFanout n a C) {t : Fin n}
    (htS1 : inWire (a := a) t ∈ ctrlBlock1 C)
    (htNotDc : blockOf C.l2 (inWire (a := a) t) ≠ ctrlBlock2 C)
    (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool) (bc0 bc1 : Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
      star (phiIn C yStar false (case1MkZ C zOut bc0 u) * phiOut C yStar (case1MkZ C zOut bc0 u)) *
        (phiIn C yStar true (case1MkZ C zOut bc1 u) *
          phiOut C yStar (case1MkZ C zOut bc1 u)) = 0 := by
  classical
  simp_rw [phiIn_mul_phiOut_eq_rhs C hC yStar]
  rw [← (splitSubsetEquiv
    (Finset.inter_subset_right : case1Inter C t ⊆ ctrlBlock1Rest C)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun uR _ => ?_
  rw [Finset.sum_congr rfl fun uU _ => case1_rhs_term_factor C htNotDc yStar zOut bc0 bc1 uR uU,
    ← Finset.mul_sum]
  rw [sum_prod_bool_eq_prod_sum (case1Inter C t)
    fun q c => star (rhsAlpha C yStar false q c) * rhsAlpha C yStar true q c]
  have htU : inWire (a := a) t ∈ case1Inter C t :=
    Finset.mem_inter.mpr ⟨mem_blockOf C.l2 _, inWire_mem_erase_ctrl htS1⟩
  rw [Finset.prod_eq_zero htU (rhsAlpha_orth C yStar false (Nat.le_of_lt t.isLt)), mul_zero]

private lemma case1_lhs_inner_eq (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool)
    (bc0 bc1 : Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
      star (phiIn C yStar false (case1MkZ C zOut bc0 u) * phiOut C yStar (case1MkZ C zOut bc0 u)) *
        (phiIn C yStar true (case1MkZ C zOut bc1 u) * phiOut C yStar (case1MkZ C zOut bc1 u)) =
    ((‖phiOut C yStar zOut‖ ^ 2 : ℝ) : ℂ) *
      ∑ r : Bool, ∑ s : Bool,
        star (gate1Entry (C.w2 (ctrlWire n a)) bc0 r) *
        gate1Entry (C.w2 (ctrlWire n a)) bc1 s *
        (star (gate1Entry (C.w1 (ctrlWire n a)) r false) *
          gate1Entry (C.w1 (ctrlWire n a)) s true *
          (if r = s then (1 : ℂ) else ((1 - 2 * lhsDelta C yStar : ℝ) : ℂ))) := by
  have hΦ : ∀ b bc u,
      phiIn C yStar b (case1MkZ C zOut bc u) * phiOut C yStar (case1MkZ C zOut bc u) =
      (phiOut C yStar zOut * (gate1Entry (C.w1 (ctrlWire n a)) false b *
          gate1Entry (C.w2 (ctrlWire n a)) bc false)) * lhsV0 C yStar u +
      (phiOut C yStar zOut * (gate1Entry (C.w1 (ctrlWire n a)) true b *
          gate1Entry (C.w2 (ctrlWire n a)) bc true)) * lhsV1 C yStar u := fun b bc u => by
    rw [phiOut_congr C yStar (z₂ := zOut) fun _ hq => by simp [hq], phiIn_split_ctrl_eq]
    have hu : (fun q : {q // q ∈ ctrlBlock1Rest C} => case1MkZ C zOut bc u q.val) = u :=
      funext fun q => by simp [q.property]
    rw [case1MkZ_ctrl, hu]
    ring
  change cInner _ _ = _
  simp_rw [hΦ]
  rw [cInner_linComb, lhsV0_inner_self, lhsV1_inner_self, lhsV1_inner_lhsV0,
    show cInner (lhsV0 C yStar) (lhsV1 C yStar) = _ from lhsV0_inner_lhsV1 C yStar]
  simp only [star_mul, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    Complex.ofReal_pow, ← star_mul_self_eq_norm_sq]
  ring

private lemma case1_lhs_pos (yStar : Fin n → Bool) (hdelta_le : lhsDelta C yStar ≤ (4 : ℝ)⁻¹)
    (zOut : Fin (n + 1 + a) → Bool) (hzOut : phiOut C yStar zOut ≠ 0) :
    0 < ∑ bc0 : Bool, ∑ bc1 : Bool,
      ‖∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
        star (phiIn C yStar false (case1MkZ C zOut bc0 u) *
          phiOut C yStar (case1MkZ C zOut bc0 u)) *
          (phiIn C yStar true (case1MkZ C zOut bc1 u) *
            phiOut C yStar (case1MkZ C zOut bc1 u))‖ ^ 2 := by
  let g0 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r false
  let g1 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r true
  let d : ℝ := 1 - 2 * lhsDelta C yStar
  simp_rw [case1_lhs_inner_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    mul_pow, ← Finset.mul_sum, parseval_gate1_bilin]
  have hM_ge : (4 : ℝ)⁻¹ ≤ ∑ r : Bool, ∑ s : Bool,
      ‖star (g0 r) * g1 s * (if r = s then (1 : ℂ) else (d : ℂ))‖ ^ 2 := by
    have hd_sq : (4 : ℝ)⁻¹ ≤ d ^ 2 := by nlinarith
    have hsum1 : (∑ r : Bool, ∑ s : Bool, (4 : ℝ)⁻¹ * (‖g0 r‖ ^ 2 * ‖g1 s‖ ^ 2)) = (4 : ℝ)⁻¹ := by
      simp_rw [← Finset.mul_sum, Fintype.sum_bool, add_comm]
      rw [gate1_unit_vec (C.w1 (ctrlWire n a)) true, mul_one, mul_one,
        gate1_unit_vec (C.w1 (ctrlWire n a)) false, mul_one]
    rw [← hsum1]
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
    simp only [norm_mul, norm_star, mul_pow]
    split_ifs
    · simp only [norm_one, one_pow, mul_one]
      nlinarith [sq_nonneg ‖g0 r‖, sq_nonneg ‖g1 s‖]
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hd_sq (mul_nonneg (sq_nonneg ‖g0 r‖) (sq_nonneg ‖g1 s‖))]
  have := norm_pos_iff.mpr hzOut
  positivity

/-- Step 4 of PFGT (Case 1): if `n ≥ 3` and some target `t ∈ T ∩ S₁` lies outside `Dc`,
`case1_lhs_pos` and `case1_rhs_zero` yield an immediate contradiction. -/
private lemma fanout_case1_contradiction (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    {t : Fin n} (htS1 : inWire (a := a) t ∈ ctrlBlock1 C)
    (htNotDc : blockOf C.l2 (inWire (a := a) t) ≠ ctrlBlock2 C) : False := by
  classical
  let S₁ := ctrlBlock1 C
  let S₁' := ctrlBlock1Rest C
  have hcard_out : (Finset.univ.filter fun i : Fin n => inWire (a := a) i ∉ S₁).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj =>
      (fanout_outsideControl_structure C hC (Finset.mem_filter.mp hj).2).unique_outside i
        (Finset.mem_filter.mp hi).2
  have hcard_in : 1 < (Finset.univ.filter fun i : Fin n => inWire (a := a) i ∈ S₁).card := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => inWire (a := a) i ∈ S₁)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp hcard_in
  have hi1S' : inWire (a := a) i₁ ∈ S₁' := inWire_mem_erase_ctrl (Finset.mem_filter.mp hi₁).2
  have hi2S' : inWire (a := a) i₂ ∈ S₁' := inWire_mem_erase_ctrl (Finset.mem_filter.mp hi₂).2
  let yStar : Fin n → Bool := fun i =>
    if ‖gate1Entry (C.w1 (inWire (a := a) i)) true false‖ ^ 2 ≤ (2 : ℝ)⁻¹ then false else true
  have hp_le : ∀ i : Fin n,
      ‖gate1Entry (C.w1 (inWire (a := a) i)) true (yStar i)‖ ^ 2 ≤ (2 : ℝ)⁻¹ := fun i => by
    dsimp only [yStar]
    split_ifs with h
    · exact h
    · nlinarith [gate1_true_sq_sum (C.w1 (inWire (a := a) i))]
  have hdelta_le : lhsDelta C yStar ≤ (4 : ℝ)⁻¹ := by
    unfold lhsDelta
    split_ifs
    · have hi2er : inWire (a := a) i₂ ∈ S₁'.erase (inWire (a := a) i₁) :=
        Finset.mem_erase.mpr ⟨fun h => hi12 (inWire_injective h).symm, hi2S'⟩
      rw [← Finset.mul_prod_erase S₁' _ hi1S', ← Finset.mul_prod_erase _ _ hi2er,
        parityInput_inWire, parityInput_inWire, ← mul_assoc]
      have hrest : ∏ q ∈ (S₁'.erase (inWire (a := a) i₁)).erase (inWire (a := a) i₂),
          ‖gate1Entry (C.w1 q) true (parityInput n a yStar false q)‖ ^ 2 ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => gate1_norm_sq_le_one _ _ _
      exact (mul_le_of_le_one_right (by positivity) hrest).trans <|
        (mul_le_mul (hp_le i₁) (hp_le i₂) (sq_nonneg _) (by norm_num)).trans (by norm_num)
    · norm_num
  obtain ⟨zOut, hzOut⟩ := phiOut_exists_ne_zero C yStar
  have hpos := case1_lhs_pos C yStar hdelta_le zOut hzOut
  simp_rw [case1_rhs_zero C hC htS1 htNotDc yStar zOut, norm_zero, zero_pow two_ne_zero,
    Finset.sum_const_zero] at hpos
  linarith

/-- For `n ≥ 3`, any depth-2 `QAC⁰` circuit cleanly computing `Fanout_n` must place every target
wire in both `ctrlBlock1 C` and `ctrlBlock2 C`. -/
theorem fanout_all_targets_in_ctrlBlocks (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C) :
    TargetsInCtrlBlocks C := by
  have hno_split : ∀ t : Fin n,
      inWire (a := a) t ∈ ctrlBlock1 C → blockOf C.l2 (inWire (a := a) t) = ctrlBlock2 C :=
    fun t ht => by_contra fun hne => fanout_case1_contradiction C hn hC ht hne
  have hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C := fun i => by_contra fun hi => by
    have hstruct := fanout_outsideControl_structure C hC hi
    obtain ⟨t, hti⟩ : ∃ t : Fin n, t ≠ i :=
      if h0 : i = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
      else ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have htS1 : inWire (a := a) t ∈ ctrlBlock1 C :=
      by_contra fun ht => hti (hstruct.unique_outside t ht)
    exact hstruct.disjoint_in_ctrlBlock2 t htS1 (hno_split t htS1 ▸ mem_blockOf C.l2 _)
  exact ⟨hallS1, fun i => hno_split i (hallS1 i) ▸ mem_blockOf C.l2 _⟩

end Case1Overlap

end Cslib.Quantum.QAC0Depth2Parity
