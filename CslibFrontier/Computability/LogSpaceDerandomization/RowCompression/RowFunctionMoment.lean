/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.RowFunction
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.FourthMoment
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.MomentSchedule
public import CslibFrontier.Computability.LogSpaceDerandomization.HeavyCountRarity
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.FalseOverflowNorm

/-!
# Integrated comparison for a general row function

The fourth moment of the error of a compressed row, for a general row function
(`Cslib.RowCompression.RowFunction`) and on the full row mask. A uniform endpoint root error
becomes a row fourth moment through the union of the two output supports, of cardinality at most
`2 K`. The complementary false-overflow event is paid at the already added raw prefix `j + 1`. All
masks and errors may depend on the same environment; true first entries are arbitrary nonnegative
reals. The constants are fixed before the row function and the environment.

This is the conditional fourth-moment assembly corresponding to §8.2, Proposition 8.5
(printed pp. 45–49), of [OpenAI2026LogSpace], revision 7ef5c0cc; stochastic prefix estimates are
hypotheses. The proofs are those of the hierarchy's normalized atoms; Samuel Schlesinger supplied
the adapted compression and norm proof patterns.

## Main results

* `Cslib.RowCompression.RowFunction.exists_compression_rowNormPow_le`: the error is paid by the
  weighted prefix, no-overflow, true-overflow and false-overflow budgets.
* `Cslib.RowCompression.RowFunction.exists_moment_le`: the same from moments of the raw prefixes.
-/

public section

namespace Cslib.RowCompression.RowFunction

open Finset Cslib.Probability
open scoped BigOperators

section Support

variable {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ L : ℝ} (h : RowFunction H e g η₀ T R₀ L)
include h

open Classical in
/-- Fewer than `K` entries of a row have a nonzero output. -/
theorem card_support_lt {ι : Type*} (s : Finset ι) (a : State ι) {K : ℕ} (hK : 0 < K) :
    #{y ∈ s | H (a.row y 0) (a.row y 1) (firstRank s K a.defaultValue a.row) ≠ 0} < K := by
  by_contra hcard
  have hq : e < kthLargest K s (fun y => a.row y 0) :=
    (lt_kthLargest_iff hK (by linarith [h.margin, h.flat_pos, h.flat_lt])).mpr <|
      (not_lt.mp hcard).trans <| card_le_card fun y hy => mem_filter.mpr
        ⟨(mem_filter.mp hy).1, not_le.mp fun hx => (mem_filter.mp hy).2 (h.entry_zero hx)⟩
  obtain ⟨y, hy⟩ := card_pos.mp (hK.trans_le (not_lt.mp hcard))
  exact (mem_filter.mp hy).2 (h.gate_zero (by
    linarith [h.margin, h.flat_pos, h.flat_lt,
      kthLargest_le_firstRank (s := s) (K := K) (z := a.defaultValue) (w := a.row)]))

open Classical in
/-- The root error has support below `2 K`, independently of row width and defaults. -/
theorem sum_rootError_four {ι : Type*} (S : Finset ι) {K : ℕ} (hK : 0 < K) (a b : State ι)
    {E : ℝ} (hE : ∀ y ∈ S, |stateRootError H S K a b y| ≤ E) :
    ∑ y ∈ S, |stateRootError H S K a b y| ^ 4 ≤ 2 * (K : ℝ) * E ^ 4 := by
  let Z := {y ∈ S | H (a.row y 0) (a.row y 1) (firstRank S K a.defaultValue a.row) ≠
    0} ∪
    {y ∈ S | H (b.row y 0) (b.row y 1) (firstRank S K b.defaultValue b.row) ≠ 0}
  have hZ : Z ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : Z.card ≤ 2 * K := (card_union_le _ _).trans (by
    have := h.card_support_lt S a hK
    have := h.card_support_lt S b hK
    omega)
  calc
    _ = ∑ y ∈ Z, |stateRootError H S K a b y| ^ 4 :=
      (sum_subset hZ fun y hy hyt => by
        have ha : H (a.row y 0) (a.row y 1)
            (firstRank S K a.defaultValue a.row) = 0 :=
          by_contra fun hz => hyt (mem_union_left _ (mem_filter.mpr ⟨hy, hz⟩))
        have hb : H (b.row y 0) (b.row y 1)
            (firstRank S K b.defaultValue b.row) = 0 :=
          by_contra fun hz => hyt (mem_union_right _ (mem_filter.mpr ⟨hy, hz⟩))
        simp only [stateRootError, ha, hb, Real.zero_rpow (by norm_num : (4⁻¹ : ℝ) ≠ 0), sub_self,
          abs_zero, zero_pow (by decide : 4 ≠ 0)]).symm
    _ ≤ ∑ _y ∈ Z, E ^ 4 := sum_le_sum fun y hy => pow_le_pow_left₀ (abs_nonneg _) (hE y (hZ hy)) 4
    _ = (Z.card : ℝ) * E ^ 4 := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

open Classical in
/-- **The false-type contribution to the final output error.** Taking the union of the
possible false first overflows gives the sum of their raw-prefix charges. Both sides use the
same `RootMetric` normalization, and no independence or final-output error premise is required. -/
theorem rowNormPow_falseFirstOverflowBefore_le {η N u : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hNu : 0 ≤ N * u)
    (X Y : Ω → V → Prop) [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]
    (n : ℕ → ℕ) {K : ℕ} (hK : 0 < K) (m : ℕ) (hn : ∀ j < m, 0 < n j)
    (Δ : Ω → V → ℕ → V → Fin 2 → ℝ) (a : Ω → V → State V)
    (truth : Ω → V → V → Fin 2 → ℝ)
    (ha : ∀ σ x, X σ x → (a σ x).defaultValue = 0)
    (hfirst : ∀ σ x y, X σ x → Y σ y → 0 ≤ truth σ x y 0)
    (hsecond : ∀ j < m, ∀ σ x y, X σ x → Y σ y →
      truth σ x y 0 ≤ dyadicFloor η m j / 4 → truth σ x y 1 = 0) :
    let S := fun σ => ({y | Y σ y} : Finset V)
    let b := fun σ x => iterate (S σ) n (fun _ => K) (dyadicFloor η m) (Δ σ x) (a σ x) m
    let F := fun j σ x => IsFirstOverflow (S σ) n (fun _ => K)
      (dyadicFloor η m) (Δ σ x) (a σ x) j ∧
        ¬ heavyCountEvent Y univ (fun y => truth σ x y 0) (dyadicFloor η m j) (n j) σ
    rowNormPow 4 N u X Y (fun σ x y =>
      if ∃ j < m, F j σ x then stateRootError H (S σ) K (b σ x) ⟨0, truth σ x⟩ y
        else 0) ≤
      ∑ j ∈ range m, (64 * (K : ℝ) * R₀ ^ 4 / ((n j : ℝ) * dyadicFloor η m j ^ 4))
        * rowNormPow 4 N u X Y (fun σ x y => clippedError (truth σ x y 0) (truth σ x y 1)
          (uncompressedRow (Δ σ x) (a σ x).row (j + 1) y)) := by
  classical
  exact (rowNormPow_ite_exists_le_sum hNu X Y m _ _).trans <| sum_le_sum fun j hj =>
    rowNormPow_falseFirstOverflow_le_of_bound hη hη1 hNu X Y n K m j (mem_range.mp hj)
      (hn j (mem_range.mp hj)) Δ a truth
      (fun σ x y => stateRootError H ({y | Y σ y} : Finset V) K
        (iterate ({y | Y σ y} : Finset V) n (fun _ => K) (dyadicFloor η m) (Δ σ x) (a σ x) m)
        ⟨0, truth σ x⟩ y)
      (pow_nonneg ((h.root_range 0 0 0).1.trans (h.root_range 0 0 0).2) 4)
      (fun _ _ _ => h.sum_rootError_four _ hK _ _ fun y _ => h.abs_stateRootError_le _ K _ _ y)
      ha hfirst (hsecond j (mem_range.mp hj))

end Support

variable {e g η₀ T R₀ L : ℝ}

open Classical in
/-- The fourth moment of the output error is at most the weighted prefix, no-overflow final and
true-overflow budgets plus the false-overflow charge of the raw prefixes. The masks and all errors
may be correlated. No factor counts endpoints or groups. -/
theorem exists_compression_rowNormPow_le {K : ℕ} (hK : 0 < K) {scale : ℝ} (hs : 0 < scale)
    (hmargin : scale ≤ η₀)
  (hcapscale : scale ≤ T / 10000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ scale → η ≤ 1 →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
        ∀ {Ω V : Type*} [Fintype Ω] [Fintype V]
        (N u : ℝ), 0 ≤ N * u → ∀ (X Y : Ω → V → Prop)
        [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]
        (n : ℕ → ℕ) (m : ℕ), (∀ i < m, K ≤ n i) →
        ∀ (Δ : Ω → V → ℕ → V → Fin 2 → ℝ) (raw : Ω → V → V → Fin 2 → ℝ)
        (truth : Ω → V → V → Fin 2 → ℝ),
        (∀ σ x y, X σ x → Y σ y → 0 ≤ truth σ x y 0) →
        (∀ σ x y, X σ x → Y σ y → |truth σ x y 1| ≤ scale / 2) →
        (∀ j < m, ∀ σ x y, X σ x → Y σ y →
          truth σ x y 0 ≤ dyadicFloor η m j / 4 → truth σ x y 1 = 0) →
        ∀ (ε : ℕ → Ω → V → ℝ) (εfinal : Ω → V → ℝ),
        (∀ i < m, ∀ σ x, X σ x → 0 ≤ ε i σ x) →
        (∀ σ x, X σ x → 0 ≤ εfinal σ x) →
        (∀ i < m, ∀ σ x y, X σ x → Y σ y →
          clippedError (truth σ x y 0) (truth σ x y 1)
            (uncompressedRow (Δ σ x) (raw σ x) (i + 1) y) ≤ ε i σ x) →
        (∀ σ x y, X σ x → Y σ y →
          clippedError (truth σ x y 0) (truth σ x y 1)
            (uncompressedRow (Δ σ x) (raw σ x) m y) ≤ εfinal σ x) →
        let S := fun σ => ({y | Y σ y} : Finset V)
        let actual := fun σ x => iterate (S σ) n (fun _ => K)
          (dyadicFloor η m) (Δ σ x) ⟨0, raw σ x⟩ m
        let Pre := fun σ x => ∑ i ∈ range m, dyadicFloor η m i * ε i σ x
        let No := fun σ x => if ∀ i < m,
          stepThreshold (S σ) n (fun _ => K) (dyadicFloor η m) (Δ σ x) ⟨0, raw σ x⟩ i ≤
            dyadicFloor η m i then εfinal σ x else 0
        let Tail := fun σ x => ∑ j ∈ range m,
          if IsFirstOverflow (S σ) n (fun _ => K) (dyadicFloor η m) (Δ σ x) ⟨0, raw σ x⟩ j ∧
            heavyCountEvent Y univ (fun y => truth σ x y 0) (dyadicFloor η m j) (n j) σ then
              ∑ i ∈ Ico j m, (28 : ℝ) ^ (m - i) * ε i σ x else 0
        rowNormPow 4 N u X Y (fun σ x y =>
          stateRootError H (S σ) K (actual σ x) ⟨0, truth σ x⟩ y) ≤
          128 * (K : ℝ) * (A ^ 4 * vertexNormPow 4 N u X Pre +
            C ^ 4 * vertexNormPow 4 N u X No + C ^ 4 * vertexNormPow 4 N u X Tail) +
          ∑ j ∈ range m, (64 * (K : ℝ) * R₀ ^ 4 / ((n j : ℝ) * dyadicFloor η m j ^
            4)) *
            rowNormPow 4 N u X Y (fun σ x y => clippedError (truth σ x y 0) (truth σ x y 1)
              (uncompressedRow (Δ σ x) (raw σ x) (j + 1) y)) := by
  classical
  obtain ⟨C, hC, hscales⟩ := sharp_compression (e := e) (g := g) (R₀ := R₀) (L := L)
    hK hs hmargin hcapscale
  refine ⟨C, hC, fun η hη hmargin hη1 => ?_⟩
  obtain ⟨A, hA, hbound⟩ := hscales η hη hmargin
  refine ⟨A, hA, fun {H} h {Ω V} _ _ N u hNu X Y _ _ n m hcapacity Δ raw truth hfirst hsecond
    hvanish ε εfinal hε hεfinal herr herrfinal => ?_⟩
  dsimp only
  have hfalse := h.rowNormPow_falseFirstOverflowBefore_le hη hη1 hNu X Y n hK m
    (fun i hi => hK.trans_le (hcapacity i hi)) Δ
    (fun σ x => ⟨0, raw σ x⟩) truth (fun _ _ _ => rfl) hfirst hvanish
  refine (rowNormPow_le_three_budgets_add_ite hNu X Y _ _ K A C _ _ _
    fun σ x hx hf => ?_).trans (add_le_add_right hfalse _)
  exact h.sum_rootError_four _ hK _ _
    (hbound h _ n (Δ σ x) (raw σ x) (truth σ x) m
      (fun j => heavyCountEvent Y univ (fun y => truth σ x y 0) (dyadicFloor η m j) (n j) σ)
      (fun y hy => hfirst σ x y hx (mem_filter.mp hy).2)
      (fun y hy => hsecond σ x y hx (mem_filter.mp hy).2) hcapacity
      (fun i => ε i σ x) (fun i hi => hε i hi σ x hx)
      (fun i hi y hy => herr i hi σ x y hx (mem_filter.mp hy).2)
      (εfinal σ x) (hεfinal σ x hx)
      (fun y hy => herrfinal σ x y hx (mem_filter.mp hy).2) hf)

open Classical in
/-- **The fourth moment of the output error from moments of the raw prefixes**, on the full row
mask. `C` is fixed before the floor `η`, and `A` after it. -/
theorem exists_moment_le {K : ℕ} (hK : 0 < K) {scale : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀)
    (hcapscale : scale ≤ T / 10000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ scale → η ≤ 1 →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
      ∀ {Ω V : Type*} [Fintype Ω] [Fintype V]
      (N u : ℝ) ( _hNu : 0 ≤ N * u) (X Y : Ω → V → Prop)
      (m : ℕ) ( _hm : 0 < m) (n : ℕ → ℕ)
      (_hnscale : ∀ i < m, 2 ^ (64 * dyadicSlack m i) ≤ n i)
      (Δ : Ω → V → ℕ → V → Fin 2 → ℝ) (raw truth : Ω → V → V → Fin 2 → ℝ),
      let S := fun σ => ({y | Y σ y} : Finset V)
      let err := fun i σ x => kthLargest 1 (S σ) (fun y =>
        clippedError (truth σ x y 0) (truth σ x y 1) (uncompressedRow (Δ σ x) (raw σ x) (i + 1) y))
      (∀ i < m, K ≤ n i) →
      (∀ σ x y, X σ x → Y σ y → 0 ≤ truth σ x y 0) →
      (∀ σ x y, X σ x → Y σ y → |truth σ x y 1| ≤ scale / 2) →
      (∀ j < m, ∀ σ x y, X σ x → Y σ y → truth σ x y 0 ≤ dyadicFloor η m j / 4 → truth σ x y 1 =
        0) →
      ∀ ε B : ℝ, 0 ≤ ε → 0 ≤ B →
      (∀ i < m, rowNormPow 4 N u X Y (fun σ x y =>
        clippedError (truth σ x y 0) (truth σ x y 1) (uncompressedRow (Δ σ x) (raw σ x) (i + 1)
          y)) ≤
        (ε * 2 ^ dyadicSlack m i) ^ 4) →
      (vertexNormPow 4 N u X (fun σ x => ∑ j ∈ range m,
        if IsFirstOverflow (S σ) n (fun _ => K) (dyadicFloor η m) (Δ σ x) ⟨0, raw σ x⟩ j ∧
          heavyCountEvent Y univ (fun y => truth σ x y 0) (dyadicFloor η m j) (n j) σ then
          ∑ i ∈ Ico j m, (28 : ℝ) ^ (m - i) * err i σ x else 0) ≤ (B * ε) ^ 4) →
      rowNormPow 4 N u X Y (fun σ x y => stateRootError H (S σ) K
        (iterate (S σ) n (fun _ => K) (dyadicFloor η m) (Δ σ x) ⟨0, raw σ x⟩ m)
        ⟨0, truth σ x⟩ y) ≤
      (128 * (K : ℝ) * (A ^ 4 * (η / 511) ^ 4 + C ^ 4 * 2 ^ 4 + C ^ 4 * B ^ 4) + 64 * (K :
        ℝ) *
        R₀ ^ 4 / η ^ 4 / 63) * ε ^ 4 := by
  obtain ⟨C, hC, hscale⟩ := exists_compression_rowNormPow_le (e := e) (g := g) (R₀ := R₀) (L := L)
    hK hs hmargin hcapscale
  refine ⟨C, hC, fun η hη hηs hη1 => ?_⟩
  obtain ⟨A, hA, hbound⟩ := hscale η hη hηs hη1
  refine ⟨A, hA, ?_⟩
  intro H h Ω V _ _ N u hNu X Y m hm n hnscale Δ raw truth S err hn hfirst hsecond hzero ε B hε hB
    hrow htail
  have he (i : ℕ) : vertexNormPow 4 N u X (err i) ≤ rowNormPow 4 N u X Y
      (fun σ x y => clippedError (truth σ x y 0) (truth σ x y 1) (uncompressedRow (Δ σ x) (raw σ
        x) (i + 1) y)) := by
    simpa only [abs_of_nonneg (clippedError_nonneg _ _ _)] using vertex_row_max X Y hNu
      (fun σ x y => clippedError (truth σ x y 0) (truth σ x y 1)
        (uncompressedRow (Δ σ x) (raw σ x) (i + 1) y))
  have herr (i : ℕ) (σ : Ω) (x y : V) (hy : Y σ y) :
      clippedError (truth σ x y 0) (truth σ x y 1) (uncompressedRow (Δ σ x) (raw σ x) (i + 1) y) ≤
        err i σ x := by
    simpa only [abs_of_nonneg (clippedError_nonneg _ _ _)] using abs_le_kthLargest_one (S σ)
      (fun y => clippedError (truth σ x y 0) (truth σ x y 1)
        (uncompressedRow (Δ σ x) (raw σ x) (i + 1) y)) y (mem_filter.mpr ⟨mem_univ _, hy⟩)
  have hb := hbound h N u hNu X Y n m hn Δ raw truth hfirst hsecond hzero err (err (m - 1))
    (fun _ _ _ _ _ => kthLargest_nonneg) (fun _ _ _ => kthLargest_nonneg)
    (fun i _ σ x y _ hy => herr i σ x y hy)
    (fun σ x y _ hy => by simpa only [Nat.sub_add_cancel hm] using herr (m - 1) σ x y hy)
  dsimp only at hb
  have hp' := (vertexNormPow_sum_le_pow_sum (X := X) (by decide : 4 ≠ 0) hNu (range m) err
    (dyadicFloor η m) (fun i => ε * 2 ^ dyadicSlack m i) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun i hi => (he i).trans (hrow i (mem_range.mp hi)))).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (pre_schedule_sum hη.le hε m) 4)
  have hf : vertexNormPow 4 N u X (fun σ x => if ∀ i < m,
      stepThreshold (S σ) n (fun _ => K) (dyadicFloor η m) (Δ σ x) ⟨0, raw σ x⟩ i ≤ dyadicFloor
        η m i
      then err (m - 1) σ x else 0) ≤ (2 * ε) ^ 4 := by
    refine (vertex_mono_nonneg X hNu _ _
      (fun _ _ => by split_ifs <;> first | exact kthLargest_nonneg | exact le_rfl)
      (fun _ _ => by split_ifs <;> first | exact le_rfl | exact kthLargest_nonneg)).trans ?_
    have hd : dyadicSlack m (m - 1) = 1 := by simp [dyadicSlack, Nat.sub_add_cancel hm]
    simpa only [hd, pow_one, mul_comm] using (he (m - 1)).trans (hrow (m - 1) (by omega))
  have hcharge' := (sum_le_sum (s := range m) fun i hi =>
    mul_le_mul_of_nonneg_left (hrow i (mem_range.mp hi))
      (by positivity : 0 ≤ 64 * (K : ℝ) * R₀ ^ 4 /
        ((n i : ℝ) * dyadicFloor η m i ^ 4))).trans
    (false_schedule_sum_capacity (ε := ε) (R := R₀) hη (Nat.cast_nonneg K) m n
      hnscale)
  calc
    _ ≤ 128 * (K : ℝ) * (A ^ 4 * (η * ε / 511) ^ 4 + C ^ 4 * (2 * ε) ^ 4 + C ^ 4 * (B * ε) ^ 4)
 +
        64 * (K : ℝ) * R₀ ^ 4 / η ^ 4 * ε ^ 4 / 63 :=
      hb.trans (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp' (by positivity))
          (mul_le_mul_of_nonneg_left hf (by positivity)))
          (mul_le_mul_of_nonneg_left htail (by positivity))) (by positivity)) hcharge')
    _ = _ := by ring
end Cslib.RowCompression.RowFunction
