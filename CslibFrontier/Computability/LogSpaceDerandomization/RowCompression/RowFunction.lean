/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.BoundedCap
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.FalseOverflow
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Reference
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.SaturatedRoot
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Stationary
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.PreloadedIteration
import CslibFrontier.Foundations.Data.Finset.KthLargest.Truncation

/-!
# Sharp comparison for a general row function

A row function takes an entry, a second signal and the rank of the row. `RowFunction` lists what
the comparison of a compressed row with the true row uses of it: it vanishes at light entries and
at heavy ranks, is constant in the rank near zero and in the entry from a cap on, and has a
bounded Lipschitz fourth root. True entries are arbitrary nonnegative reals; no compression state
is capped. Final and tail constants are fixed before the later dyadic compression floor; only the
stationary coefficient may depend on that floor.

The proofs are those of the hierarchy's normalized atoms, which adapt Samuel Schlesinger's proof
patterns for polynomial rows; that instance is
`Matrix.FourthRootHierarchyParams.NormalizedRow.exists_rowFunction`. This is the
deterministic fourth-root comparison part of §8.2, Lemmas 8.2–8.3 (printed
pp. 46–48), of [OpenAI2026LogSpace], revision 7ef5c0cc, using fourth rather than eighth roots. Raw
prefix errors and capacity schedules remain caller inputs.

## Main definitions

* `Cslib.RowCompression.RowFunction`: the requirements on a row function.

## Main results

* `Cslib.RowCompression.RowFunction.sharp_compression`: the error of a compressed row on the
  complement of false first overflow.
-/

public section

universe u

namespace Cslib.RowCompression

open Finset
open scoped BigOperators

/-- The requirements on a row function `H` of an entry, a second signal and a rank: the entry
threshold `e`, the gate threshold `g`, the flat part `η₀` of the gate, the cap `T` of the entry and
the bound `R₀` and the Lipschitz constant `L` of the fourth root. -/
structure RowFunction (H : ℝ → ℝ → ℝ → ℝ) (e g η₀ T R₀ L : ℝ) : Prop where
  /-- The gate is flat on a nontrivial interval. -/
  flat_pos : 0 < η₀
  /-- The gate closes after its flat part. -/
  flat_lt : η₀ < g
  /-- The entry threshold is separated from the closed gate. -/
  margin : 3 * g < e
  /-- The cap is above the entry threshold. -/
  entry_le : e ≤ T
  /-- The function is nonnegative. -/
  nonneg (x v q : ℝ) : 0 ≤ H x v q
  /-- The function vanishes at light entries. -/
  entry_zero {x v q : ℝ} : x ≤ e → H x v q = 0
  /-- The function vanishes at heavy ranks. -/
  gate_zero {x v q : ℝ} : g ≤ q → H x v q = 0
  /-- The function is constant on the flat part of the gate. -/
  gate_flat {x v q q' : ℝ} : q ≤ η₀ → q' ≤ η₀ → H x v q = H x v q'
  /-- The function is constant in the entry from the cap on. -/
  saturates {x x' v q : ℝ} : T ≤ x → T ≤ x' → H x v q = H x' v q
  /-- The fourth root is Lipschitz. -/
  root_dist (x v q x' v' q' : ℝ) :
    |H x v q ^ (4⁻¹ : ℝ) - H x' v' q' ^ (4⁻¹ : ℝ)| ≤ L * (|x - x'| + |v - v'| + |q - q'|)
  /-- The fourth root is bounded. -/
  root_le (x v q : ℝ) : H x v q ^ (4⁻¹ : ℝ) ≤ R₀

namespace RowFunction

variable {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ L : ℝ} (h : RowFunction H e g η₀ T R₀ L)
include h

/-- The fourth root has a uniform range. -/
theorem root_range (x v q : ℝ) : 0 ≤ H x v q ^ (4⁻¹ : ℝ) ∧ H x v q ^ (4⁻¹ : ℝ) ≤ R₀ :=
  ⟨Real.rpow_nonneg (h.nonneg _ _ _) _, h.root_le _ _ _⟩

/-- The root error is at most the bound of the root. -/
theorem abs_stateRootError_le {ι : Type*} (S : Finset ι) (K : ℕ) (a b : State ι) (y : ι) :
    |stateRootError H S K a b y| ≤ R₀ := by
  have ha := h.root_range (a.row y 0) (a.row y 1) (firstRank S K a.defaultValue a.row)
  have hb := h.root_range (b.row y 0) (b.row y 1) (firstRank S K b.defaultValue b.row)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The cap is positive. -/
theorem cap_pos : 0 < T := by
  linarith [h.margin, h.entry_le, h.flat_pos, h.flat_lt]

private theorem lipschitz_nonneg : 0 ≤ L := by
  have := (abs_nonneg _).trans (h.root_dist 0 0 0 1 0 0)
  simpa using this

private theorem range_nonneg : 0 ≤ R₀ := (h.root_range 0 0 0).1.trans (h.root_range 0 0 0).2

/-- Scalar caps preserve the exact normalized output, including its closed rank gate. -/
private theorem eq_capped (d v r : ℝ) :
    H d v r = H (min T d) v
      (min T r) := by
  have he : H d v r = H (min T d) v r := by
    rcases le_total d T with hd | hd
    · rw [min_eq_right hd]
    · rw [min_eq_left hd]
      exact h.saturates hd le_rfl
  have hgate : g ≤ T := by linarith [h.margin, h.entry_le, h.flat_pos, h.flat_lt]
  by_cases hr : r ≤ T
  · rw [he, min_eq_right hr]
  · rw [h.gate_zero (hgate.trans (not_le.mp hr).le), min_eq_left (not_le.mp hr).le,
      h.gate_zero hgate]

omit h in
/-- The constant of the final error. -/
private noncomputable def finalConst (T R₀ L : ℝ) : ℝ := 4 * (R₀ / 2) + L * (2 * (4 * T + 5) + 1)

omit h in
/-- The constant of the stationary loss at the floor `δ`. -/
private noncomputable def preConst (L δ : ℝ) : ℝ := 3 * L * (12 * (1 + δ / 2) / (δ / 2))

omit h in
/-- The constant of the loss after the first overflow. -/
private noncomputable def tailConst (T R₀ L : ℝ) : ℝ :=
  4 * ((8 * R₀ + 3 * L) * (1 + 16 * (16 * (T + 1) + 1)))

private theorem finalConst_nonneg : 0 ≤ finalConst T R₀ L := by
  have := h.cap_pos
  have := h.range_nonneg
  have := h.lipschitz_nonneg
  unfold finalConst
  positivity

private theorem preConst_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ preConst L δ := by
  have := h.lipschitz_nonneg
  unfold preConst
  positivity

private theorem tailConst_nonneg : 0 ≤ tailConst T R₀ L := by
  have := h.cap_pos
  have := h.range_nonneg
  have := h.lipschitz_nonneg
  unfold tailConst
  positivity

variable {K : ℕ} (hK : 0 < K)
include hK

/-- Static comparison for arbitrary nonnegative truth, with only the actual first preloss
bounded. No input row or compression state is capped. -/
private theorem boundedLoss_root_bound :
    ∀ {ι : Type*} (s : Finset ι) (z : ℝ)
      (truth raw loss : ι → Fin 2 → ℝ),
      (∀ y ∈ s, 0 ≤ truth y 0) →
      (∀ y ∈ s, |loss y 0| ≤ T) →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ y ∈ s, clippedError (truth y 0) (truth y 1) (raw y) ≤ ε) →
      ∀ y ∈ s, |stateRootError H s K ⟨z,raw+loss⟩ ⟨z,truth+loss⟩ y| ≤ finalConst T R₀ L * ε := by
  have hL := h.lipschitz_nonneg
  have hroot := h.root_dist
  let B := 4*T+5
  let R := R₀ / 2
  have hT : 0 < T := h.cap_pos
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hR₀ : R₀ = 2 * R := by dsimp only [R]; ring
  have hR : 0 ≤ R := by
    have := h.root_range 0 0 0
    dsimp only [R]
    linarith
  intro ι s z truth raw loss hfirst hloss ε hε herr y hy
  change _ ≤ (4 * R + L * (2 * B + 1)) * ε
  by_cases hs : ε ≤ 1/2
  · have he (x : ι) (hx : x ∈ s) := abs_sub_le_of_clippedError_le
      (hfirst x hx) (by linarith : ε < 1) (herr x hx)
    have hc (x : ι) (hx : x ∈ s) :
        |min T ((raw+loss) x 0)-min T ((truth+loss) x 0)| ≤ B*ε :=
      abs_min_add_sub_min_add_le hT hε hs (he x hx).1 (hloss x hx)
    have hq : |min T (firstRank s K z (raw+loss))-
        min T (firstRank s K z (truth+loss))| ≤ B*ε := by
      simp only [firstRank, min_max_distrib_left]
      rw [← kthLargest_min (f := fun x => (raw+loss) x 0) hK hT.le,
        ← kthLargest_min (f := fun x => (truth+loss) x 0) hK hT.le]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        (by simpa only [sub_self, abs_zero] using mul_nonneg hB hε)
        (abs_kthLargest_sub_kthLargest_le hK (mul_nonneg hB hε) hc))
    unfold stateRootError
    rw [h.eq_capped, h.eq_capped ((truth+loss) y 0)]
    refine (hroot _ _ _ _ _ _).trans ?_
    have hv : |(raw+loss) y 1-(truth+loss) y 1| ≤ ε := by
      simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using (he y hy).2
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hc y hy) hv) hq) hL,
      mul_nonneg hR hε]
  · have ha : (0 : ℝ) ≤ _ ∧ _ ≤ 2 * R :=
      hR₀ ▸ h.root_range ((raw+loss) y 0) ((raw+loss) y 1) (firstRank s K z (raw+loss))
    have hb : (0 : ℝ) ≤ _ ∧ _ ≤ 2 * R :=
      hR₀ ▸ h.root_range ((truth+loss) y 0) ((truth+loss) y 1) (firstRank s K z (truth+loss))
    refine (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ : _ ≤ 2 * R).trans ?_
    nlinarith [not_le.mp hs, mul_nonneg (by positivity : 0 ≤ L * (2 * B + 1)) hε]

/-- Weighted stationary preloss reuses the existing theorem. Only this coefficient may
blow up as the later compression scale tends to zero; scalar root sensitivity stays fixed. -/
private theorem stationary_bound {scale : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀)
    {δ : ℝ} (hδ : 0 < δ) (hδs : δ ≤ scale) :
    ∀ {ι : Type*} (s : Finset ι) (n : ℕ → ℕ)
      (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ) (m j : ℕ), j ≤ m →
      (∀ i < j, stepThreshold s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ i ≤ dyadicFloor δ
        m i) →
      ∀ ε : ℕ → ℝ, (∀ i < j, 0 ≤ ε i) →
      (∀ i < j, ∀ y ∈ s, δ / 2 ≤ truth y 0 →
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      ∀ y ∈ s, |stateRootError H s K
        (stationaryState s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ truth j) ⟨0, truth⟩ y| ≤
        preConst L δ * ∑ i ∈ range j, dyadicFloor δ m i * ε i := by
  have hL := h.lipschitz_nonneg
  have hroot := h.root_dist
  intro ι s n Δ raw truth m j hj hno ε hε herr y hy
  unfold preConst
  have hηθ : δ ≤ e := by linarith [h.margin, h.flat_lt, h.flat_pos]
  simpa only [stateRootError, mul_assoc] using abs_stationaryState_root_sub_le_weighted_dyadic
    (H := H) (p := (4⁻¹ : ℝ)) (C := L)
    hδ hK hL le_rfl (half_pos hδ).le
    m j hj hno hε herr
    (fun x _ _ hx => h.entry_zero (hx.trans hηθ))
    (fun _ _ _ _ hq hq' => h.gate_flat (hq.2.trans (hδs.trans hmargin))
      (hq'.2.trans (hδs.trans hmargin)))
    (fun x v q x' v' q' _ _ _ _ => hroot x v q x' v' q') y hy


/-- Zero-increment continuation preserves the actual normalized decoder. -/
private theorem continuation_preserved {ι : Type*} (s : Finset ι) (n : ℕ → ℕ)
    (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ)
    {scale δ : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀)
    (hδ : 0 < δ) (hδs : δ ≤ scale) (m j r : ℕ) (hr : j + r ≤ m)
    (hno : ∀ i < j, stepThreshold s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ i ≤
      dyadicFloor δ m i)
    (hfirst : ∀ y ∈ s, 0 ≤ truth y 0) (hsecond : ∀ y ∈ s, |truth y 1| ≤ scale / 2)
    (hn : ∀ i, j ≤ i → i < m → K ≤ n i) (y : ι) (hy : y ∈ s) :
    let b := stationaryState s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ truth j
    let c := stationaryContinuation s n K (dyadicFloor δ m) Δ ⟨0, raw⟩ truth j r
    H (c.row y 0) (c.row y 1) (firstRank s K c.defaultValue c.row) =
      H (b.row y 0) (b.row y 1) (firstRank s K b.defaultValue b.row) := by
  have hb (y : ι) (ν : Fin 2) := abs_stationaryState_row_sub_le_dyadic
    (s := s) (n := n) (K := fun _ => K) (Δ := Δ) (a := ⟨0, raw⟩) (truth := truth)
    hδ.le m j (by omega) hno y ν
  exact reference_iterate_output_eq (H := H) hs.le hK
    (fun y hy => by linarith [(abs_le.mp (hb y 0)).1, hfirst y hy])
    (fun y hy => abs_le.mpr ⟨by linarith [(abs_le.mp (hb y 1)).1, (abs_le.mp (hsecond y hy)).1],
      by linarith [(abs_le.mp (hb y 1)).2, (abs_le.mp (hsecond y hy)).2]⟩)
    (hmargin.trans_lt h.flat_lt) h.margin
    (fun _ _ _ hx => h.entry_zero hx) (fun _ _ _ hq => h.gate_zero hq)
    (fun _ _ _ _ hq hq' => h.gate_flat (hq.2.trans hmargin) (hq'.2.trans hmargin)) r
    (fun i hi => hn (j + i) (Nat.le_add_right _ _) (by omega))
    (fun i _ => by linarith [dyadicFloor_le_scale_div hδ.le m (j + i)]) y hy

/-- Cap-free actual relative comparison at fixed shape. The bounded initial default is
necessary for the sentinel coupling; it is supplied by actual stationary preloss. -/
private theorem relative_bound {scale : ℝ} (hs : 0 < scale)
    (hscale : scale ≤ T / 10000) :
    ∀ {ι : Type u} (s : Finset ι) (n : ℕ → ℕ)
      (floors : ℕ → ℝ) (Δ : ℕ → ι → Fin 2 → ℝ)
      (truth raw loss : ι → Fin 2 → ℝ) (z : ℝ) (m : ℕ), z ≤ scale → 0 < m →
      (∀ i < m, K ≤ n i) → (∀ i < m, floors i ≤ scale) →
      (∀ y ∈ s, 0 ≤ truth y 0) →
      (∀ y ∈ s, |truth y 1| ≤ scale / 2) →
      (∀ y ∈ s, ∀ ν, |loss y ν| ≤ scale / 2) →
      ∀ ε : ℕ → ℝ, (∀ i ≤ m, 0 ≤ ε i) →
      (∀ i ≤ m, ∀ y ∈ s, clippedError (truth y 0) (truth y 1)
        (uncompressedRow Δ raw i y) ≤ ε i) → ∀ y ∈ s,
      |stateRootError H s K (iterate s n (fun _ => K) floors Δ ⟨z, raw + loss⟩ m)
        (iterate s n (fun _ => K) floors (fun _ => 0) ⟨z, truth + loss⟩ m) y| ≤
        tailConst T R₀ L / 4 * prefixErrorBudget ε m := by
  have hsat (d d' v r : ℝ) (hd : T ≤ d) (hd' : T ≤ d') : H d v r = H d' v r :=
    h.saturates hd hd'
  have hg (d v r : ℝ) (hr : T ≤ r) : H d v r = 0 :=
    h.gate_zero (by linarith [h.margin, h.entry_le, h.flat_pos, h.flat_lt])
  have hR := h.range_nonneg
  intro ι s n floors Δ truth raw loss z m hz hm hn hf hfirst hsecond hloss ε hε herr y hy
  have hbound := Cslib.RowCompression.iterate_root_bound H hsat R₀ hR
    (fun s K a b y => h.abs_stateRootError_le s K a b y)
    h.lipschitz_nonneg h.root_dist hg h.cap_pos s n floors Δ truth raw loss z scale K hs hscale hz
    hK m hm hn hf hfirst hsecond hloss ε hε herr y hy
  rwa [show tailConst T R₀ L / 4 = (8 * R₀ + 3 * L) * (1 + 16 * (16 * (T + 1) + 1)) by
    unfold tailConst; ring]

/-- Sharp no-overflow comparison with explicit constants. No initial-prefix error enters a
28-weighted budget. -/
private theorem noOverflow_bound {scale : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀) {δ : ℝ}
    (hδ : 0 < δ) (hδs : δ ≤ scale) :
    ∀ {ι : Type u} (s : Finset ι) (n : ℕ → ℕ)
      (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ) (m : ℕ),
      (∀ i < m, stepThreshold s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ i ≤ dyadicFloor δ
        m i) →
      (∀ y ∈ s, 0 ≤ truth y 0) →
      ∀ ε : ℕ → ℝ, (∀ i < m, 0 ≤ ε i) →
      (∀ i < m, ∀ y ∈ s, δ / 2 ≤ truth y 0 →
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      ∀ εfinal : ℝ, 0 ≤ εfinal →
      (∀ y ∈ s, clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw m y) ≤ εfinal) →
      ∀ y ∈ s, |stateRootError H s K
        (iterate s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ m) ⟨0, truth⟩ y| ≤
        preConst L δ * ∑ i ∈ range m, dyadicFloor δ m i * ε i +
          finalConst T R₀ L * εfinal := by
  intro ι s n Δ raw truth m hno hfirst ε hε herr εf hεf herrf y hy
  have hfinal := h.boundedLoss_root_bound hK (ι := ι)
  have hpre := h.stationary_bound hK hs hmargin hδ hδs (ι := ι)
  let actual := iterate s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ m
  let r := uncompressedRow Δ raw m
  let loss (y : _) (ν : _) := actual.row y ν - r y ν
  let ref := stationaryState s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ truth m
  have hloss (x) (_ : x ∈ s) : |loss x 0| ≤ T := by
    have hst := abs_stationaryState_row_sub_le_dyadic (s := s) (n := n) (K := fun _ => K)
      (Δ := Δ) (a := ⟨0, raw⟩) (truth := truth) hδ.le m m le_rfl hno x 0
    rw [stationaryState_row_sub] at hst
    change |loss x 0| ≤ δ / 100 at hst
    linarith [h.margin, h.entry_le, h.flat_pos, h.flat_lt]
  have hact := hfinal s actual.defaultValue truth r loss hfirst hloss εf hεf herrf y hy
  have hr : r + loss = actual.row := funext fun y => funext fun ν => by simp [loss]
  rw [hr] at hact
  have href := hpre s n Δ raw truth m m le_rfl hno ε hε herr y hy
  calc
    _ ≤ |stateRootError H s K actual ref y| + |stateRootError H s
      K ref ⟨0, truth⟩ y| := abs_sub_le _ _ _
    _ ≤ finalConst T R₀ L * εf + preConst L δ * ∑ i ∈ range m, dyadicFloor δ m i * ε i :=
      add_le_add hact href
    _ = _ := add_comm _ _

/-- Sharp no-overflow comparison. Cfinal is chosen before the later compression scale δ.
No initial-prefix error enters a 28-weighted budget. -/
theorem sharp_noOverflow {scale : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀) :
    ∃ Cfinal : ℝ, 0 ≤ Cfinal ∧ ∀ δ : ℝ, 0 < δ → δ ≤ scale →
      ∃ Cpre : ℝ, 0 ≤ Cpre ∧ ∀ {ι : Type u} (s : Finset ι) (n : ℕ → ℕ)
      (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ) (m : ℕ),
      (∀ i < m, stepThreshold s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ i ≤ dyadicFloor δ
        m i) →
      (∀ y ∈ s, 0 ≤ truth y 0) →
      ∀ ε : ℕ → ℝ, (∀ i < m, 0 ≤ ε i) →
      (∀ i < m, ∀ y ∈ s, δ / 2 ≤ truth y 0 →
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      ∀ εfinal : ℝ, 0 ≤ εfinal →
      (∀ y ∈ s, clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw m y) ≤ εfinal) →
      ∀ y ∈ s, |stateRootError H s K
        (iterate s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ m) ⟨0, truth⟩ y| ≤
        Cpre * ∑ i ∈ range m, dyadicFloor δ m i * ε i + Cfinal * εfinal :=
  ⟨finalConst T R₀ L, h.finalConst_nonneg, fun _ hδ hδs =>
    ⟨preConst L _, h.preConst_nonneg hδ, h.noOverflow_bound hK hs hmargin hδ hδs⟩⟩

/-- Actual first-overflow tail compared with the stationary continuation. Errors start
at the already-added overflow input, not the earlier global prefix. -/
private theorem firstOverflow_bound {scale : ℝ} (hs : 0 < scale)
    (hcapscale : scale ≤ T / 10000) :
    ∀ {ι : Type u} (s : Finset ι) (n : ℕ → ℕ)
      (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ) (δ : ℝ),
      0 < δ → δ ≤ scale → ∀ m j : ℕ, j < m →
      IsFirstOverflow s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ j →
      (∀ y ∈ s, 0 ≤ truth y 0) →
      (∀ y ∈ s, |truth y 1| ≤ scale / 2) →
      (∀ i, j ≤ i → i < m → K ≤ n i) →
      ∀ ε : ℕ → ℝ, (∀ i, j ≤ i → i < m → 0 ≤ ε i) →
      (∀ i, j ≤ i → i < m → ∀ y ∈ s,
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      ∀ y ∈ s, |stateRootError H s K
        (iterate s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ m)
        (stationaryContinuation s n K (dyadicFloor δ m) Δ ⟨0, raw⟩ truth j (m - j)) y| ≤
        tailConst T R₀ L * ∑ i ∈ Ico j m, 28^(m - i) * ε i := by
  set C := tailConst T R₀ L / 4 with hCdef
  have hC : 0 ≤ C := div_nonneg h.tailConst_nonneg (by norm_num)
  have hC4 : tailConst T R₀ L = 4 * C := by rw [hCdef]; ring
  intro ι s n Δ raw truth δ hδ hδs m j hj hover hfirst hsecond hn ε hε herr y hy
  have hbound := h.relative_bound hK hs hcapscale (ι := ι)
  rw [hC4]
  let ρ := dyadicFloor δ m
  let run := iterate s n (fun _ => K) ρ Δ ⟨0, raw⟩
  let raw₀ := uncompressedRow Δ raw (j + 1)
  let loss := fun y ν => (run j).row y ν - uncompressedRow Δ raw j y ν
  let z := (run j).defaultValue
  have hr : 0 < m - j := Nat.sub_pos_of_lt hj
  have hjr : j + (m - j) = m := Nat.add_sub_of_le hj.le
  have hloss (y : ι) (_hy : y ∈ s) (ν : Fin 2) : |loss y ν| ≤ scale / 2 := by
    have hst := abs_stationaryState_row_sub_le_dyadic (s := s) (n := n)
      (K := fun _ => K) (Δ := Δ) (a := ⟨0, raw⟩) (truth := truth)
      hδ.le m j hj.le hover.1 y ν
    rw [stationaryState_row_sub] at hst
    change |loss y ν| ≤ δ / 100 at hst
    linarith
  have hlocalε : ∀ i ≤ m - j, 0 ≤ preloadedError ε j i
    | 0, _ => hε j le_rfl hj
    | i + 1, hi => hε (j + i) (Nat.le_add_right _ _) (by omega)
  have hlocalerr (i : ℕ) (hi : i ≤ m - j) (y : ι) (hy : y ∈ s) :
      clippedError (truth y 0) (truth y 1)
        (uncompressedRow (preloadedIncrement Δ j) raw₀ i y) ≤ preloadedError ε j i := by
    cases i with
    | zero =>
      simpa only [uncompressedRow_zero, preloadedError_zero, raw₀] using herr j le_rfl hj y hy
    | succ i =>
      dsimp only [raw₀]
      rw [uncompressedRow_preloadedIncrement j (Nat.succ_pos i), preloadedError_succ]
      simpa only [Nat.add_assoc] using herr (j + i) (Nat.le_add_right _ _) (by omega) y hy
  have hrow : raw₀ + loss = inputRow s n (fun _ => K) ρ Δ ⟨0, raw⟩ j :=
    funext fun y => funext fun ν => by
      dsimp only [raw₀, loss, run, inputRow, Pi.add_apply]
      rw [uncompressedRow_succ]; ring
  have hactual : iterate s (fun i => n (j + i)) (fun _ => K) (fun i => ρ (j + i))
      (preloadedIncrement Δ j) ⟨z, raw₀ + loss⟩ (m - j) = run m := by
    rw [hrow]
    simpa only [hjr] using iterate_preloadedIncrement (s := s) (n := n) (K := fun _ => K)
      (ρ := ρ) (Δ := Δ) (a := ⟨0, raw⟩) j hr
  have hz : z ≤ scale := (stationaryState_defaultValue_le_dyadic (s := s) (n := n)
    (K := fun _ => K) (Δ := Δ) (a := ⟨0, raw⟩) (truth := truth)
    hδ.le le_rfl (by dsimp; positivity) m j hj.le hover.1).trans hδs
  have hlocal := hactual ▸ hbound s (fun i => n (j + i)) (fun i => ρ (j + i))
    (preloadedIncrement Δ j) truth raw₀ loss z (m - j) hz hr
    (fun i hi => hn (j + i) (Nat.le_add_right _ _) (by omega))
    (fun i _ => by have hd := dyadicFloor_le_scale_div hδ.le m (j + i); dsimp only [ρ]; linarith)
    hfirst hsecond hloss (preloadedError ε j) hlocalε hlocalerr y hy
  have hbudget := hjr ▸ prefixErrorBudget_preloadedError_le j hr
    (fun i hi => hε i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega))
  calc
    _ ≤ C * prefixErrorBudget (preloadedError ε j) (m - j) := hlocal
    _ ≤ C * (4*∑ i ∈ Ico j m, 28^(m - i) * ε i) := mul_le_mul_of_nonneg_left hbudget hC
    _ = _ := by ring

/-- Actual first-overflow truth decomposition with explicit constants. -/
private theorem firstOverflow_truth_bound {scale : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀)
    (hcapscale : scale ≤ T / 10000) {δ : ℝ} (hδ : 0 < δ) (hδs : δ ≤ scale) :
    ∀ {ι : Type u} (s : Finset ι) (n : ℕ → ℕ)
      (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ) (m j : ℕ), j < m →
      IsFirstOverflow s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ j →
      (∀ y ∈ s, 0 ≤ truth y 0) →
      (∀ y ∈ s, |truth y 1| ≤ scale / 2) →
      (∀ i, j ≤ i → i < m → K ≤ n i) →
      ∀ ε : ℕ → ℝ, (∀ i < m, 0 ≤ ε i) →
      (∀ i < j, ∀ y ∈ s, δ / 2 ≤ truth y 0 →
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      (∀ i, j ≤ i → i < m → ∀ y ∈ s,
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      ∀ y ∈ s, |stateRootError H s K
        (iterate s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ m) ⟨0, truth⟩ y| ≤
        preConst L δ * ∑ i ∈ range j, dyadicFloor δ m i * ε i +
          tailConst T R₀ L * ∑ i ∈ Ico j m, 28^(m - i) * ε i := by
  intro ι s n Δ raw truth m j hj hover hfirst hsecond hn ε hε herrpre herrtail y hy
  have htail := h.firstOverflow_bound hK hs hcapscale (ι := ι)
  have hpre := h.stationary_bound hK hs hmargin hδ hδs (ι := ι)
  let a := iterate s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ m
  let b := stationaryState s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ truth j
  let c := stationaryContinuation s n K (dyadicFloor δ m) Δ ⟨0, raw⟩ truth j (m - j)
  have ht := htail s n Δ raw truth δ hδ hδs m j hj hover hfirst hsecond hn ε
    (fun i _ hi => hε i hi) herrtail y hy
  have hp := hpre s n Δ raw truth m j hj.le hover.1 ε (fun i hi => hε i (hi.trans hj)) herrpre y hy
  have href : stateRootError H s K c ⟨0, truth⟩ y =
      stateRootError H s K b ⟨0, truth⟩ y :=
    congrArg (· ^ (4⁻¹ : ℝ) - _) (h.continuation_preserved hK s n Δ raw truth hs hmargin hδ hδs m j
      (m - j) (by omega) hover.1 hfirst hsecond hn y hy)
  calc
    _ ≤ |stateRootError H s K a c y| + |stateRootError H s K c
      ⟨0, truth⟩ y| := abs_sub_le _ _ _
    _ ≤ tailConst T R₀ L * ∑ i ∈ Ico j m, 28 ^ (m - i) * ε i +
        preConst L δ * ∑ i ∈ range j, dyadicFloor δ m i * ε i :=
      add_le_add ht (href.symm ▸ hp)
    _ = _ := add_comm _ _

/-- Actual first-overflow truth decomposition. Ctail is chosen once at fixed signalScale;
only Cpre depends on the subsequently chosen compressionScale. -/
theorem sharp_firstOverflow {scale : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀)
    (hcapscale : scale ≤ T / 10000) :
    ∃ Ctail : ℝ, 0 ≤ Ctail ∧ ∀ δ : ℝ, 0 < δ → δ ≤ scale →
      ∃ Cpre : ℝ, 0 ≤ Cpre ∧ ∀ {ι : Type u} (s : Finset ι) (n : ℕ → ℕ)
      (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ) (m j : ℕ), j < m →
      IsFirstOverflow s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ j →
      (∀ y ∈ s, 0 ≤ truth y 0) →
      (∀ y ∈ s, |truth y 1| ≤ scale / 2) →
      (∀ i, j ≤ i → i < m → K ≤ n i) →
      ∀ ε : ℕ → ℝ, (∀ i < m, 0 ≤ ε i) →
      (∀ i < j, ∀ y ∈ s, δ / 2 ≤ truth y 0 →
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      (∀ i, j ≤ i → i < m → ∀ y ∈ s,
        clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
      ∀ y ∈ s, |stateRootError H s K
        (iterate s n (fun _ => K) (dyadicFloor δ m) Δ ⟨0, raw⟩ m) ⟨0, truth⟩ y| ≤
        Cpre*∑ i ∈ range j, dyadicFloor δ m i * ε i + Ctail*∑ i ∈ Ico j m, 28^(m - i) * ε i :=
  ⟨tailConst T R₀ L, h.tailConst_nonneg, fun _ hδ hδs =>
    ⟨preConst L _, h.preConst_nonneg hδ,
      h.firstOverflow_truth_bound hK hs hmargin hcapscale hδ hδs⟩⟩

omit h in
open Classical in
/-- **Sharp comparison on the complement of false first overflow.** The constants depend on the
thresholds, the cap, the range and the Lipschitz constant of the fourth root, but on no row
function with these parameters, and on no row. -/
theorem sharp_compression {scale : ℝ} (hs : 0 < scale) (hmargin : scale ≤ η₀)
    (hcapscale : scale ≤ T / 10000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ scale →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
        ∀ {ι : Type*} (S : Finset ι) (n : ℕ → ℕ)
        (Δ : ℕ → ι → Fin 2 → ℝ) (raw truth : ι → Fin 2 → ℝ)
        (m : ℕ) (heavy : ℕ → Prop),
        (∀ y ∈ S, 0 ≤ truth y 0) →
        (∀ y ∈ S, |truth y 1| ≤ scale / 2) →
        (∀ i < m, K ≤ n i) → ∀ (ε : ℕ → ℝ),
        (∀ i < m, 0 ≤ ε i) →
        (∀ i < m, ∀ y ∈ S,
          clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw (i + 1) y) ≤ ε i) →
        ∀ εfinal : ℝ, 0 ≤ εfinal →
        (∀ y ∈ S,
          clippedError (truth y 0) (truth y 1) (uncompressedRow Δ raw m y) ≤ εfinal) →
        (¬ ∃ j < m, IsFirstOverflow S n (fun _ => K) (dyadicFloor η m) Δ ⟨0, raw⟩ j ∧ ¬heavy j) →
        ∀ y ∈ S,
        |stateRootError H S K
          (iterate S n (fun _ => K) (dyadicFloor η m) Δ ⟨0, raw⟩ m) ⟨0, truth⟩ y| ≤
          A * (∑ i ∈ range m, dyadicFloor η m i * ε i) +
          C * (if ∀ i < m, stepThreshold S n (fun _ => K) (dyadicFloor η m) Δ ⟨0, raw⟩ i ≤
            dyadicFloor η m i then εfinal else 0) + C * (∑ j ∈ range m,
            if IsFirstOverflow S n (fun _ => K) (dyadicFloor η m) Δ ⟨0, raw⟩ j ∧ heavy j then
              ∑ i ∈ Ico j m, (28 : ℝ) ^ (m - i) * ε i else 0) := by
  classical
  by_cases hex : ∃ H, RowFunction H e g η₀ T R₀ L
  swap
  · exact ⟨0, le_rfl, fun _ _ _ => ⟨0, le_rfl, fun h => (hex ⟨_, h⟩).elim⟩⟩
  obtain ⟨_, h₀⟩ := hex
  have hCf := h₀.finalConst_nonneg
  have hCt := h₀.tailConst_nonneg
  refine ⟨max (finalConst T R₀ L) (tailConst T R₀ L), hCf.trans (le_max_left _ _),
    fun η hη hmargin' => ?_⟩
  have hAt := h₀.preConst_nonneg hη
  refine ⟨preConst L η, hAt, fun {H} h => ?_⟩
  intro ι S n Δ raw truth m heavy hfirst hsecond hcapacity ε hε herr εfinal hεfinal herrfinal
    hfalse y hy
  simpa only [max_self] using le_of_noOverflow_of_firstOverflow S n (fun _ => K)
    (dyadicFloor η m) Δ ⟨0, raw⟩ m heavy ε (fun _ => by positivity) hε hεfinal hAt hCf hCt hfalse
    (fun hnone => h.noOverflow_bound hK hs hmargin hη hmargin' S n Δ raw truth m hnone hfirst ε hε
      (fun i hi z hz _ => herr i hi z hz) εfinal hεfinal herrfinal y hy)
    (fun j hjm hjover => h.firstOverflow_truth_bound hK hs hmargin hcapscale hη hmargin'
      S n Δ raw truth m j hjm hjover hfirst hsecond
      (fun i _ hi => hcapacity i hi) ε hε (fun i hi z hz _ => herr i (hi.trans hjm) z hz)
      (fun i _ hi z hz => herr i hi z hz) y hy)

end RowFunction

end Cslib.RowCompression
