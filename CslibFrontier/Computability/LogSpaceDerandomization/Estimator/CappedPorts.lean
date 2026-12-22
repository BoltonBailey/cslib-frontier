/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineTerms
import Mathlib.Tactic.Linarith

/-!
# Capped ports of narrow rows

The ports of a narrow row can be read backwards: from a target `y`, count the exposed ports that
reach `y`, and drop the whole column if there are more than `K` of them. A port is exposed when
its source lies in the source mask and finite approximations of the clamped first signal and of
the padded rank pass the correction test. The capped view keeps exactly these ports of a port
system. Dropping the other ports loses nothing: a port that fails the correction test carries a
zero entry, and a column with more than `K ≥ incomingCap - 1` exposed ports has a closed incoming
gate, since every exposed port has auxiliary score one.

## Main definitions

* `CorrectionAdmits`: the finite-margin correction test.
* `PortSystem.Exposed`: the source and correction test of a port, on finite approximations.
* `PortSystem.inCount`: the number of exposed ports reaching a target.
* `PortSystem.capPos`: the exposed ports into columns with at most `K` exposed ports.
* `PortSystem.capAt`: a port system with the correction rows of one budget capped.

## Main results

* `rowEst_zero_of_correction_overfull`: an overfull column of a narrow row is zero.
* `PortSystem.inCount_eq_card`: each source has at most one port reaching a target.
* `PortSystem.rowEst_eq_zero_of_capPos_eq_none`: a dropped port of a narrow row is zero.
* `PortSystem.exists_capPos_eq_some`: a nonzero entry of a narrow row keeps its port.
* `PortSystem.sparse_row_capPos`: a narrow row is the sum of its capped ports.
* `PortSystem.coversRowsAt_capAt`: capping the correction rows preserves coverage.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.RowCompression

/-! ### Exposure tests -/

/-- The finite-margin correction test on the approximated first signal and padded rank
[OpenAI2026LogSpace, Section 5.5, Lemma 5.5]: the signal exceeds `3θ / 8` and the rank is below
`θ / 200`. Membership in the source and terminal masks is checked separately. -/
@[expose] def CorrectionAdmits (θ entry rank : ℝ) : Prop :=
  3 * θ / 8 < entry ∧ rank < θ / 200

namespace CorrectionAdmits

variable {θ v r v' r' : ℝ}

/-- Every nonzero narrow row output passes the correction test. -/
theorem of_taskFn_ne_zero {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (p : EstimatorParams) {τ : RowTask P HP} (hτ : τ.detectors.isSome = true)
    {w : ℝ} (h : taskFn p τ v w r ≠ 0)
    (hv : |v - v'| ≤ HP.θ / 10000) (hr : |r - r'| ≤ HP.θ / 10000) :
    CorrectionAdmits HP.θ v' r' := by
  obtain ⟨he, hq⟩ := narrow_taskFn_support p hτ h
  exact ⟨by linarith [(abs_le.mp hv).2, HP.θ_pos], by linarith [(abs_le.mp hr).1, HP.θ_pos]⟩

/-- Every correction precursor port has auxiliary score one. -/
theorem aux_eq_one (hθ : 0 < θ)
    (hv : |v - v'| ≤ θ / 10000) (hr : |r - r'| ≤ θ / 10000)
    (h : CorrectionAdmits θ v' r') : polynomialAuxCutoff4 θ v r = 1 := by
  obtain ⟨he, hq⟩ := h
  exact polynomialAuxCutoff4_eq_one hθ
    (by linarith [(abs_le.mp hv).1]) (by linarith [(abs_le.mp hr).2])

end CorrectionAdmits

/-! ### Overfull columns -/

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ}

/-- The auxiliary table can be read from clamped rows at the same scale as the other row
functions. Its output ignores the second signal, so clamping that signal is harmless. -/
theorem taskAuxClamped_eq (p : EstimatorParams) (M b : ℕ) (τ : RowTask P HP)
    (hb : HP.θ + 2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped) :
    taskTable p B E M τ (fun v _ r => polynomialAuxCutoff4 HP.θ v r) =
      taskClamped p B E M b τ (fun v _ r => polynomialAuxCutoff4 HP.θ v r) := by
  obtain ⟨_, hF⟩ := exists_aux_rowFunction HP
  funext σ x y
  exact taskTable_eq_taskClamped hF le_rfl (fun _ _ _ _ _ => rfl) hb hζ0 hζ1 hE τ σ x y

open Classical in
/-- **An overfull column of a narrow row is zero**: at least `incomingCap` precursors, sources
whose approximations pass the correction test, close the incoming gate, since each of them has
auxiliary score one. -/
theorem rowEst_zero_of_correction_overfull (p : EstimatorParams) (M b : ℕ) (τ : RowTask P HP)
    (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (σ : Environment P 3) (y : ZMod P) (entry rank : ZMod P → ℝ) :
    let a (x : ZMod P) := taskClampedState p B E M b τ σ x
    let terminals : Finset (ZMod P) := {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z}
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P HP) σ x}
    let precursor := sources.filter fun x =>
      CorrectionAdmits HP.θ (entry x) (rank x)
    (∀ x ∈ precursor, |(a x).row y 0 - entry x| ≤ HP.θ / 10000) →
    (∀ x ∈ precursor,
      |firstRank terminals HP.K (a x).defaultValue (a x).row - rank x| ≤ HP.θ / 10000) →
    HP.incomingCap ≤ precursor.card → ∀ x, rowEst p B E M τ σ x y = 0 := by
  intro a terminals sources precursor he hr hcard x
  have hgate : taskGate p B E M τ σ y = 0 := by
    rw [taskGate, taskAuxClamped_eq p M b τ hb hζ0 hζ1 hE]
    refine columnGate_eq_zero_of_card_le HP.incomingCap_pos
      (fun r hr => HP.incomingCutoff_zero (HP.τ₁_le_one.trans hr)) σ y hcard ?_ ?_
    · intro z hz
      exact (mem_filter.mp (mem_filter.mp hz).1).2
    · intro z hz
      have h := (mem_filter.mp hz).2
      exact (CorrectionAdmits.aux_eq_one HP.θ_pos (he z hz) (hr z hz) h).ge
  simp [rowEst, hτ, hgate]

/-! ### Capped ports -/

namespace PortSystem

variable (Q : PortSystem P B N) (τ : RowTask P HP) (m : ℕ) (σ : Environment P 3)
  (entry : ZMod P → ZMod P → ℝ) (rank : ZMod P → ℝ)

/-- A port from `x` to `y` is exposed when `x` is in the source mask and the approximations
`entry x y` of the clamped first signal and `rank x` of the padded rank pass the correction
test. -/
@[expose] def Exposed (x y : ZMod P) : Prop :=
  τ.frame.X (copyBase P HP) σ x ∧ CorrectionAdmits HP.θ (entry x y) (rank x)

open Classical in
/-- The number of exposed ports `(x, p)` reaching `y`. -/
@[expose] noncomputable def inCount (y : ZMod P) : ℕ :=
  #{c : ZMod P × Fin N | Q.pos τ m σ c.1 c.2 = some y ∧ Exposed τ σ entry rank c.1 y}

open Classical in
/-- The exposed ports into columns with at most `K` exposed ports. -/
@[expose] noncomputable def capPos (K : ℕ) (x : ZMod P) (p : Fin N) : Option (ZMod P) :=
  (Q.pos τ m σ x p).filter fun y =>
    decide (Exposed τ σ entry rank x y ∧ Q.inCount τ m σ entry rank y ≤ K)

variable {Q τ m σ entry rank}

theorem capPos_eq_some_iff {K : ℕ} {x : ZMod P} {p : Fin N} {y : ZMod P} :
    Q.capPos τ m σ entry rank K x p = some y ↔
      Q.pos τ m σ x p = some y ∧ Exposed τ σ entry rank x y ∧
        Q.inCount τ m σ entry rank y ≤ K := by
  classical
  simp [capPos, Option.filter_eq_some_iff]

/-- Different capped ports of a source have different positions. -/
theorem capPos_inj {K : ℕ} {x : ZMod P} {p p' : Fin N} {y : ZMod P}
    (h : Q.capPos τ m σ entry rank K x p = some y)
    (h' : Q.capPos τ m σ entry rank K x p' = some y) : p = p' :=
  Q.pos_inj τ m σ x p p' y (capPos_eq_some_iff.mp h).1 (capPos_eq_some_iff.mp h').1

open Classical in
/-- Each source has at most one port reaching `y`, so `inCount` counts exposed sources. -/
theorem inCount_eq_card (y : ZMod P) :
    Q.inCount τ m σ entry rank y =
      #{x | (∃ p, Q.pos τ m σ x p = some y) ∧ Exposed τ σ entry rank x y} := by
  unfold inCount
  rw [← card_image_of_injOn (f := Prod.fst)]
  · congr 1
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists, exists_and_right,
      exists_eq_right]
  · rintro ⟨x, p⟩ hc ⟨x', p'⟩ hc' (rfl : x = x')
    have h := (mem_filter.mp (mem_coe.mp hc)).2.1
    have h' := (mem_filter.mp (mem_coe.mp hc')).2.1
    rw [Q.pos_inj τ m σ x p p' y h h']

open Classical in
/-- **A dropped port of a narrow row is zero.** The approximations are of the first signal and
padded rank of the clamped state, within `θ / 10000` at every source.
A port failing the source or correction test has a zero entry. A column with more than
`K ≥ incomingCap - 1` exposed ports has a closed incoming gate, because exposed ports have auxiliary
score one. -/
theorem rowEst_eq_zero_of_capPos_eq_none (p : EstimatorParams) (b : ℕ)
    (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped) {x y : ZMod P}
    (htable : taskTable p B E m τ (taskFn p τ) σ x y =
      taskClamped p B E m b τ (taskFn p τ) σ x y)
    (he : ∀ z, τ.frame.X (copyBase P HP) σ z →
      |(taskClampedState p B E m b τ σ z).row y 0 - entry z y| ≤ HP.θ / 10000)
    (hr : ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B E m b τ σ x).defaultValue
          (taskClampedState p B E m b τ σ x).row - rank x| ≤ HP.θ / 10000)
    {K : ℕ} (hK : HP.incomingCap ≤ K + 1) {q : Fin N}
    (hpos : Q.pos τ m σ x q = some y) (hcap : Q.capPos τ m σ entry rank K x q = none) :
    rowEst p B E m τ σ x y = 0 := by
  have hdrop : ¬(Exposed τ σ entry rank x y ∧ Q.inCount τ m σ entry rank y ≤ K) := fun h =>
    absurd (capPos_eq_some_iff.mpr ⟨hpos, h⟩) (by simp [hcap])
  by_cases hexp : Exposed τ σ entry rank x y
  · -- More than `K` exposed sources close the incoming gate.
    have hover : K < Q.inCount τ m σ entry rank y := lt_of_not_ge fun h => hdrop ⟨hexp, h⟩
    have hcard : HP.incomingCap ≤ (({z | τ.frame.X (copyBase P HP) σ z} : Finset (ZMod P)).filter
        fun z => CorrectionAdmits HP.θ (entry z y) (rank z)).card := by
      refine hK.trans (hover.trans_le ?_)
      rw [inCount_eq_card]
      refine card_le_card fun z hz => ?_
      obtain ⟨-, -, hzX, hzA⟩ := mem_filter.mp hz
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hzX, hzA⟩
    exact rowEst_zero_of_correction_overfull p m b τ hτ hb hζ.le hζ1 hE σ y
      (fun z => entry z y) rank (fun z hz => he z (mem_filter.mp (mem_filter.mp hz).1).2)
      (fun z hz => hr z (mem_filter.mp (mem_filter.mp hz).1).2) hcard x
  · by_cases hx : τ.frame.X (copyBase P HP) σ x
    · -- A nonzero narrow entry passes the correction test.
      by_contra hne
      have hpre : preTable p B E m τ σ x y ≠ 0 := fun h0 => hne (by simp [rowEst, h0])
      have htab : taskTable p B E m τ (taskFn p τ) σ x y ≠ 0 := fun h0 =>
        hpre (by rw [preTable_eq, h0, ite_self])
      rw [htable] at htab
      exact hexp ⟨hx, CorrectionAdmits.of_taskFn_ne_zero p hτ htab (he x hx) (hr x hx)⟩
    · exact rowEst_zero_off_source hζ τ σ x y hx

open Classical in
/-- **A nonzero entry of a narrow row keeps its port** in the capped view, under the hypotheses
of `rowEst_eq_zero_of_capPos_eq_none` and if the port system covers the row's budget. -/
theorem exists_capPos_eq_some (p : EstimatorParams) {e₀ : ZMod P → ℝ}
    {Q : PortSystem P B N} (b : ℕ) (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (estimates p B e₀ m).Shaped) {x y : ZMod P}
    (htable : taskTable p B (estimates p B e₀) m τ (taskFn p τ) σ x y =
      taskClamped p B (estimates p B e₀) m b τ (taskFn p τ) σ x y)
    (he : ∀ z, τ.frame.X (copyBase P HP) σ z →
      |(taskClampedState p B (estimates p B e₀) m b τ σ z).row y 0 - entry z y| ≤
        HP.θ / 10000)
    (hr : ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B (estimates p B e₀) m b τ σ x).defaultValue
          (taskClampedState p B (estimates p B e₀) m b τ σ x).row - rank x| ≤ HP.θ / 10000)
    {K : ℕ} (hK : HP.incomingCap ≤ K + 1) (hcover : Q.CoversRowsAt (estimates p B e₀) m)
    (hy : (estimates p B e₀ m).row τ σ x y ≠ 0) :
    ∃ q, Q.capPos τ m σ entry rank K x q = some y := by
  obtain ⟨q, hq⟩ := hcover τ σ x y hy
  refine ⟨q, ?_⟩
  cases hcap : Q.capPos τ m σ entry rank K x q with
  | none =>
    rw [estimates_row_eq] at hy
    exact absurd (rowEst_eq_zero_of_capPos_eq_none p b hτ hb hζ hζ1 hE htable he hr hK hq hcap)
      hy
  | some y' => rw [← Option.some.inj ((capPos_eq_some_iff.mp hcap).1.symm.trans hq)]

open Classical in
/-- **A narrow row of the estimates is the sum of its capped ports**, under the hypotheses of
`rowEst_eq_zero_of_capPos_eq_none` and if the port system covers the row's budget. -/
theorem sparse_row_capPos (p : EstimatorParams) {e₀ : ZMod P → ℝ}
    {Q : PortSystem P B N} (b : ℕ) (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (estimates p B e₀ m).Shaped) (x : ZMod P)
    (htable : ∀ y, taskTable p B (estimates p B e₀) m τ (taskFn p τ) σ x y =
      taskClamped p B (estimates p B e₀) m b τ (taskFn p τ) σ x y)
    (he : ∀ z, τ.frame.X (copyBase P HP) σ z → ∀ y,
      |(taskClampedState p B (estimates p B e₀) m b τ σ z).row y 0 - entry z y| ≤
        HP.θ / 10000)
    (hr : ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B (estimates p B e₀) m b τ σ x).defaultValue
          (taskClampedState p B (estimates p B e₀) m b τ σ x).row - rank x| ≤ HP.θ / 10000)
    {K : ℕ} (hK : HP.incomingCap ≤ K + 1) (hcover : Q.CoversRowsAt (estimates p B e₀) m) :
    SparseSum (Q.capPos τ m σ entry rank K x) (Q.val (estimates p B e₀) τ m σ x)
      ((estimates p B e₀ m).row τ σ x) := by
  have hzero {q : Fin N} {y : ZMod P} (hpos : Q.pos τ m σ x q = some y)
      (hcap : Q.capPos τ m σ entry rank K x q = none) : (estimates p B e₀ m).row τ σ x y = 0 := by
    rw [estimates_row_eq]
    exact rowEst_eq_zero_of_capPos_eq_none p b hτ hb hζ hζ1 hE (htable y)
      (fun z hz => he z hz y) hr hK hpos hcap
  have hval : (fun q => (Q.capPos τ m σ entry rank K x q).elim 0
      ((estimates p B e₀ m).row τ σ x)) = Q.val (estimates p B e₀) τ m σ x := by
    funext q
    unfold val
    cases hcap : Q.capPos τ m σ entry rank K x q with
    | some y => rw [(capPos_eq_some_iff.mp hcap).1]
    | none =>
      cases hpos : Q.pos τ m σ x q with
      | none => rfl
      | some y => exact (hzero hpos hcap).symm
  rw [← hval]
  exact SparseSum.of_ports (fun q q' y h h' => capPos_inj h h')
    fun y hy => exists_capPos_eq_some p b hτ hb hζ hζ1 hE (htable y) (fun z hz => he z hz y) hr hK
      hcover hy

open Classical in
/-- The port system `Q` with the rows of correction kind at budget `M` replaced by their capped
ports, with column cap `K` and the approximations `entry τ σ` and `rank τ σ` of each row. -/
@[expose] noncomputable def capAt (Q : PortSystem P B N) (M K : ℕ)
    (entry : RowTask P HP → Environment P 3 → ZMod P → ZMod P → ℝ)
    (rank : RowTask P HP → Environment P 3 → ZMod P → ℝ) : PortSystem P B N :=
  { Q with
    pos := fun τ m σ =>
      if m = M ∧ τ.kind.isCorrection = true then Q.capPos τ M σ (entry τ σ) (rank τ σ) K
      else Q.pos τ m σ
    pos_inj := by
      intro τ m σ x q q' y h h'
      split_ifs at h h' with hc
      · exact capPos_inj h h'
      · exact Q.pos_inj τ m σ x q q' y h h' }

open Classical in
/-- **Capping the correction rows of a budget preserves coverage**, under the hypotheses of
`rowEst_eq_zero_of_capPos_eq_none` at every correction row of that budget. -/
theorem coversRowsAt_capAt (p : EstimatorParams) {e₀ : ZMod P → ℝ}
    {Q : PortSystem P B N} {M K : ℕ}
    {entry : RowTask P HP → Environment P 3 → ZMod P → ZMod P → ℝ}
    {rank : RowTask P HP → Environment P 3 → ZMod P → ℝ} (b : ℕ)
    (hb : HP.θ + 2 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (htable : ∀ τ σ, τ.kind.isCorrection = true → ∀ x y,
      taskTable p B (estimates p B e₀) M τ (taskFn p τ) σ x y =
        taskClamped p B (estimates p B e₀) M b τ (taskFn p τ) σ x y)
    (he : ∀ τ σ, τ.kind.isCorrection = true → ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ y,
      |(taskClampedState p B (estimates p B e₀) M b τ σ x).row y 0 - entry τ σ x y| ≤
        HP.θ / 10000)
    (hr : ∀ τ σ, τ.kind.isCorrection = true → ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B (estimates p B e₀) M b τ σ x).defaultValue
          (taskClampedState p B (estimates p B e₀) M b τ σ x).row - rank τ σ x| ≤
        HP.θ / 10000)
    (hK : HP.incomingCap ≤ K + 1) {m : ℕ} (hcover : Q.CoversRowsAt (estimates p B e₀) m) :
    (Q.capAt M K entry rank).CoversRowsAt (estimates p B e₀) m := by
  intro τ σ x y hy
  by_cases hc : m = M ∧ τ.kind.isCorrection = true
  · obtain ⟨rfl, hc⟩ := hc
    have hτ : τ.detectors.isSome = true := (RowTask.detectors_isSome τ).trans hc
    obtain ⟨q, hq⟩ := exists_capPos_eq_some p b hτ hb hζ hζ1 hE (htable τ σ hc x y)
      (fun z hz => he τ σ hc z hz y) (hr τ σ hc) hK hcover hy
    exact ⟨q, by simp only [capAt, hc, and_self, ↓reduceIte, hq]⟩
  · obtain ⟨q, hq⟩ := hcover τ σ x y hy
    exact ⟨q, by simp only [capAt, hc, ↓reduceIte, hq]⟩

end PortSystem

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
