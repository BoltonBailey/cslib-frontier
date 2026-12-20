/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound.FreeGeometry
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Parametric `AC⁰` Lower Bound for the Goldreich–Tal Trilinear Function

This module proves the finite parametric lower bound of [Li and Zhong][LiZhong2026] (following
[Chukhin et al.][Chukhin2026]): under explicit inequalities coupling circuit depth `d ≥ 3`,
switching parameter `s`, CNF width `b`, Stage-2 survival probability `p`, difference-multiplicity
threshold `D₀`, and moment order `t`, any unbounded fan-in Boolean circuit of AND/OR-depth at
most `d` computing `goldreichTal n` must satisfy `2 ^ s < 4 * C.size`.

The proof combines:
1. **Lifting and projecting** partial assignments and CNFs between the `(x, y)` coordinates
   `Fin (2 * (n / 4))` and the full input `Fin n` (`liftPA`, `projPA`, `projCNF`).
2. **Correlation extension to `cnfMass`**: averaging over support coordinates via a free-coordinate
   swap involution extends simultaneous correlation bounds on restricted width-`b` CNFs to all
   real functions weighted by `cnfMass b`.
3. **Top-gate stripping and monochromatic covers**: stripping leading negations from the output
   gate yields a cover of a `≥ 1 / 4`-dense target set of `goldreichTal` by depth-`(d - 1)` wires.
4. **Four-event probabilistic method**: under uniform `z`, uniform Stage-1 restriction `ρ₁`, and
   independent Stage-2 restriction `ρ₂ ~ R_p`, avoiding Stage-1 switching failure (`≤ 1 / 4`),
   bad free geometry (`≤ 1 / 100`), bad `z` correlation (`≤ 1 / 100`), and excessive total CNF
   mass (`≤ 1 / 100`) contradicts the monochromatic cover lower bound.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.stage1FreeCount`: surviving free coordinates
  `(2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3)` after `d - 3` switching stages.
* `Cslib.Circuits.Boolean.AC0ShortPointList.stage2ExpectedFree`: expected surviving free count
  `p * stage1FreeCount n d s`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.stage2TargetFree`: floor `⌊stage2ExpectedFree / 4⌋₊`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.pointListBound`: short point-list size upper bound
  `2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.LowerBoundParams`: `Prop`-valued structure bundling
  the finite parameter inequalities for `size_ge_of_computes_goldreichTal_params`.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.size_ge_of_computes_goldreichTal_params`:
  finite parametric size lower bound `2 ^ s < 4 * C.size` for any AND/OR-depth-`d` circuit
  computing `goldreichTal n`.

## Implementation notes

* The finite parameter inequalities are bundled in the `Prop`-valued structure `LowerBoundParams`
  using the reducible abbreviations `stage1FreeCount`, `stage2ExpectedFree`, `stage2TargetFree`,
  and `pointListBound`, keeping both the probabilistic-method proof here and its asymptotic
  instantiation in `LowerBound.lean` free of repeated inline arithmetic expressions.
* The free-coordinate swap averaging identity is isolated inside `abs_trilinearCorr_le_cnfMass_mul`
  so the correlation transfer reduces to a direct triangle-inequality calculation.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

/-! ### Finite parametric regime -/

/-- Surviving free coordinates after `d - 3` stages of Håstad's switching lemma on the
`2 * (n / 4)` `(x, y)`-coordinates. -/
abbrev stage1FreeCount (n d s : ℕ) : ℕ :=
  (2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3)

/-- Expected number of surviving free coordinates `p * N` after both restriction stages. -/
noncomputable abbrev stage2ExpectedFree (n d s : ℕ) (p : ℝ) : ℝ :=
  p * (stage1FreeCount n d s : ℝ)

/-- Target free-coordinate lower bound `⌊p * N / 4⌋₊` passed to the trilinear correlation bound. -/
noncomputable abbrev stage2TargetFree (n d s : ℕ) (p : ℝ) : ℕ :=
  ⌊stage2ExpectedFree n d s p / 4⌋₊

/-- Upper bound `2 ^ (1000 * b) * (b * (⌊log₂(2 * mMax + 1)⌋ + 1) + 1)` on the point-list size
from `exists_pointList_partition` at parameter `C = 1000`. -/
abbrev pointListBound (b mMax : ℕ) : ℕ :=
  2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)

/-- Admissible finite parameter regime for the depth-`d` `AC⁰` lower bound against
`goldreichTal n` ([Li and Zhong][LiZhong2026]). -/
structure LowerBoundParams (n d s b D₀ t : ℕ) (p : ℝ) : Prop where
  /-- Constant circuit depth `d ≥ 3`. -/
  depth_ge : 3 ≤ d
  /-- Nonempty `(x, y)` block size `a = n / 4 ≥ 1`. -/
  block_pos : 1 ≤ n / 4
  /-- Switching shallowness parameter `s ≥ 2`. -/
  shallow_ge : 2 ≤ s
  /-- Target CNF width `b ≥ 1`. -/
  width_pos : 1 ≤ b
  /-- Target CNF width does not exceed the Stage-1 width `s`. -/
  width_le : b ≤ s
  /-- Difference-multiplicity threshold `D₀ ≥ 1`. -/
  diffMult_pos : 1 ≤ D₀
  /-- Stage-1 switching condition ensuring `s` free coordinates remain after `d - 3` rounds. -/
  stage1_cond : s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17
  /-- Positive Stage-2 survival probability `p > 0`. -/
  prob_pos : 0 < p
  /-- Stage-2 survival probability satisfies Chukhin's mass-transfer threshold
  `p ≤ b / (64 * s)`. -/
  prob_le : p ≤ (b : ℝ) / (64 * (s : ℝ))
  /-- Expected surviving free coordinates `m = p * N` satisfy `m ≥ 20000`. -/
  expectedFree_ge : 20000 ≤ stage2ExpectedFree n d s p
  /-- Second-moment shift bound `3 * m² ≤ 2 * a * D₀` controlling difference multiplicity. -/
  diffMult_sq : 3 * (stage2ExpectedFree n d s p) ^ 2 ≤ 2 * ((n / 4 : ℕ) : ℝ) * (D₀ : ℝ)
  /-- Union-bound slack `400 * a ≤ 2 ^ D₀` across all positive shifts `Δ < a`. -/
  diffMult_pow : 400 * (n / 4) ≤ 2 ^ D₀
  /-- Moment order satisfies `4 * t ≤ r`. -/
  four_mul_moment_le : 4 * t ≤ stage2TargetFree n d s p
  /-- Moment order and difference multiplicity satisfy `t * (2 * D₀) ≤ r`. -/
  moment_mul_diffMult_le : t * (2 * D₀) ≤ stage2TargetFree n d s p
  /-- Simultaneous bad-`z` union-bound tail is at most `1 / 100`. -/
  badZ_tail :
    (2 : ℝ) ^ (6 * stage2TargetFree n d s p *
        pointListBound b (6 * stage2TargetFree n d s p)) *
      ((t : ℝ) + 1) *
      (2 : ℝ) ^ (-((t : ℝ) * (stage2TargetFree n d s p : ℝ)) / 8) ≤ 1 / 100
  /-- Final monochromatic-cover contradiction tail `101 * (n + 2 ^ s) * 2 ^ (-r / 30) < 1 / 4`. -/
  contra_tail :
    101 * ((n : ℝ) + (2 : ℝ) ^ s) *
      (2 : ℝ) ^ (-((stage2TargetFree n d s p : ℝ) / 30)) < 1 / 4

/-! ### Lifting, merging, and projecting partial assignments and CNFs -/

section LiftProj

variable (n : ℕ)

/-- Lift a partial assignment `ρ` on the `(x, y)` coordinates `Fin (2 * (n / 4))` to `Fin n` by
fixing the `z` coordinates `[2a, 4a)` to `z` and any trailing coordinates `[4a, n)` to `false`. -/
private def liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) : PartialAssignment (Fin n) :=
  fun k =>
    if h1 : k.val < 2 * (n / 4) then ρ ⟨k.val, h1⟩
    else if h2 : k.val < 4 * (n / 4) then some (z ⟨k.val - 2 * (n / 4), by omega⟩)
    else some false

/-- Restrict a partial assignment on `Fin n` to the first `2 * (n / 4)` coordinates. -/
private def projPA (θ : PartialAssignment (Fin n)) :
    PartialAssignment (Fin (2 * (n / 4))) :=
  fun i => θ ⟨i.val, by omega⟩

/-- Embed `w : BitString (2 * (n / 4))` into `BitString n`, padding coordinates `≥ 2 * (n / 4)`
with `false`. -/
private def liftBit (w : BitString (2 * (n / 4))) : BitString n :=
  fun k => if h : k.val < 2 * (n / 4) then w ⟨k.val, h⟩ else false

/-- Partial assignment on `Fin n` leaving `[0, 2 * (n / 4))` free and fixing `[2 * (n / 4), n)`
to `false`. -/
private def projMask : PartialAssignment (Fin n) :=
  fun k => if k.val < 2 * (n / 4) then none else some false

/-- Project a CNF on `Fin n` to `Fin (2 * (n / 4))` by substituting `false` for all variables
with index `≥ 2 * (n / 4)`. -/
private def projCNF (H : CNF (Fin n)) : CNF (Fin (2 * (n / 4))) :=
  (H.restrictBy (projMask n)).map fun c => c.filterMap fun l =>
    if h : l.1.val < 2 * (n / 4) then some (⟨l.1.val, h⟩, l.2) else none

private theorem card_filter_extensions_liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) (ℓ' : ℕ)
    (P : PartialAssignment (Fin n) → Prop) [DecidablePred P] :
    #{ρ' ∈ ρ.extensions ℓ' | P (liftPA n z ρ')} =
      #{θ ∈ (liftPA n z ρ).extensions ℓ' | P θ} := by
  have hfree (ρ' : PartialAssignment (Fin (2 * (n / 4)))) : #(liftPA n z ρ').free = #ρ'.free :=
    (card_nbij (fun i : Fin (2 * (n / 4)) => (⟨i.val, by omega⟩ : Fin n))
      (fun i hi => by
        simp only [mem_coe, PartialAssignment.mem_free, liftPA, dite_eq_left i.isLt] at hi ⊢
        exact hi)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun k hk => by
        simp only [mem_coe, PartialAssignment.mem_free, liftPA] at hk
        split_ifs at hk with h1
        exact ⟨⟨k.val, h1⟩, mem_coe.2 (PartialAssignment.mem_free.2 hk), rfl⟩)).symm
  have hlift {θ : PartialAssignment (Fin n)} (h : θ.Extends (liftPA n z ρ)) :
      liftPA n z (projPA n θ) = θ := funext fun k => by
    simp only [liftPA, projPA]
    split_ifs with h1 h2
    · rfl
    · exact (h k _ (by simp only [liftPA, dite_eq_right h1, dite_eq_left h2])).symm
    · exact (h k _ (by simp only [liftPA, dite_eq_right h1, dite_eq_right h2])).symm
  refine card_nbij' (liftPA n z) (projPA n) (fun ρ' hρ' => ?_) (fun θ hθ => ?_)
    (fun ρ' _ => funext fun i => by simp only [projPA, liftPA, dite_eq_left i.isLt])
    (fun θ hθ => hlift (PartialAssignment.mem_extensions.1 (mem_filter.1 hθ).1).1)
  · obtain ⟨⟨hext, hfc⟩, hP⟩ := by
      simpa [PartialAssignment.mem_extensions] using hρ'
    refine mem_filter.2 ⟨PartialAssignment.mem_extensions.2 ⟨fun k b hk => ?_,
      (hfree ρ').trans hfc⟩, hP⟩
    simp only [liftPA] at hk ⊢
    split_ifs at hk ⊢ with h1
    · exact hext ⟨k.val, h1⟩ b hk
    · exact hk
    · exact hk
  · obtain ⟨⟨hext, hfc⟩, hP⟩ := by
      simpa [PartialAssignment.mem_extensions] using hθ
    have hl := hlift hext
    refine mem_filter.2 ⟨PartialAssignment.mem_extensions.2
      ⟨fun i b hi =>
        hext ⟨i.val, by omega⟩ b (by simpa only [liftPA, dite_eq_left i.isLt] using hi),
        by rw [← hfree (projPA n θ), hl, hfc]⟩, hl.symm ▸ hP⟩

private theorem fill_liftPA_mergePA (z : BitString (2 * (n / 4)))
    (ρ₁ ρ₂ : PartialAssignment (Fin (2 * (n / 4)))) (w : BitString (2 * (n / 4))) :
    (liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w) =
      (liftPA n z ρ₁).fill (liftBit n (ρ₂.fill w)) := funext fun k => by
  simp only [PartialAssignment.fill, liftPA, mergePA, liftBit]
  split_ifs with h1
  · cases ρ₁ ⟨k.val, h1⟩ <;> rfl
  · rfl
  · rfl

private theorem goldreichTal_fill_liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) (w : BitString (2 * (n / 4))) :
    goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) =
      decide (trilinearSum (n / 4)
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨n / 4 + j.val, by omega⟩) z = 1) := by
  unfold goldreichTal trilinearSum
  congr 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hz : (liftPA n z ρ).fill (liftBit n w) ⟨2 * (n / 4) + (i.val + j.val), by omega⟩ =
      z ⟨i.val + j.val, by omega⟩ := by
    simp only [PartialAssignment.fill, liftPA,
      dite_eq_right (by omega : ¬ 2 * (n / 4) + (i.val + j.val) < 2 * (n / 4)),
      dite_eq_left (by omega : 2 * (n / 4) + (i.val + j.val) < 4 * (n / 4)), Option.getD_some]
    exact congrArg z (Fin.ext (Nat.add_sub_cancel_left _ _))
  dsimp only
  simp only [hz]
  simp only [PartialAssignment.fill, liftPA, liftBit,
    dite_eq_left (by omega : i.val < 2 * (n / 4)),
    dite_eq_left (by omega : n / 4 + j.val < 2 * (n / 4))]
  rfl

private theorem eval_projCNF (H : CNF (Fin n)) (w : BitString (2 * (n / 4))) :
    (projCNF n H).eval w = H.eval (liftBit n w) := by
  have hfill : (projMask n).fill (liftBit n w) = liftBit n w := funext fun k => by
    simp only [PartialAssignment.fill, projMask, liftBit]
    split_ifs <;> rfl
  rw [← hfill, ← CNF.eval_restrictBy_fill, Bool.eq_iff_iff, projCNF, CNF.eval_map_eq_true_iff,
    CNF.eval_eq_true_iff]
  refine forall₂_congr fun c hc => ?_
  simp only [Clause.eval_eq_true_iff, List.mem_filterMap]
  refine ⟨fun ⟨_, ⟨l, hlc, hmap⟩, hev⟩ => ?_, fun ⟨l, hlc, hev⟩ => ?_⟩
  · split_ifs at hmap with hlt
    cases hmap
    exact ⟨l, hlc, by simpa only [liftBit, dite_eq_left hlt] using hev⟩
  · have hlt : l.1.val < 2 * (n / 4) := by
      have hnone := CNF.eq_none_of_mem_restrictBy hc hlc
      by_contra hge
      simp [projMask, hge] at hnone
    exact ⟨(⟨l.1.val, hlt⟩, l.2), ⟨l, hlc, by simp [hlt]⟩,
      by simpa only [liftBit, dite_eq_left hlt] using hev⟩

end LiftProj

/-! ### Extending simultaneous CNF correlation from restricted CNFs to all CNFs and `cnfMass` -/

section Correlation

private theorem abs_trilinearCorr_le_cnfMass_mul {a b : ℕ} {ρ : PartialAssignment (Fin (2 * a))}
    {z : BitString (2 * a)} (hb : 1 ≤ b) {δ : ℝ}
    (hδ : ∀ J : CNF (Fin (2 * a)), (∀ c ∈ J, c.length ≤ b) →
      |trilinearCorr ρ z (cnfInd (J.restrictBy ρ))| ≤ δ)
    (f : BitString (2 * a) → ℝ) :
    |trilinearCorr ρ z f| ≤ (cnfMass b f).toReal * δ := by
  let S := ρ.free
  let g0 (w : BitString (2 * a)) : ℝ :=
    signVal (bitEquiv (trilinearSum a
      (fun i => ρ.fill w ⟨i.val, by omega⟩) (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z))
  have hfill (w u : BitString (2 * a)) : ρ.fill (S.piecewise w u) = ρ.fill w := funext fun i => by
    cases hρ : ρ i with
    | none => simp [PartialAssignment.fill, hρ, S, PartialAssignment.mem_free.2 hρ]
    | some _ => simp [PartialAssignment.fill, hρ]
  let swap : BitString (2 * a) × BitString (2 * a) ≃ BitString (2 * a) × BitString (2 * a) :=
    Function.Involutive.toPerm (fun p => (S.piecewise p.1 p.2, S.piecewise p.2 p.1)) fun p =>
      Prod.ext (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
        (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
  have heq (h : BitString (2 * a) → ℝ) :
      trilinearCorr ρ z h = ∑ w, (g0 w / (2 : ℝ) ^ (2 * a)) * h w := by
    sum_ring [trilinearCorr, g0]
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans (hδ [] fun _ hc => by simp at hc)
  have hbound := abs_sum_mul_le_cnfMass_mul hb (fun w => g0 w / (2 : ℝ) ^ (2 * a)) f fun J hJ => by
    rw [← heq (cnfInd J)]
    have heval (u w : BitString (2 * a)) :
        ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ).eval w =
          J.eval (S.piecewise w u) := by
      rw [CNF.eval_restrictBy_fill, CNF.eval_restrictBy_fill]
      congr 1
      funext i
      by_cases hi : i ∈ S
      · simp [PartialAssignment.fill, PartialAssignment.outside, hi,
          PartialAssignment.mem_free.1 hi]
      · simp [PartialAssignment.fill, PartialAssignment.outside, hi]
    have hZ : (2 : ℝ) ^ (2 * a) * trilinearCorr ρ z (cnfInd J) =
        ∑ u, trilinearCorr ρ z
          (cnfInd ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ)) := by
      simp only [trilinearCorr, ← Finset.sum_div, mul_div_assoc']
      congr 1
      calc (2 : ℝ) ^ (2 * a) * ∑ w, g0 w * cnfInd J w
          = ∑ p : BitString (2 * a) × BitString (2 * a), g0 p.1 * cnfInd J p.1 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            dsimp only
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = ∑ p : BitString (2 * a) × BitString (2 * a), g0 p.1 * cnfInd J (S.piecewise p.1 p.2) :=
            (Fintype.sum_equiv swap _ _ fun p => by
              change g0 p.1 * cnfInd J (S.piecewise p.1 p.2) =
                g0 (S.piecewise p.1 p.2) * cnfInd J (S.piecewise p.1 p.2)
              simp only [g0, hfill]).symm
        _ = ∑ u, ∑ w,
            g0 w * cnfInd ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ) w := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [cnfInd, heval]
    have hmul : (2 : ℝ) ^ (2 * a) * |trilinearCorr ρ z (cnfInd J)| ≤ (2 : ℝ) ^ (2 * a) * δ := by
      rw [show (2 : ℝ) ^ (2 * a) * |trilinearCorr ρ z (cnfInd J)| =
            |(2 : ℝ) ^ (2 * a) * trilinearCorr ρ z (cnfInd J)| by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * a))], hZ]
      refine (abs_sum_le_sum_abs _ _).trans <|
        (sum_le_sum fun _ _ => hδ _ (CNF.length_le_of_mem_restrictBy hJ)).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_mul_le_mul_left hmul (by positivity)
  rw [heq f]
  have hfin : cnfMass b f ≠ ⊤ := cnfMass_ne_top hb f
  ennreal_to_real using hbound

end Correlation

/-! ### Top-gate stripping and monochromatic cover lower bound -/

section TopGateAndCover

/-- Monochromatic cover lower bound: if a target value `bTarget` of `T_a(·, z)|_ρ` is covered by
monochromatic pieces `(evalU u w = trig u)` computed by `H_u` up to polarity `pol_u`, then
`1 / 4 ≤ (#U + ∑ u ∈ U, (cnfMass b (cnfInd (H_u u))).toReal) * 2 ^ (-r / 30)`. -/
private theorem one_quarter_le_monochromatic_cover {n b r : ℕ} {ι : Type*}
    (hb : 1 ≤ b) (hr : 1250 ≤ r)
    {ρ : PartialAssignment (Fin (2 * (n / 4)))} {z : BitString (2 * (n / 4))}
    (hcorr : ∀ H : CNF (Fin (2 * (n / 4))), (∀ c ∈ H, c.length ≤ b) →
      |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)))
    (U : Finset ι) (H : ι → CNF (Fin (2 * (n / 4)))) (pol : ι → Bool)
    (bTarget : Bool) (trig : ι → Bool)
    (hcov : ∀ w : BitString (2 * (n / 4)),
      goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget →
      ∃ u ∈ U, ((H u).eval w != pol u) = trig u)
    (hmono : ∀ u ∈ U, ∀ w : BitString (2 * (n / 4)),
      ((H u).eval w != pol u) = trig u →
      goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget) :
    (1 / 4 : ℝ) ≤
      ((#U : ℝ) + ∑ u ∈ U, (cnfMass b (cnfInd (H u))).toReal) * (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
  classical
  set κ : ℝ := (2 : ℝ) ^ (-((r : ℝ) / 30))
  let T (w : BitString (2 * (n / 4))) : Bool := goldreichTal n ((liftPA n z ρ).fill (liftBit n w))
  have hsignT (w : BitString (2 * (n / 4))) :
      signVal (T w) = signVal (bitEquiv (trilinearSum (n / 4)
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨n / 4 + j.val, by omega⟩) z)) := by
    simp only [T, goldreichTal_fill_liftPA]
    rfl
  have hcorr_all := abs_trilinearCorr_le_cnfMass_mul hb hcorr
  have hsb : |signVal bTarget| = 1 := by cases bTarget <;> simp [signVal]
  have hZpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n / 4)) := by positivity
  have h1_mass : cnfMass b (fun _ : BitString (2 * (n / 4)) => (1 : ℝ)) ≤ 1 := by
    have heq : cnfInd ([] : CNF (Fin (2 * (n / 4)))) = fun _ => 1 := funext fun _ => by
      simp [cnfInd, CNF.eval]
    exact heq ▸ cnfMass_widthCNF_le_one fun _ hc => by simp at hc
  have hdens : (1 / 4 : ℝ) ≤
      (∑ w : BitString (2 * (n / 4)), if T w = bTarget then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (2 * (n / 4)) := by
    have hcm : (cnfMass b (fun _ : BitString (2 * (n / 4)) => (1 : ℝ))).toReal ≤ 1 := by
      ennreal_to_real using h1_mass
    have hκ_half : κ ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_linarith : -((r : ℝ) / 30) ≤ -1)).trans
        (by norm_num)
    have hconst : |trilinearCorr ρ z (fun _ => 1)| ≤ 1 / 2 :=
      (hcorr_all _).trans (by nlinarith only [hcm, hκ_half, show (0 : ℝ) ≤ κ by positivity])
    have hsumT : (∑ w, if T w = bTarget then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 * (n / 4)) =
        (1 + signVal bTarget * trilinearCorr ρ z (fun _ => 1)) / 2 := by
      have hlin (w : BitString (2 * (n / 4))) :
          (if T w = bTarget then (1 : ℝ) else 0) = (1 + signVal bTarget * signVal (T w)) / 2 := by
        cases T w <;> cases bTarget <;> simp [signVal]
      simp_rw [hlin, ← Finset.sum_div, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat, trilinearCorr, mul_one, ← hsignT]
      field_simp [hZpos.ne']
    rw [hsumT]
    have habs : |signVal bTarget * trilinearCorr ρ z (fun _ => 1)| ≤ 1 / 2 := by
      rwa [abs_mul, hsb, one_mul]
    linarith [(abs_le.1 habs).1]
  have hpiece (u : ι) (hu : u ∈ U) :
      (∑ w : BitString (2 * (n / 4)), if ((H u).eval w != pol u) = trig u then (1 : ℝ) else 0) /
          (2 : ℝ) ^ (2 * (n / 4)) ≤
        (1 + (cnfMass b (cnfInd (H u))).toReal) * κ := by
    let g (w : BitString (2 * (n / 4))) : ℝ := if ((H u).eval w != pol u) = trig u then 1 else 0
    have hsign_eq : (∑ w, signVal (T w) * g w) = signVal bTarget * ∑ w, g w := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun w _ => ?_
      dsimp only [g]
      split_ifs with hev
      · rw [show T w = bTarget from hmono u hu w hev]
      · ring
    have heq_corr : (∑ w, g w) / (2 : ℝ) ^ (2 * (n / 4)) = |trilinearCorr ρ z g| := by
      unfold trilinearCorr
      simp_rw [← hsignT, hsign_eq, abs_div, abs_mul, abs_of_nonneg hZpos.le, hsb, one_mul]
      rw [abs_of_nonneg (Finset.sum_nonneg fun w _ => by
        dsimp only [g]
        split_ifs <;> norm_num)]
    have hmass_g : (cnfMass b g).toReal ≤ 1 + (cnfMass b (cnfInd (H u))).toReal := by
      by_cases hpol : pol u = !trig u
      · rw [show g = cnfInd (H u) from funext fun w => by
          cases h1 : (H u).eval w <;> cases h2 : pol u <;> cases h3 : trig u <;>
            simp_all [g, cnfInd]]
        linarith
      · rw [show g = fun w => 1 - cnfInd (H u) w from funext fun w => by
          cases h1 : (H u).eval w <;> cases h2 : pol u <;> cases h3 : trig u <;>
            simp_all [g, cnfInd]]
        have hfin₁ : cnfMass b (fun _ : BitString (2 * (n / 4)) => (1 : ℝ)) ≠ ⊤ :=
          cnfMass_ne_top hb _
        have hfin₂ : cnfMass b (cnfInd (H u)) ≠ ⊤ := cnfMass_ne_top hb _
        have hsub := cnfMass_sub_le (b := b) (fun _ => (1 : ℝ)) (cnfInd (H u))
        ennreal_to_real at hsub h1_mass
        linarith
    exact (heq_corr ▸ hcorr_all g).trans (mul_le_mul_of_nonneg_right hmass_g (by positivity))
  have hcov_sum :
      (∑ w, if T w = bTarget then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 * (n / 4)) ≤
        ∑ u ∈ U, (∑ w, if ((H u).eval w != pol u) = trig u then (1 : ℝ) else 0) /
          (2 : ℝ) ^ (2 * (n / 4)) := by
    rw [← Finset.sum_div, Finset.sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) hZpos.le
    split_ifs with hTw
    · obtain ⟨u, hu, hev⟩ := hcov w hTw
      simpa [hev] using single_le_sum (s := U)
        (f := fun u => if ((H u).eval w != pol u) = trig u then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  exact (hdens.trans (hcov_sum.trans (sum_le_sum hpiece))).trans_eq <| by
    rw [← Finset.sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

/-- Strip leading negations from the output wire of `C` to obtain a set `U` of at most `n + C.size`
wires of AND/OR-depth `≤ d - 1`, a target output bit `bTarget`, and a trigger bit `trig` such that
`goldreichTal n x = bTarget` iff at least one wire `u ∈ U` evaluates to `trig`. -/
private theorem exists_top_wire_cover {n d : ℕ} {C : Circuit Unbounded.signature n 1}
    (hC_depth : C.depthWith Unbounded.andOrCost ≤ d)
    (hC_comp : C.Computes Unbounded.interpretation (single (goldreichTal n))) :
    ∃ (U : Finset (Wire n C.size)) (bTarget trig : Bool),
      #U ≤ n + C.size ∧
      (∀ u ∈ U, C.program.wireDepthsWith Unbounded.andOrCost u ≤ d - 1) ∧
      ∀ x : BitString n,
        (goldreichTal n x = bTarget ↔
          ∃ u ∈ U, C.program.trace Unbounded.interpretation x u = trig) := by
  classical
  have hcard_le (S : Finset (Wire n C.size)) : #S ≤ n + C.size :=
    (card_le_univ S).trans_eq <| by
      let heq : Wire n C.size ≃ Fin n ⊕ Fin C.size :=
        ⟨fun | .input i => .inl i | .gate k => .inr k,
         fun | .inl i => .input i | .inr k => .gate k,
         fun w => by cases w <;> rfl, fun s => by cases s <;> rfl⟩
      rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hstrip : ∀ (w : Wire n C.size), C.program.wireDepthsWith Unbounded.andOrCost w ≤ d →
      ∃ (w' : Wire n C.size) (pol : Bool),
        C.program.wireDepthsWith Unbounded.andOrCost w' ≤ d ∧
        (∀ x, C.program.trace Unbounded.interpretation x w =
          (C.program.trace Unbounded.interpretation x w' != pol)) ∧
        (C.program.wireDepthsWith Unbounded.andOrCost w' ≤ d - 1 ∨
          ∃ k : Fin C.size, w' = .gate k ∧ (C.program.lines k).op ≠ .not) :=
    C.program.wire_induction
      (fun i _ => ⟨.input i, false, by simp, fun _ => by simp, Or.inl (by simp)⟩)
      fun k ih hk => by
        by_cases hop : (C.program.lines k).op = .not
        · obtain ⟨w', pol, hw', hev, hcase⟩ := ih ⟨0, by simp [hop]⟩
            ((Nat.le_add_right _ _).trans
              ((C.program.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk))
          refine ⟨w', !pol, hw', fun x => ?_, hcase⟩
          rw [C.program.trace_gate, Unbounded.interpretation_of_op_eq_not hop, hev x]
          cases C.program.trace Unbounded.interpretation x w' <;> cases pol <;> rfl
        · exact ⟨.gate k, false, hk, fun _ => by simp, Or.inr ⟨k, rfl, hop⟩⟩
  obtain ⟨wTop, polTop, hwTop_d, hwTop_ev, hwTop_case⟩ :=
    hstrip (C.outputs 0)
      ((C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hC_depth)
  have hT_eq (x : BitString n) :
      goldreichTal n x = (C.program.trace Unbounded.interpretation x wTop != polTop) :=
    (congrFun (hC_comp x) 0).symm.trans (hwTop_ev x)
  rcases hwTop_case with hle | ⟨kTop, rfl, hop⟩
  · refine ⟨{wTop}, true, !polTop, hcard_le _, fun u hu => mem_singleton.1 hu ▸ hle, fun x => ?_⟩
    rw [hT_eq x]
    simp only [mem_singleton, exists_eq_left]
    cases C.program.trace Unbounded.interpretation x wTop <;> cases polTop <;> simp
  · let bGate : Bool := match (C.program.lines kTop).op with | .or _ => true | _ => false
    refine ⟨univ.image (C.program.lines kTop).wires, bGate != polTop, bGate, hcard_le _,
      fun u hu => ?_, fun x => ?_⟩
    · obtain ⟨idx, -, rfl⟩ := mem_image.1 hu
      have hlt := C.program.wireDepthsWith_lines_add_le Unbounded.andOrCost kTop idx
      rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
      change C.program.depthsWith Unbounded.andOrCost kTop ≤ d at hwTop_d
      omega
    · have hiff : ∀ f : Fin (C.program.lines kTop).op.arity → Bool,
          (Unbounded.interpretation (C.program.lines kTop).op f != polTop) = (bGate != polTop) ↔
            ∃ idx, f idx = bGate := by
        dsimp only [bGate]
        cases hop_eq : (C.program.lines kTop).op with
        | not => exact absurd hop_eq hop
        | or _ =>
          intro f
          simp only [Unbounded.interpretation_or]
          cases polTop <;> simp
        | and _ =>
          intro f
          simp only [Unbounded.interpretation_and]
          cases polTop <;> simp
      rw [hT_eq x, C.program.trace_gate, hiff]
      simp

end TopGateAndCover

/-! ### Stage-1 switching, four-event union bound, and finite parametric lower bound -/

section ProductMeasureAndEvents

/-- Product-measure expectation bound by conditioning on `z`: if for every `z` the conditional
`(ρ₁, ρ₂)`-sum of `P z ρ₁ ρ₂` is at most `c * #W`, then the total probability under
`rpWeight p ρ₂ / (2 ^ (2 * a) * #W)` is at most `c`. -/
private theorem sum_prodMeasure_le_of_forall_z {a : ℕ} {p c : ℝ}
    (W : Finset (PartialAssignment (Fin (2 * a)))) (hWpos : (0 : ℝ) < (#W : ℝ))
    (P : BitString (2 * a) → PartialAssignment (Fin (2 * a)) →
      PartialAssignment (Fin (2 * a)) → Prop) [∀ z ρ₁ ρ₂, Decidable (P z ρ₁ ρ₂)]
    (hc : ∀ z, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      (if P z ρ₁ ρ₂ then rpWeight p ρ₂ else 0) ≤ c * (#W : ℝ)) :
    ∑ z : BitString (2 * a), ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      (if P z ρ₁ ρ₂ then rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) else 0) ≤ c := by
  have hZpos : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
  refine (sum_le_sum fun z _ => ?_).trans_eq <| by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ hZpos.ne']
  rw [show (∑ ρ₁ ∈ W, ∑ ρ₂, if P z ρ₁ ρ₂ then
        rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) else 0) =
      (∑ ρ₁ ∈ W, ∑ ρ₂, if P z ρ₁ ρ₂ then rpWeight p ρ₂ else 0) /
        ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) by sum_ring [ite_div, zero_div],
    div_le_div_iff₀ (by positivity) hZpos]
  nlinarith only [hc z, hZpos]

/-- **Finite parametric lower bound** for depth-`d` circuits computing `goldreichTal n`
([Li and Zhong][LiZhong2026]): under `LowerBoundParams n d s b D₀ t p`, any circuit of
AND/OR-depth at most `d` computing `goldreichTal n` satisfies `2 ^ s < 4 * C.size`. -/
theorem size_ge_of_computes_goldreichTal_params {n d s b D₀ t : ℕ} {p : ℝ}
    (hp : LowerBoundParams n d s b D₀ t p)
    {C : Circuit Unbounded.signature n 1}
    (hC_depth : C.depthWith Unbounded.andOrCost ≤ d)
    (hC_comp : C.Computes Unbounded.interpretation (single (goldreichTal n))) :
    2 ^ s < 4 * C.size := by
  classical
  by_contra hsmall
  push Not at hsmall
  set a : ℕ := n / 4
  set N : ℕ := stage1FreeCount n d s
  set m : ℝ := stage2ExpectedFree n d s p
  set r : ℕ := stage2TargetFree n d s p
  set W : Finset (PartialAssignment (Fin (2 * a))) := PartialAssignment.withFree (Fin (2 * a)) N
  have hs := hp.shallow_ge
  have hp0 := hp.prob_pos
  have hN_le : N ≤ 2 * a := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hp1 : p ≤ 1 := hp.prob_le.trans ((div_le_one (by positivity)).2 (by
    have := hp.width_le
    cast_linarith))
  have hWpos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.2 (by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hN_le) (by positivity))
  have hr_ge : 1250 ≤ r := Nat.le_floor (by linarith [hp.expectedFree_ge])
  obtain ⟨U, bTarget, trig, hU_card, hU_depth, hU_iff⟩ := exists_top_wire_cover hC_depth hC_comp
  let μ_tot (_ : BitString (2 * a)) (_ : PartialAssignment (Fin (2 * a)))
      (ρ₂ : PartialAssignment (Fin (2 * a))) : ℝ :=
    rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ))
  let Bad1 (z : BitString (2 * a)) (ρ₁ : PartialAssignment (Fin (2 * a))) : Prop :=
    ∃ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 ∧
      ¬ Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k
  have hE1 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if Bad1 z ρ₁ then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 4 :=
    sum_prodMeasure_le_of_forall_z W hWpos (fun z ρ₁ _ => Bad1 z ρ₁) fun z => by
      have hsw := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le_depthWith_map
        (p := C.program) (liftPA n z) (card_filter_extensions_liftPA n z) hp.shallow_ge
        hp.stage1_cond (d - 3) le_rfl
      rw [show d - 3 + 1 = d - 2 by grind [hp.depth_ge]] at hsw
      have h1 : 2 ^ s * #{ρ₁ ∈ W | Bad1 z ρ₁} ≤ C.size * #W :=
        hsw.trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp)))
      have hnat : 4 * #{ρ₁ ∈ W | Bad1 z ρ₁} ≤ #W :=
        Nat.le_of_mul_le_mul_left (by nlinarith only [h1, hsmall]) (by positivity : 0 < 2 ^ s)
      simp_rw [show ∀ ρ₁, (∑ ρ₂ : PartialAssignment (Fin (2 * a)),
            if Bad1 z ρ₁ then rpWeight p ρ₂ else 0) = if Bad1 z ρ₁ then 1 else 0 from
          fun ρ₁ => by by_cases h : Bad1 z ρ₁ <;> simp [h, sum_rpWeight],
        ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
      cast_linarith
  have hE2 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂,
      (if ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 100 :=
    sum_prodMeasure_le_of_forall_z W hWpos (fun _ ρ₁ ρ₂ => ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂))
      fun _ => (div_le_iff₀ hWpos).1 (joint_prob_not_goodGeom_le hp.block_pos hN_le
        hp.diffMult_pos hp.prob_pos.le hp1 hp.expectedFree_ge hp.diffMult_sq hp.diffMult_pow)
  have hGood_bad (ρ : PartialAssignment (Fin (2 * a))) :
      ∃ Bad : Finset (BitString (2 * a)), GoodGeom m D₀ ρ →
        (#Bad : ℝ) / (2 : ℝ) ^ (2 * a) ≤ 1 / 100 ∧
        ∀ z ∉ Bad, ∀ H : CNF (Fin (2 * a)), (∀ c ∈ H, c.length ≤ b) →
          |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
    by_cases hG : GoodGeom m D₀ ρ
    · have hx := abs_lt.1 hG.freeX_close
      have hy := abs_lt.1 hG.freeY_close
      have hr_le : (r : ℝ) ≤ m / 4 := Nat.floor_le (by positivity)
      have hr_gt := Nat.lt_floor_add_one (m / 4)
      have hrx : r ≤ #(freeX ρ) := by
        exact_mod_cast (by linarith [hp.expectedFree_ge] : (r : ℝ) ≤ (#(freeX ρ) : ℝ))
      have hry : r ≤ #(freeY ρ) := by
        exact_mod_cast (by linarith [hp.expectedFree_ge] : (r : ℝ) ≤ (#(freeY ρ) : ℝ))
      have hmfree : #ρ.free ≤ 6 * r := by
        rw [card_free_eq_add_freeX_freeY]
        exact_mod_cast (show ((#(freeX ρ) + #(freeY ρ) : ℕ) : ℝ) ≤ ((6 * r : ℕ) : ℝ) by
          have := hp.expectedFree_ge
          have hx2 := hx.2
          have hy2 := hy.2
          cast_linarith)
      obtain ⟨Bad, hBad_card, hBad_corr⟩ := exists_bad_z_widthCNF_le hrx hry hmfree
        hp.four_mul_moment_le (hp.moment_mul_diffMult_le.trans hry) hG.diffMult_le
      refine ⟨Bad, fun _ => ⟨hBad_card.trans (le_trans ?_ hp.badZ_tail), hBad_corr⟩⟩
      have hprod_le : #ρ.free * pointListBound b #ρ.free ≤ 6 * r * pointListBound b (6 * r) :=
        Nat.mul_le_mul hmfree (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 1))
      gcongr
      exact one_le_two
    · exact ⟨∅, fun h => absurd h hG⟩
  choose BadZ hBadZ_spec using hGood_bad
  have hE3 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂,
      (if GoodGeom m D₀ (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) ≤
      1 / 100 := by
    rw [Finset.sum_comm, sum_congr rfl fun _ _ => Finset.sum_comm]
    refine (sum_le_sum (g := fun _ => ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        rpWeight p ρ₂ / (#W : ℝ) * (1 / 100)) fun ρ₁ _ => sum_le_sum fun ρ₂ _ => ?_).trans_eq ?_
    · by_cases hG : GoodGeom m D₀ (mergePA ρ₁ ρ₂)
      · simp only [μ_tot, hG, true_and, ← Finset.sum_filter, sum_const, nsmul_eq_mul,
          filter_mem_eq_inter, univ_inter]
        have := mul_le_mul_of_nonneg_left (hBadZ_spec _ hG).1
          (div_nonneg (rpWeight_nonneg hp.prob_pos.le hp1 ρ₂) hWpos.le)
        linarith [show (#(BadZ (mergePA ρ₁ ρ₂)) : ℝ) *
            (rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ))) =
          rpWeight p ρ₂ / (#W : ℝ) * ((#(BadZ (mergePA ρ₁ ρ₂)) : ℝ) / (2 : ℝ) ^ (2 * a)) by ring]
      · simp only [hG, false_and, ↓reduceIte, sum_const_zero]
        have := rpWeight_nonneg hp.prob_pos.le hp1 ρ₂
        positivity
    · simp_rw [← Finset.sum_mul, ← Finset.sum_div, sum_rpWeight p, sum_const, nsmul_eq_mul]
      field_simp [hWpos.ne']
  have hwire_ex (z : BitString (2 * a)) (ρ₁ : PartialAssignment (Fin (2 * a)))
      (u : Wire n C.size) :
      ∃ (H : CNF (Fin (2 * a))) (pol : Bool), (¬ Bad1 z ρ₁ ∧ u ∈ U) →
        (∀ c ∈ H, c.length ≤ s) ∧
        ∀ (ρ₂ : PartialAssignment (Fin (2 * a))) (w : BitString (2 * a)),
          C.program.trace Unbounded.interpretation
            ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w)) u =
            ((H.restrictBy ρ₂).eval w != pol) := by
    by_cases h : ¬ Bad1 z ρ₁ ∧ u ∈ U
    · have hd := hp.depth_ge
      have hu' := hU_depth u h.2
      obtain ⟨Hn, pol, hHn, hev⟩ := exists_cnf_of_wire_depth_le (j := d - 2) hp.shallow_ge
        (fun k hk => not_not.1 fun hdeep => h.1 ⟨k, hk, hdeep⟩) u (by omega)
      refine ⟨projCNF n Hn, pol, fun _ => ⟨fun c hc => ?_, fun ρ₂ w => by
        rw [fill_liftPA_mergePA, hev (liftBit n (ρ₂.fill w)), CNF.eval_restrictBy_fill,
          eval_projCNF]⟩⟩
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      exact (List.length_filterMap_le _ c₀).trans (CNF.length_le_of_mem_restrictBy hHn c₀ hc₀)
    · exact ⟨[], false, fun h' => absurd h' h⟩
  choose wireCNF wirePol hwire_spec using hwire_ex
  let Bad4 z ρ₁ ρ₂ : Prop := ¬ Bad1 z ρ₁ ∧
    100 * ((n : ℝ) + (C.size : ℝ)) <
      ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂))).toReal
  have hE4 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if Bad4 z ρ₁ ρ₂ then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 100 :=
    sum_prodMeasure_le_of_forall_z W hWpos Bad4 fun z => by
      refine (sum_le_sum fun ρ₁ _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
      by_cases h1 : Bad1 z ρ₁
      · exact (Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => h.1 h1).le.trans (by norm_num)
      · set B : ℝ := (n : ℝ) + (C.size : ℝ)
        have hB_pos : 0 < B :=
          add_pos_of_pos_of_nonneg (Nat.cast_pos.2 (by grind [hp.block_pos])) (Nat.cast_nonneg _)
        have hsum_exp : ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
            rpWeight p ρ₂ *
              ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂))).toReal ≤ B := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun u hu => ?_).trans (by
            have hU_R : (#U : ℝ) ≤ (n : ℝ) + (C.size : ℝ) := by exact_mod_cast hU_card
            simpa [B] using hU_R)
          have hle := expect_cnfMass_restrict_le_one_of_le hp.width_pos hp.width_le hp0.le
            hp.prob_le _ (hwire_spec z ρ₁ u ⟨h1, hu⟩).1
          have hfin : ∀ ρ₂, cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂)) ≠ ⊤ :=
            fun _ => cnfMass_ne_top hp.width_pos _
          have hnn : ∀ ρ₂ : PartialAssignment (Fin (2 * a)), 0 ≤ rpWeight p ρ₂ :=
            rpWeight_nonneg hp0.le hp1
          ennreal_to_real using hle
        have hmarkov : (100 * B) * ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
            (if Bad4 z ρ₁ ρ₂ then rpWeight p ρ₂ else 0) ≤ B := by
          rw [Finset.mul_sum]
          refine (sum_le_sum fun ρ₂ _ => ?_).trans hsum_exp
          have hnn := rpWeight_nonneg hp0.le hp1 ρ₂
          split_ifs with hgt
          · have := hgt.2
            nlinarith
          · rw [mul_zero]
            exact mul_nonneg hnn (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        nlinarith only [hmarkov, hB_pos]
  obtain ⟨z, ρ₁, -, ρ₂, hnot1, hnot2, hnot3, hnot4⟩ :
      ∃ z : BitString (2 * a), ∃ ρ₁ ∈ W, ∃ ρ₂ : PartialAssignment (Fin (2 * a)),
        ¬ Bad1 z ρ₁ ∧ GoodGeom m D₀ (mergePA ρ₁ ρ₂) ∧
        ¬ (GoodGeom m D₀ (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂)) ∧ ¬ Bad4 z ρ₁ ρ₂ := by
    by_contra hall
    push Not at hall
    have hμ_sum : ∑ _z : BitString (2 * a), ∑ _ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        μ_tot _z _ρ₁ ρ₂ = 1 := by
      simp_rw [μ_tot, ← Finset.sum_div, sum_rpWeight p, sum_const, nsmul_eq_mul, mul_one, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [show (2 : ℝ) ^ (2 * a) * (#W : ℝ) ≠ 0 by positivity]
    have hle := sum_le_sum fun z (_ : z ∈ univ) => sum_le_sum fun ρ₁ (hρ₁ : ρ₁ ∈ W) =>
      sum_le_sum fun ρ₂ (_ : ρ₂ ∈ univ) =>
        show μ_tot z ρ₁ ρ₂ ≤
          (if Bad1 z ρ₁ then μ_tot z ρ₁ ρ₂ else 0) +
          (if ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) +
          (if GoodGeom m D₀ (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) +
          (if Bad4 z ρ₁ ρ₂ then μ_tot z ρ₁ ρ₂ else 0) by
          have hw : 0 ≤ μ_tot z ρ₁ ρ₂ :=
            div_nonneg (rpWeight_nonneg hp.prob_pos.le hp1 ρ₂) (by positivity)
          have hc := hall z ρ₁ hρ₁ ρ₂
          split_ifs <;> grind
    simp_rw [sum_add_distrib] at hle
    linarith
  have hsum_mass : ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂))).toReal ≤
      100 * ((n : ℝ) + (C.size : ℝ)) := not_lt.1 fun hlt => hnot4 ⟨hnot1, hlt⟩
  have hmc := one_quarter_le_monochromatic_cover hp.width_pos hr_ge
    ((hBadZ_spec _ hnot2).2 z fun hz => hnot3 ⟨hnot2, hz⟩)
    U (fun u => (wireCNF z ρ₁ u).restrictBy ρ₂) (fun u => wirePol z ρ₁ u) bTarget (fun _ => trig)
    (fun w hw => by
      obtain ⟨u, hu, htr⟩ := (hU_iff ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w))).1 hw
      exact ⟨u, hu, ((hwire_spec z ρ₁ u ⟨hnot1, hu⟩).2 ρ₂ w).symm.trans htr⟩)
    (fun u hu w hev => (hU_iff ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w))).2
      ⟨u, hu, ((hwire_spec z ρ₁ u ⟨hnot1, hu⟩).2 ρ₂ w).trans hev⟩)
  have hC_le : C.size ≤ 2 ^ s := by omega
  exact not_lt_of_ge
    (hmc.trans (mul_le_mul_of_nonneg_right (by cast_linarith) (by positivity))) hp.contra_tail

end ProductMeasureAndEvents

end Cslib.Circuits.Boolean.AC0ShortPointList
