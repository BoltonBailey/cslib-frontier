/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.OrbitObstruction
public import CslibFrontier.Foundations.Geometry.CAT0.GridLawComparison
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import CslibFrontier.Foundations.Geometry.CAT0.GridLawBlocks
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Expect

/-!
# Rotation-invariant placements of words

**[OpenAI2026HamiltonianPermanent, proof of Lemma 6.3].** A placement `g` of the rotation orbits
of words lifts to a rotation-invariant placement `f = g ∘ mk` of words. Its independent pair energy
is the mean squared distance of two uniform words (`Cslib.RotationOrbit.indepEnergy_eq`), and its
walk energy is the mean over coordinates of the `G`-energies of the one-coordinate changes
(`Cslib.RotationOrbit.walkEnergy_eq`), which are all equal by rotation invariance
(`Cslib.RotationOrbit.coordEnergy_eq`). The `G`-energy of a one-coordinate profile is a weighted
sum of its squares (`Cslib.RotationOrbit.sum_energyW_mul`), and on a connected graph every entry of
a profile is controlled by its energy (`Cslib.RotationOrbit.dist_sq_le_energy`).

## Main definitions

* `Cslib.RotationOrbit.coordEnergy`, `Cslib.RotationOrbit.energyW`.

## Main results

* `Cslib.RotationOrbit.indepEnergy_eq`, `Cslib.RotationOrbit.walkEnergy_eq`,
  `Cslib.RotationOrbit.coordEnergy_eq`, `Cslib.RotationOrbit.sum_energyW_mul`,
  `Cslib.RotationOrbit.walkEnergy_eq_coordEnergy`, `Cslib.RotationOrbit.energyW_nonneg`,
  `Cslib.RotationOrbit.dist_sq_le_energy`.
* `Cslib.CAT0.GridLaw.profE_single` and `Cslib.RotationOrbit.profE_energy_single`
  evaluate the profile averages of a single placement.
* `Cslib.RotationOrbit.profVar_le`, `Cslib.RotationOrbit.expect_prof_sq_le` and
  `Cslib.RotationOrbit.pv_singleton_le` bound variances and squared distances by energy.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators

namespace Cslib.RotationOrbit

variable {p : ℕ} [NeZero p] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {Dg : Type} [Fintype Dg] [Nonempty Dg] (G : RotationMap A Dg) {Y : Type*} [MetricSpace Y]

omit [DecidableEq A] in
/-- **The independent pair energy** of an orbit placement is the mean squared distance of the
images of two uniform words. -/
theorem indepEnergy_eq (g : Orbit p A → Y) :
    indepEnergy g = 𝔼 x, 𝔼 y, dist (g (mk x)) (g (mk y)) ^ 2 := by
  unfold indepEnergy
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [PMF.sum_uniformOfFintype_map_mul mk fun v =>
    ∑ w, ((orbitLaw p A) w).toReal * dist (g v) (g w) ^ 2]
  refine Finset.expect_congr rfl fun x _ => ?_
  exact PMF.sum_uniformOfFintype_map_mul mk fun w => dist (g (mk x)) (g w) ^ 2

omit [DecidableEq A] in
/-- **The walk energy** of an orbit placement is the mean squared length of a uniform step of the
lifted placement. -/
theorem walkEnergy_eq (g : Orbit p A → Y) :
    walkEnergy G g = 𝔼 x, 𝔼 q : Fin p × Dg,
      dist (g (mk x)) (g (mk (Function.update x q.1 (G.neighbor (x q.1) q.2)))) ^ 2 := by
  classical
  unfold walkEnergy
  rw [(orbitWalk_mk G).sum_energy (PMF.uniformOfFintype (Fin p → A))
    fun v w => dist (g v) (g w) ^ 2]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← PMF.map_id (PMF.uniformOfFintype (Fin p → A)), PMF.sum_uniformOfFintype_map_mul id]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [RotationMap.randomWalk_apply_eq_map, PMF.sum_uniformOfFintype_map_mul]
  refine Finset.expect_congr rfl fun q _ => ?_
  rw [wordRot_neighbor]
  rfl

/-- The `G`-energy of the changes of the coordinate `i`. -/
@[expose] noncomputable def coordEnergy (f : (Fin p → A) → Y) (i : Fin p) : ℝ :=
  𝔼 x, 𝔼 d, dist (f x) (f (Function.update x i (G.neighbor (x i) d))) ^ 2

omit [DecidableEq A] [Nonempty A] [Nonempty Dg] in
/-- **Rotation invariance equalizes the coordinate energies.** -/
theorem coordEnergy_eq (f : (Fin p → A) → Y) (hf : ∀ k x, f (rotW k x) = f x) (i j : Fin p) :
    coordEnergy G f i = coordEnergy G f j := by
  classical
  unfold coordEnergy
  set k := j - i
  have h : ∀ x, 𝔼 d, dist (f x) (f (Function.update x i (G.neighbor (x i) d))) ^ 2 =
      𝔼 d, dist (f (rotW (-k) x)) (f (Function.update (rotW (-k) x) j
        (G.neighbor (rotW (-k) x j) d))) ^ 2 := fun x => by
    refine Finset.expect_congr rfl fun d _ => ?_
    have e1 : rotW (-k) x j = x i := by simp [rotW, k]
    have e2 : ∀ c, Function.update (rotW (-k) x) j c = rotW (-k) (Function.update x i c) :=
      fun c => by rw [rotW_update]; congr 1; simp [k]
    rw [e1, e2, hf, hf]
  exact Fintype.expect_equiv (Equiv.mk (rotW (-k)) (rotW k) (fun x => by funext m; simp [rotW])
    (fun x => by funext m; simp [rotW])) _ _ h

omit [DecidableEq A] in
/-- The walk energy of a rotation-invariant lift is the energy of any one coordinate. -/
theorem walkEnergy_eq_coordEnergy (g : Orbit p A → Y) (i : Fin p) :
    walkEnergy G g = coordEnergy G (fun x => g (mk x)) i := by
  rw [walkEnergy_eq, Finset.expect_comm]
  rw [Fintype.expect_prod_type]
  have : ∀ i' : Fin p, 𝔼 d : Dg, 𝔼 x, dist (g (mk x)) (g (mk (Function.update x i'
      (G.neighbor (x i') d)))) ^ 2 = coordEnergy G (fun x => g (mk x)) i' := fun i' => by
    unfold coordEnergy; rw [Finset.expect_comm]
  simp only [this, coordEnergy_eq G (fun x => g (mk x)) (fun k x => by rw [mk_rotW]) _ i]
  exact Finset.expect_const univ_nonempty _

/-! ### Energy weights and connectivity -/

/-- The weights of the mean over the arcs of `G`. -/
@[expose] noncomputable def energyW (a b : A) : ℝ :=
  (G.edgeCount a b : ℝ) / (Fintype.card A * Fintype.card Dg)

omit [Nonempty A] [Nonempty Dg] in
/-- Each normalized arc multiplicity is nonnegative. -/
theorem energyW_nonneg (a b : A) : 0 ≤ energyW G a b := by unfold energyW; positivity

omit [Nonempty A] [Nonempty Dg] in
/-- **The weighted sum is the mean over arcs.** -/
theorem sum_energyW_mul (F : A → A → ℝ) :
    ∑ a, ∑ b, energyW G a b * F a b = 𝔼 a, 𝔼 d, F a (G.neighbor a d) := by
  rcases isEmpty_or_nonempty A with _ | _
  · simp
  rcases isEmpty_or_nonempty Dg with _ | _
  · simp [energyW]
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card Dg := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  rw [G.sum_comp_neighbor a (F a)]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [nsmul_eq_mul, energyW]
  field_simp

omit [DecidableEq A] [Nonempty A] in
/-- **Profiles on a connected graph**: each squared distance of a placement of the vertices is at
most `|A|³ |D|` times its mean squared arc length. -/
theorem dist_sq_le_energy (hG : G.toSimpleGraph.Connected) (φ : A → Y) (a b : A) :
    dist (φ a) (φ b) ^ 2 ≤ (Fintype.card A ^ 3 * Fintype.card Dg : ℝ) *
      𝔼 u, 𝔼 d, dist (φ u) (φ (G.neighbor u d)) ^ 2 := by
  classical
  have : Nonempty A := hG.nonempty
  set S := ∑ u, ∑ d, dist (φ u) (φ (G.neighbor u d)) ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hedge : ∀ u v, G.toSimpleGraph.Adj u v → dist (φ u) (φ v) ≤ √S := fun u v huv => by
    obtain ⟨-, d, rfl⟩ := (RotationMap.toSimpleGraph_adj G).1 huv
    refine Real.le_sqrt_of_sq_le ?_
    calc dist (φ u) (φ (G.neighbor u d)) ^ 2 ≤ ∑ d', dist (φ u) (φ (G.neighbor u d')) ^ 2 :=
          Finset.single_le_sum (f := fun d' => dist (φ u) (φ (G.neighbor u d')) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
      _ ≤ S := Finset.single_le_sum (f := fun u => ∑ d', dist (φ u) (φ (G.neighbor u d')) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ u)
  have hwalk : ∀ {u v} (w : G.toSimpleGraph.Walk u v), dist (φ u) (φ v) ≤ w.length * √S := by
    intro u v w
    induction w with
    | nil => simp
    | @cons u u' v h w ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
      linarith [dist_triangle (φ u) (φ u') (φ v), hedge u u' h]
  obtain ⟨w⟩ := hG.preconnected a b
  have hpath := (w.bypass_isPath).length_lt
  have hd := hwalk w.bypass
  have hlen : (w.bypass.length : ℝ) ≤ Fintype.card A := by exact_mod_cast hpath.le
  have h1 : dist (φ a) (φ b) ≤ Fintype.card A * √S :=
    hd.trans (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _))
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card Dg := by exact_mod_cast Fintype.card_pos
  have hE : 𝔼 u, 𝔼 d, dist (φ u) (φ (G.neighbor u d)) ^ 2 =
      S / (Fintype.card A * Fintype.card Dg) := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, S, ← Finset.sum_div]
    field_simp
  rw [hE]
  have h2 := pow_le_pow_left₀ dist_nonneg h1 2
  rw [mul_pow, Real.sq_sqrt hS0] at h2
  calc dist (φ a) (φ b) ^ 2 ≤ (Fintype.card A : ℝ) ^ 2 * S := h2
    _ = _ := by field_simp

/-! ### Profile functionals of a single placement -/

end Cslib.RotationOrbit

namespace Cslib.CAT0.GridLaw

/-- A single placement averages a profile functional over coordinates and backgrounds. -/
theorem profE_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    {M : HadamardClass} {Y : Type} [MetricSpace Y] (hY : M.Mem Y)
    (f : (ι → A) → Y) (Φ : (A → A → ℝ) → ℝ) :
    (single hY f).profE Φ = 𝔼 i, 𝔼 x, Φ (prof f i x) := by
  unfold profE
  rw [E_single]
  rfl

end Cslib.CAT0.GridLaw

namespace Cslib.RotationOrbit

variable {p : ℕ} [NeZero p] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {Dg : Type} [Fintype Dg] [Nonempty Dg] (G : RotationMap A Dg) {Y : Type*} [MetricSpace Y]

omit [NeZero p] [Nonempty A] [Nonempty Dg] in
/-- The `G`-energy of a profile at a background is its mean squared arc length. -/
private theorem profEnergy_prof (f : (Fin p → A) → Y) (i : Fin p) (x : Fin p → A) :
    CAT0.GridLaw.profEnergy (energyW G) (CAT0.GridLaw.prof f i x) =
      𝔼 a, 𝔼 d, dist (f (Function.update x i a)) (f (Function.update x i (G.neighbor a d))) ^ 2 :=
  sum_energyW_mul G _

omit [NeZero p] [Nonempty Dg] in
/-- **The mean `G`-energy of the profiles of a coordinate is its coordinate energy.** -/
private theorem expect_profEnergy_prof (f : (Fin p → A) → Y) (i : Fin p) :
    𝔼 x, CAT0.GridLaw.profEnergy (energyW G) (CAT0.GridLaw.prof f i x) = coordEnergy G f i := by
  simp only [profEnergy_prof]
  unfold coordEnergy
  rw [← Fintype.expect_expect_update (fun z => 𝔼 d, dist (f z)
    (f (Function.update z i (G.neighbor (z i) d))) ^ 2) i]
  simp only [Function.update_self, Function.update_idem]

omit [NeZero p] [Nonempty Dg] in
/-- The mean profile energy of a single placement is the mean coordinate energy. -/
theorem profE_energy_single {M : CAT0.HadamardClass} {Y : Type} [MetricSpace Y]
    (hY : M.Mem Y) (f : (Fin p → A) → Y) :
    (CAT0.GridLaw.single hY f).profE (CAT0.GridLaw.profEnergy (energyW G)) =
      𝔼 i, coordEnergy G f i := by
  rw [CAT0.GridLaw.profE_single]
  exact Finset.expect_congr rfl fun i _ => expect_profEnergy_prof G f i

omit [NeZero p] [Nonempty A] in
/-- **Profile entries are controlled by the profile energy** on a connected graph. -/
private theorem prof_sq_le (hG : G.toSimpleGraph.Connected) (f : (Fin p → A) → Y) (i : Fin p)
    (x : Fin p → A) (a b : A) :
    CAT0.GridLaw.prof f i x a b ^ 2 ≤ (Fintype.card A ^ 3 * Fintype.card Dg : ℝ) *
      CAT0.GridLaw.profEnergy (energyW G) (CAT0.GridLaw.prof f i x) := by
  rw [profEnergy_prof]
  exact dist_sq_le_energy G hG (fun c => f (Function.update x i c)) a b

omit [NeZero p] [Nonempty A] in
/-- The variance at one background is bounded by the profile energy there. -/
theorem profVar_le (hG : G.toSimpleGraph.Connected) (f : (Fin p → A) → Y) (i : Fin p)
    (x : Fin p → A) :
    CAT0.GridLaw.profVar (CAT0.GridLaw.prof f i x) ≤ (Fintype.card A ^ 3 * Fintype.card Dg : ℝ) *
      CAT0.GridLaw.profEnergy (energyW G) (CAT0.GridLaw.prof f i x) := by
  have : Nonempty A := hG.nonempty
  unfold CAT0.GridLaw.profVar
  calc 𝔼 a, 𝔼 b, CAT0.GridLaw.prof f i x a b ^ 2
      ≤ 𝔼 a : A, 𝔼 b : A, (Fintype.card A ^ 3 * Fintype.card Dg : ℝ) *
          CAT0.GridLaw.profEnergy (energyW G) (CAT0.GridLaw.prof f i x) :=
        Finset.expect_le_expect fun a _ => Finset.expect_le_expect fun b _ =>
          prof_sq_le G hG f i x a b
    _ = _ := by rw [Finset.expect_const univ_nonempty, Finset.expect_const univ_nonempty]

omit [NeZero p] [Nonempty A] [DecidableEq A] in
/-- The mean squared distance between two letters is controlled by the coordinate energy. -/
theorem expect_prof_sq_le (hG : G.toSimpleGraph.Connected) (f : (Fin p → A) → Y) (i : Fin p)
    (a b : A) :
    𝔼 x, CAT0.GridLaw.prof f i x a b ^ 2 ≤
      (Fintype.card A ^ 3 * Fintype.card Dg : ℝ) * coordEnergy G f i := by
  classical
  have : Nonempty A := hG.nonempty
  rw [← expect_profEnergy_prof, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ => prof_sq_le G hG f i x a b

omit [NeZero p] [Nonempty A] [DecidableEq A] in
/-- Resampling one coordinate costs at most a graph factor times its energy. -/
theorem pv_singleton_le (hG : G.toSimpleGraph.Connected) (f : (Fin p → A) → Y) (i : Fin p) :
    CAT0.GridLaw.pv f {i} ≤ (Fintype.card A ^ 3 * Fintype.card Dg : ℝ) * coordEnergy G f i := by
  classical
  have : Nonempty A := hG.nonempty
  rw [CAT0.GridLaw.pv_singleton_eq, ← expect_profEnergy_prof, Finset.mul_expect]
  refine Finset.expect_le_expect fun x _ => ?_
  calc 𝔼 a, 𝔼 b, CAT0.GridLaw.prof f i x a b ^ 2 = CAT0.GridLaw.profVar
        (CAT0.GridLaw.prof f i x) := rfl
    _ ≤ _ := profVar_le G hG f i x

end Cslib.RotationOrbit
