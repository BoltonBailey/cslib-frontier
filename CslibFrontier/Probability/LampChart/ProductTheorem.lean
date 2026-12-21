/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.PointwiseCertificate
public import CslibFrontier.Probability.LampChart.JointTables
import CslibFrontier.Probability.MarkovChain.LampPlacement

/-!
# The product subclass and its lamp sources

For the pointwise certificate in the circuit lower bound, we need a subclass in
which finite Euclidean products are available. We follow the finite-table argument
of Theorem 6.1 in [OpenAI2026HamiltonianPermanent]. Repetitions in disjoint blocks of
one power give sums of squared distances with integer weights. Rescaling and taking
limits gives real weights. Joint approximation in a minimal subclass then gives
products of allowed tables, and the finite-table criterion gives products of spaces.

Such a product class without ports supplies the lamp sources of the pointwise certificate
(`Cslib.Placement.LampSources`). Its lamp placements come from Lemma 7.3
(`Cslib.Probability.MarkovChain.Lamp.exists_lampPlacement`), and its tangent cones from
Section 7.4 (`Cslib.CAT0.HadamardClass.exists_tangentCone`).

## Main definitions

* `Cslib.Probability.LampChart.LampClass.toLampSources`: the lamp sources of a product class
  without ports.

## Main results

* `Cslib.CAT0.HadamardClass.exists_nontrivial_member_of_not_hasPorts`: two distinct points in
  one member.
* `Cslib.CAT0.HadamardClass.exists_product_subclass_of_not_hasPorts`: a product-closed class for
  the pointwise certificate.
* `Cslib.Probability.LampChart.LampClass.lampPlacement`: the lamp placement lemma holds in a
  product class without ports.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Theorem 6.1, Lemma 7.3 and Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology Set
open scoped BigOperators

namespace Cslib.CAT0.HadamardClass

open Cslib.Probability.LampChart
open Cslib.ForMathlib.PiLp (dist_sq_eq_sum)

private noncomputable def copies (r : ℝ) (n : ℕ) := ⌊((n : ℝ) + 1) * r⌋₊ + 1

private theorem tendsto_copies {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => (copies r n : ℝ) / (n + 1)) atTop (𝓝 r) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa [copies, add_div, mul_comm r, Function.comp_def] using
    ((tendsto_nat_floor_mul_div_atTop hr).comp h).add tendsto_one_div_add_atTop_nhds_zero_nat

private theorem allowed_scaled_pair {M C : HadamardClass} (hmin : Minimal (IsNoPortsSubclass M) C)
    {A : Type*} [Finite A] (i : Member C) (f g : A → i.Y) (a b : ℝ) :
    C.Allowed (fun x y => √((a * dist (f x) (f y)) ^ 2 + (b * dist (g x) (g y)) ^ 2)) := by
  let z := Sum.elim f g
  have pow := powerRealizable_of_minimal hmin (allowed_dist i.mem z)
  have block (k l : ℕ) (hk : 1 ≤ k) : C.Allowed (fun x y =>
      √((k : ℝ) * dist (f x) (f y) ^ 2 + (l : ℝ) * dist (g x) (g y) ^ 2)) := by
    have h := (pow.allowed_pow (k + l) (by omega)).comp (fun x : A =>
      Fin.append (fun _ : Fin k => Sum.inl x) (fun _ : Fin l => Sum.inr x))
    simpa only [powTable, Fin.sum_univ_add, Fin.append_left, Fin.append_right, z, Sum.elim_inl,
      Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  let table (n : ℕ) (x y : A) :=
    √((copies (a ^ 2) n : ℝ) / (n + 1) * dist (f x) (f y) ^ 2 +
      (copies (b ^ 2) n : ℝ) / (n + 1) * dist (g x) (g y) ^ 2)
  apply allowed_of_tendsto (d := table)
  · intro n
    let k := copies (a ^ 2) n
    let l := copies (b ^ 2) n
    have h := (block k l (Nat.succ_pos _)).smul (by positivity : 0 < 1 / √((n : ℝ) + 1))
    convert h using 1
    funext x y
    change √((k : ℝ) / (n + 1) * _ + (l : ℝ) / (n + 1) * _) = _
    rw [show (k : ℝ) / (n + 1) * dist (f x) (f y) ^ 2 + (l : ℝ) / (n + 1) * dist (g x) (g y) ^ 2 =
      (k * dist (f x) (f y) ^ 2 + l * dist (g x) (g y) ^ 2) / ((n : ℝ) + 1) by ring,
      Real.sqrt_div (by positivity)]
    ring
  · intro x y
    simpa only [table, mul_pow] using (((tendsto_copies (sq_nonneg a)).mul_const
      (dist (f x) (f y) ^ 2)).add ((tendsto_copies (sq_nonneg b)).mul_const
        (dist (g x) (g y) ^ 2))).sqrt

/-- Two arbitrary allowed tables on the same labels combine by adding squared distances
in a minimal subclass without ports. -/
private theorem allowed_l2_pair_of_minimal {M C : HadamardClass}
    (hmin : Minimal (IsNoPortsSubclass M) C)
    {n : ℕ} {d t : Fin n → Fin n → ℝ} (hd : C.Allowed d) (ht : C.Allowed t) :
    C.Allowed (fun i j => √(d i j ^ 2 + t i j ^ 2)) := by
  let mix (p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) (i j : Fin n) :=
    √(p.1 i j ^ 2 + p.2 i j ^ 2)
  have cont : Continuous mix := by
    dsimp only [mix]
    fun_prop
  by_contra hn
  obtain ⟨U, V, hU, hV, hdu, htv, huv⟩ :=
    isOpen_prod_iff.mp (C.isClosed_allowed.isOpen_compl.preimage cont) d t hn
  obtain ⟨i, f, g, a, b, _, _, hf, hg⟩ := exists_joint_placements hmin hd ht hU hdu hV htv
  have out := huv (a := (fun x y => a * dist (f x) (f y), fun x y => b * dist (g x) (g y)))
    ⟨hf, hg⟩
  exact out (allowed_scaled_pair hmin i f g a b)

/-- A class without ports contains a member with at least two points. Otherwise loop graphs
of arbitrary order have zero mean squared distance under every placement. -/
theorem exists_nontrivial_member_of_not_hasPorts (C : HadamardClass)
    (hn : ¬RotationMap.HasPorts fun i : Member C => i.Y) :
    ∃ i : Member C, Nontrivial i.Y := by
  by_contra! h
  apply hn
  refine ⟨Unit, inferInstance, inferInstance, 0, le_rfl, fun n =>
    ⟨Fin (n + 1), inferInstance, inferInstance, RotationMap.loops _ _, by simp, ?_⟩⟩
  intro i f
  have hd (x y : i.Y) : dist x y = 0 := dist_eq_zero.mpr ((h i).allEq x y)
  simp [hd]

/-- Intermediate step for the pointwise certificate, after Theorem 6.1 of
[OpenAI2026HamiltonianPermanent]. Inside an isometry-invariant Hadamard class
closed under pointed ultralimits and without ports, choose a subclass with the same
properties that is also closed under finite Euclidean products. -/
theorem exists_product_subclass_of_not_hasPorts (M : HadamardClass) (hi : M.IsometryInvariant)
    (hu : M.ClosedUnderUltralimits) (hn : ¬RotationMap.HasPorts fun i : Member M => i.Y) :
    ∃ L : LampClass, L.toHadamardClass ≤ M ∧ L.toHadamardClass.IsometryInvariant ∧
      L.toHadamardClass.ClosedUnderUltralimits := by
  obtain ⟨C, hmin⟩ := exists_minimal_noPorts M hi hu hn
  obtain ⟨i, _⟩ := exists_nontrivial_member_of_not_hasPorts C hmin.1.noPorts
  have prod (κ : Type) [Fintype κ] (Y : κ → Type) [∀ k, MetricSpace (Y k)]
      (hY : ∀ k, C.Mem (Y k)) : C.Mem (PiLp 2 Y) := by
    classical
    let (k : κ) : CompleteCAT0Space (Y k) := C.cat0 _ (hY k)
    apply (mem_iff_finite_tables hmin.1.isometry hmin.1.ultralimits _).mpr
    intro n f
    have block (s : Finset κ) : C.Allowed (fun x y =>
        √(∑ k ∈ s, dist (f x k) (f y k) ^ 2)) := by
      induction s using Finset.induction_on with
      | empty =>
        simpa using (allowed_dist i.mem (fun _ : Fin n => i.ne.some))
      | insert k s hk ih =>
        have add := allowed_l2_pair_of_minimal hmin (allowed_dist (hY k) (fun x => f x k)) ih
        simpa only [sum_insert hk, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] using add
    convert block univ using 1
    funext x y
    exact (Real.sqrt_sq dist_nonneg).symm.trans (congrArg Real.sqrt (dist_sq_eq_sum _ _))
  let L : LampClass := {
    toHadamardClass := C
    pi := prod
    noPorts := hmin.1.noPorts }
  exact ⟨L, hmin.1.le, hmin.1.isometry, hmin.1.ultralimits⟩

end Cslib.CAT0.HadamardClass

namespace Cslib.Probability.LampChart.LampClass

open Real Cslib.Placement

/-- **Lamp placement** [OpenAI2026HamiltonianPermanent, Lemma 7.3] in a product class without
ports: the hypothesis `Cslib.Placement.LampPlacement` of the pointwise certificate holds for the
class, with `c₀ = 1 / (72 * 10 ^ 13)` and `B₀ = 72 * 10 ^ 13`. -/
theorem lampPlacement (M : LampClass) :
    LampPlacement M.Mem (1 / (72 * 10 ^ 13)) (72 * 10 ^ 13) := by
  intro B r d L _ Adj _ c hB hr hd hsymm hcs hconn hc hkraft
  have hlog : logb 2 (Fintype.card (Fin (B * r) → Fin d) : ℝ) = B * (r * logb 2 d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [Real.logb_pow]
    push_cast
    ring
  have hN : 72 * 10 ^ 13 * (r * logb 2 d) ≤
      logb 2 (Fintype.card (Fin (B * r) → Fin d) : ℝ) := by
    rw [hlog]
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hB)
    exact mul_nonneg (Nat.cast_nonneg _)
      (logb_nonneg one_lt_two (by exact_mod_cast one_le_two.trans hd))
  have hne : ∃ u v, Adj u v := by
    let u : (Fin (B * r) → Fin d) × Option L := (fun _ => ⟨0, by omega⟩, none)
    let v : (Fin (B * r) → Fin d) × Option L := (fun _ => ⟨1, by omega⟩, none)
    have huv : u ≠ v := by
      intro he
      have hbr : 0 < B * r := Nat.mul_pos (by omega) hr
      have h := congrArg (fun x => (x.1 ⟨0, hbr⟩).val) he
      exact Nat.zero_ne_one h
    rcases (hconn u v).cases_tail with h | ⟨w, _, hw⟩
    · exact (huv h.symm).elim
    · exact ⟨w, v, hw⟩
  obtain ⟨k, z, hz, hsum⟩ := MarkovChain.Lamp.exists_lampPlacement
    (X := fun i : Member M.toHadamardClass => i.Y) M.noPorts Member.scale Member.prod
    (fun g : Fin (B * r) → Fin d => (g, (none : Option L)))
    (fun _ _ h => (Prod.mk.inj h).1) Adj c hsymm (fun u v _ => hcs u v) hne hc
    (fun u => by linarith [hkraft u]) hN
  refine ⟨k.Y, inferInstance, z, k.mem, hz, ?_⟩
  rw [hlog] at hsum
  convert hsum using 1
  ring

/-- **The lamp sources of a product class without ports**: the class itself, with its finite
`ℓ²` powers, the lamp placement lemma (`lampPlacement`) and its tangent cones
(`Cslib.CAT0.HadamardClass.exists_tangentCone`). -/
@[expose] noncomputable def toLampSources (M : LampClass) : LampSources where
  Mem := M.Mem
  cat0 := M.cat0
  pow := fun Y _ G _ hY => M.pi G (fun _ => Y) fun _ => hY
  c₀ := 1 / (72 * 10 ^ 13)
  c₀_pos := by norm_num
  B₀ := 72 * 10 ^ 13
  lampPlacement := M.lampPlacement
  tangent := fun _ _ hY o => M.exists_tangentCone hY o

end Cslib.Probability.LampChart.LampClass
