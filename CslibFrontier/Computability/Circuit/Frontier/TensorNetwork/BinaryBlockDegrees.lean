/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPhysicalSteps
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalEnergy
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorBlockEnergy

/-!
# Degree choices for one binary compressor block

The physical contraction factor `ρ` and the refresh multiplier fix the number `s` of
shrinking steps in a block. The degrees of the block are then chosen one at a time: each output
exponent is large enough that every supply edge of the previous step gets a slot and that the
physical energy bound of
`Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder.exists_physical_rate` holds. The
last exponent fixes the port graph, and with it the coefficient field in which every step
expands. This is the choice of block length and degrees in the proof of the compressor theorem
[OpenAI2026EuclideanSpectrum, `build/compressor.tex`, lines 514–526].

## Main results

* `Cslib.Circuits.Frontier.ShrinkPacking.exists_binary_block_degrees`: under the ports
  hypothesis, a shrinking grid, a block length, a degree schedule, a port graph and energy
  constants such that the leading energy multipliers of the block compose to at most one quarter
  and the block divides positions by more than two.

## References

* [OpenAI2026EuclideanSpectrum], proof of Theorem “Iterated compression”,
  `build/compressor.tex` lines 514–526.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open PartyTensor Geometry.BundleOrder Finset

/-- A nonempty block divides positions by more than two. -/
private theorem two_lt_divisor {js : List ℕ} (h : js ≠ []) : 2 < BinaryLane.divisor js := by
  obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil h
  have hp : 2 ^ 2 ≤ 2 ^ (2 * 2 ^ j + 1) :=
    Nat.pow_le_pow_right two_pos (by have := Nat.one_le_two_pow (n := j); omega)
  rw [BinaryLane.divisor]
  exact (by norm_num : 2 < 2 ^ 2) |>.trans_le (hp.trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (BinaryLane.divisor_pos js))))

/-- Choose a chain starting at the restored degree. At every link the actual padded
graphs satisfy the physical bound and every supply edge gets at least one slot. -/
private theorem choose_degrees (rate : ℚ) (A : ℕ) (ρ : ℝ) (k : ℕ)
    (threshold : ∀ d : ℕ, ∃ t : ℕ, ∀ j ≥ t, ∃ C : ℝ, 0 ≤ C ∧
      PhysicalBound rate A ρ C d j) :
    ∃ degree : ℕ → ℕ, degree 0 = k ∧ ∀ i, 3 ≤ degree (i + 1) ∧
      let d := 2 ^ degree i
      let j := degree (i + 1)
      (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e) ∧
      ∃ C : ℝ, 0 ≤ C ∧ PhysicalBound rate A ρ C d j := by
  have next (i : ℕ) :
      ∃ j : ℕ, 3 ≤ j ∧
        (∀ e, 0 < slotCount (2 ^ (2 * 2 ^ i + 1) * 2 ^ i) (2 ^ i) (2 ^ j) e) ∧
        ∃ C : ℝ, 0 ≤ C ∧ PhysicalBound rate A ρ C (2 ^ i) j := by
    let d := 2 ^ i
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨a, ha⟩ := threshold d
    obtain ⟨b, hb⟩ := exists_output_exponent
      (K := 2 ^ (2 * d + 1) * d) (by positivity) hd (δ := 1 / 2) (by norm_num)
    let j := max 3 (max a b)
    refine ⟨j, le_max_left .., fun e => (hb j ?_ 1 zero_lt_one e).2.1, ha j ?_⟩ <;>
      dsimp [j] <;> omega
  choose f hf using next
  let degree (i : ℕ) : ℕ := Nat.rec k (fun _ x => f x) i
  exact ⟨degree, rfl, fun i => hf (degree i)⟩

/-- Under the ports hypothesis there are a shrinking grid, a block length `s`, a
degree schedule `degree` and a port graph `G` with the following properties. The restored
degree `2 ^ degree 0` holds the external and expander slots. The refresh multiplier times
`ρ ^ s` is at most one quarter, and the block divides positions by more than two. At each of
the `s` shrinking steps every supply edge gets a slot and the physical energy bound holds with
the common constant `C`. Finally `G` has no loops and supports the joint shrinking and refresh
expansions. -/
theorem exists_binary_block_degrees {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (h : HasPorts 𝕜) :
    ∃ (S : ShrinkGrid 𝕜) (D : Type) (_ : Fintype D)
      (_ : DecidableEq D) (i₀ : D) (s : ℕ) (degree : ℕ → ℕ) (γ H ρ C : ℝ),
      0 < S.resolution ∧ 0 < S.power ∧ (∀ z, (S.shape z).count ≤ 2 ^ S.power) ∧
      1 + Fintype.card D ≤ 2 ^ degree 0 ∧
      0 < γ ∧ 0 < ρ ∧ ρ < 1 ∧ ((2 ^ degree 0 : ℕ) + 2 * H) * ρ ^ s ≤ 1 / 4 ∧
      2 < BinaryLane.divisor ((List.range s).map degree) ∧ 0 ≤ C ∧
      (∀ i < s,
        let d := 2 ^ degree i
        let j := degree (i + 1)
        (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e) ∧
          PhysicalBound S.rate S.allowance ρ C d j) ∧
      ∃ G : RotationMap (Fin (2 ^ degree s)) D,
        (∀ j i, G.neighbor j i ≠ j) ∧ HasJointSteps 𝒯 S G i₀ γ H (2 ^ degree 0) := by
  obtain ⟨S, hB, hp, hhi, hsize, D, _, _, i₀, -, k, γ, H,
    -, -, hfit, hγ, hH, ports⟩ := exists_binary_joint_family 𝒯 h
  obtain ⟨ρ, hρ, hr, threshold⟩ := exists_physical_rate S.rate hhi
  have hHpos : 0 < H := by rw [hH]; positivity
  obtain ⟨s, hs, hblock⟩ := Compressor.exists_quarter_block hρ.le hr
    (show 0 < ((2 ^ k : ℕ) : ℝ) + 2 * H by positivity)
  obtain ⟨degree, h₀, chain⟩ := choose_degrees S.rate S.allowance ρ k (threshold S.allowance)
  choose cost cost_nonneg bound using fun i => (chain i).2.2
  let C := ∑ i ∈ range s, cost i
  have hC : 0 ≤ C := sum_nonneg (fun i _ => cost_nonneg i)
  have hdiv : 2 < BinaryLane.divisor ((List.range s).map degree) :=
    two_lt_divisor (by simpa using hs.ne')
  refine ⟨S, D, ‹Fintype D›, ‹DecidableEq D›, i₀, s, degree, γ, H, ρ, C, hB, hp, hsize,
    h₀ ▸ hfit, hγ, hρ, hr, h₀ ▸ hblock, hdiv, hC, ?_, ?_⟩
  · intro i hi
    exact ⟨(chain i).2.1, PhysicalBound.mono (bound i) (single_le_sum (fun j _ => cost_nonneg j)
      (mem_range.mpr hi))⟩
  have hlast : 3 ≤ degree s := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    exact (chain i).1
  obtain ⟨r, he⟩ : ∃ r, degree s = r + 3 := ⟨degree s - 3, by omega⟩
  rw [he, h₀]
  obtain ⟨G, -, nl, joint⟩ := ports r
  exact ⟨G, nl, joint⟩

end Cslib.Circuits.Frontier.ShrinkPacking
