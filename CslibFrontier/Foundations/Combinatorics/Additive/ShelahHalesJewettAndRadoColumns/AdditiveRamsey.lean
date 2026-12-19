/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns.HalesJewett
public import Mathlib.Data.Nat.Factorial.Basic

import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Primitive-Recursive Additive Ramsey Hierarchy: van der Waerden, Deuber, Brauer, and Schur

Self-contained, purely finitary, zero-`Real` / zero-`Complex` formalization of the quantitative
additive Ramsey hierarchy built on Shelah's primitive-recursive Hales–Jewett theorem:
van der Waerden's arithmetic progressions (`van_der_waerden_ap`) [VanDerWaerden1927],
the Gallai–Witt multidimensional homothet theorem (`gallai_witt_multidim`) [Witt1952],
Deuber's `(m, p, c)`-sets theorem (`deuber_mpc_monochromatic`) [Deuber1973],
Brauer's common-difference arithmetic progressions (`brauer_common_diff_ap`) [Brauer1928], and
the Folkman–Rado–Sanders / Schur finite-sums theorems with exact two-color Schur sharpness
`S(2) = 5` vs. `4` (`folkman_rado_sanders_and_schur`) [Schur1916].

## Main definitions

* `Cslib.Combinatorics.RamseyAdditive.shelahVDW`,
  `Cslib.Combinatorics.RamseyAdditive.deuberBoundStep`,
  `Cslib.Combinatorics.RamseyAdditive.deuberBound`: explicit primitive-recursive thresholds for
  van der Waerden's theorem and Deuber's `(m, p, c)`-sets.

## Main results

* `Cslib.Combinatorics.RamseyAdditive.van_der_waerden_ap`,
  `Cslib.Combinatorics.RamseyAdditive.gallai_witt_multidim`,
  `Cslib.Combinatorics.RamseyAdditive.deuber_mpc_monochromatic`,
  `Cslib.Combinatorics.RamseyAdditive.brauer_common_diff_ap`,
  `Cslib.Combinatorics.RamseyAdditive.folkman_rado_sanders_and_schur`: primitive-recursive additive
  Ramsey hierarchy and exact Schur threshold `S(2) = 5` vs. `4`.

## References

* [A. Brauer, *Über Sequenzen von Potenzresten*][Brauer1928]
* [W. Deuber, *Partitionen und lineare Gleichungssysteme*][Deuber1973]
* [I. Schur, *Über die Kongruenz `x^m + y^m ≡ z^m (mod p)`*][Schur1916]
* [S. Shelah, *Primitive recursive bounds for van der Waerden numbers*][Shelah1988]
* [B. L. van der Waerden, *Beweis einer Baudetschen Vermutung*][VanDerWaerden1927]
* [E. Witt, *Ein kombinatorischer Satz der Elementargeometrie*][Witt1952]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.RamseyAdditive

open Finset
open scoped BigOperators

/-- Explicit primitive-recursive van der Waerden bound derived from `shelahHJ` ([Shelah1988]). -/
@[expose] def shelahVDW (k r : ℕ) : ℕ := (k - 1) * shelahHJ k r + 1

/-- van der Waerden's arithmetic progression theorem ([VanDerWaerden1927]) with explicit
primitive-recursive bound `shelahVDW k r` ([Shelah1988]): every `r`-coloring of
`Fin (shelahVDW k r)` contains a monochromatic `k`-term arithmetic progression with common
difference `1 ≤ d`. -/
theorem van_der_waerden_ap {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (c : Fin (shelahVDW k r) → Fin r) :
    ∃ (col : Fin r) (a d : ℕ) (hb : ∀ j : Fin k, a + j.val * d < shelahVDW k r),
      1 ≤ d ∧ ∀ j : Fin k, c ⟨a + j.val * d, hb j⟩ = col := by
  set N := shelahHJ k r
  let φ : (Fin N → Fin k) → Fin (shelahVDW k r) := fun w =>
    ⟨∑ i : Fin N, (w i).val, by
      calc (∑ i : Fin N, (w i).val) ≤ ∑ _ : Fin N, (k - 1) :=
            Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (w i).isLt
        _ = N * (k - 1) := by simp
        _ < (k - 1) * N + 1 := by
            rw [Nat.mul_comm]
            exact Nat.lt_succ_self _⟩
  obtain ⟨_, hHJ⟩ := hales_jewett_combLine hk hr
  obtain ⟨col, L, hL, hmono⟩ := hHJ (c ∘ φ)
  obtain ⟨W, f, hWne, hsum⟩ := hL.sum_comp
  let a : ℕ := ∑ i ∈ univ \ W, (f i).val
  let d : ℕ := W.card
  have hsum' : ∀ j : Fin k, (∑ i : Fin N, (L j i).val) = a + j.val * d := fun j => by
    simpa only [a, d, smul_eq_mul, Nat.mul_comm] using hsum Fin.val j
  have hb : ∀ j : Fin k, a + j.val * d < shelahVDW k r := fun j =>
    (hsum' j) ▸ (φ (L j)).isLt
  refine ⟨col, a, d, hb, hWne.card_pos, fun j => ?_⟩
  rw [show (⟨a + j.val * d, hb j⟩ : Fin (shelahVDW k r)) = φ (L j) from Fin.ext (hsum' j).symm]
  exact hmono j

/-- Gallai–Witt multidimensional homothetic-copy theorem ([Witt1952]): for every `m : ℕ`, every
nonempty finite pattern `F : Finset (Fin m → ℕ)`, and every `1 ≤ r`, there exists `N ≥ 1` such
that every `r`-coloring of `[N]^m` contains a monochromatic positive homothet `a + d • F`
(`1 ≤ d`). -/
theorem gallai_witt_multidim {m r : ℕ} (hr : 1 ≤ r) (F : Finset (Fin m → ℕ)) (hF : F.Nonempty) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : (Fin m → Fin N) → Fin r,
      ∃ (col : Fin r) (a : Fin m → ℕ) (d : ℕ)
        (hb : ∀ v ∈ F, ∀ j : Fin m, a j + d * v j < N),
        1 ≤ d ∧ ∀ v (hv : v ∈ F), c (fun j => ⟨a j + d * v j, hb v hv j⟩) = col := by
  let k := F.card
  have e : Fin k ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let B : ℕ := univ.sup fun p : Fin k × Fin m => (e p.1).val p.2
  let H := shelahHJ k r
  let N := B * H + 1
  refine ⟨N, Nat.succ_pos _, fun c => ?_⟩
  let Φ : (Fin H → Fin k) → (Fin m → Fin N) := fun w j =>
    ⟨∑ i : Fin H, (e (w i)).val j, by
      calc (∑ i : Fin H, (e (w i)).val j) ≤ ∑ _ : Fin H, B :=
            Finset.sum_le_sum fun i _ =>
              Finset.le_sup (f := fun p : Fin k × Fin m => (e p.1).val p.2) (mem_univ (w i, j))
        _ = H * B := by simp
        _ < B * H + 1 := by
            rw [Nat.mul_comm]
            exact Nat.lt_succ_self _⟩
  obtain ⟨_, hHJ⟩ := hales_jewett_combLine hF.card_pos hr
  obtain ⟨col, L, hL, hmono⟩ := hHJ (c ∘ Φ)
  obtain ⟨W, f, hWne, hsum⟩ := hL.sum_comp
  let a : Fin m → ℕ := fun j => ∑ i ∈ univ \ W, (e (f i)).val j
  let d : ℕ := W.card
  have hsum' : ∀ (t : Fin k) (j : Fin m),
      (∑ i : Fin H, (e (L t i)).val j) = a j + d * (e t).val j := fun t j => by
    simpa only [a, d, smul_eq_mul] using hsum (fun u => (e u).val j) t
  have hb : ∀ v ∈ F, ∀ j : Fin m, a j + d * v j < N := fun v hv j => by
    let t := e.symm ⟨v, hv⟩
    have het : (e t).val = v := by simp [t]
    rw [← het, ← hsum' t j]
    exact (Φ (L t) j).isLt
  refine ⟨col, a, d, hb, hWne.card_pos, fun v hv => ?_⟩
  let t := e.symm ⟨v, hv⟩
  have hpt : (fun j : Fin m => (⟨a j + d * v j, hb v hv j⟩ : Fin N)) = Φ (L t) := by
    funext j
    apply Fin.ext
    dsimp only [Φ]
    rw [hsum' t j]
    simp [t]
  rw [hpt]
  exact hmono t

/-- Inner color-induction step for Deuber's primitive-recursive `(m, p, c)`-sets bound
([Deuber1973]). -/
@[expose] def deuberBoundStep (m' p c : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => (c + p) * (p + 1) ^ (m' + 2)
  | r' + 2 =>
    let M' := deuberBoundStep m' p c prev (r' + 1)
    let K := max p c * M'
    let L := prev (r' + 2)
    let Q := L.factorial
    let W := shelahVDW (2 * K * Q + 1) ((r' + 2) ^ L)
    c * L * W

/-- Explicit primitive-recursive bound `deuberBound m p c r ≥ 1` for monochromatic `(m, p, c)`-sets
in `{1, …, N}` ([Deuber1973]). -/
@[expose] def deuberBound : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, c, _ => max 1 c
  | m' + 1, p, c, r => deuberBoundStep m' p c (deuberBound m' p c) r

/-- Internal predicate packaging a positive tuple `x` whose `(m, p, c)`-set lies inside `{1, …, N}`
and is monochromatic of color `col₀` under `col`. -/
private def IsMonoMPC {m p c N r : ℕ} (col : Fin N → Fin r) (col₀ : Fin r)
    (x : Fin (m + 1) → ℕ) : Prop :=
  (∀ i : Fin (m + 1), 1 ≤ x i) ∧
  ∀ (i : Fin (m + 1)) (lam : Fin (m + 1) → ℤ),
    (∀ j : Fin (m + 1), j ≤ i → lam j = 0) →
    (∀ j : Fin (m + 1), (lam j).natAbs ≤ p) →
    let val : ℤ := (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m + 1), lam j * (x j : ℤ)
    ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ N),
      0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀

private theorem monoMPC_of_nat {N r : ℕ} {col : Fin N → Fin r} {col₀ : Fin r}
    {val : ℤ} {n : ℕ} (hval : val = (n : ℤ)) (h1 : 1 ≤ n) (h2 : n ≤ N)
    (hcol : col ⟨n - 1, Nat.sub_one_lt_of_le h1 h2⟩ = col₀) :
    ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ N),
      0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  subst hval
  exact ⟨by simpa using h1, by simpa using h2, by positivity, by simpa using hcol⟩

private theorem nat_of_monoMPC {N r : ℕ} {col : Fin N → Fin r} {col₀ : Fin r}
    {val : ℤ} {n : ℕ} (hval : val = (n : ℤ))
    (h : ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ N),
      0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀) :
    ∃ (hpos : 1 ≤ n) (hub : n ≤ N),
      col ⟨n - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  subst hval
  obtain ⟨hpos, hub, _, hcol⟩ := h
  exact ⟨by simpa using hpos, by simpa using hub, by simpa using hcol⟩

private theorem deuberBoundStep_pos {m' p c : ℕ} {prev : ℕ → ℕ}
    (hc : 1 ≤ c) (hprev : ∀ r, 1 ≤ prev r) :
    ∀ r, 1 ≤ deuberBoundStep m' p c prev r
  | 0 => le_rfl
  | 1 => Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos p))
  | r' + 2 => by
    unfold deuberBoundStep
    refine Nat.mul_pos (Nat.mul_pos hc (hprev (r' + 2))) ?_
    unfold shelahVDW
    omega

private theorem deuberBound_pos (m : ℕ) {p c r : ℕ} (hc : 1 ≤ c) :
    1 ≤ deuberBound m p c r := by
  induction m generalizing r with
  | zero => simp [deuberBound]
  | succ m' ih => exact deuberBoundStep_pos hc (fun _ => ih) r

private theorem deuber_mpc_one_color_tail (m' p : ℕ) (i : Fin (m' + 2))
    (lam : Fin (m' + 2) → ℤ) (hzero : ∀ j : Fin (m' + 2), j ≤ i → lam j = 0)
    (hlam : ∀ j : Fin (m' + 2), (lam j).natAbs ≤ p) :
    let x : Fin (m' + 2) → ℕ := fun j => (p + 1) ^ (m' + 1 - j.val)
    (∑ j : Fin (m' + 2), lam j * (x j : ℤ)).natAbs ≤ x i - 1 := by
  intro x
  have htail_sum : (∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), x j) =
      ∑ t ∈ range (m' + 1 - i.val), (p + 1) ^ t :=
    Finset.sum_bij
      (fun j _ => m' + 1 - j.val)
      (fun j hj => mem_range.mpr (by
        have := (mem_filter.mp hj).2
        fin_index))
      (fun j₁ _ j₂ _ h => by fin_index)
      (fun t ht =>
        have ht' := mem_range.mp ht
        ⟨⟨m' + 1 - t, by omega⟩, by
          simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
          omega, by
          dsimp only
          omega⟩)
      (fun _ _ => rfl)
  have hsplit : (∑ j : Fin (m' + 2), lam j * (x j : ℤ)) =
      ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), lam j * (x j : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ fun j => i < j]
    have h0 : (∑ j ∈ univ.filter (fun j : Fin (m' + 2) => ¬ i < j), lam j * (x j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hzero j (not_lt.mp (mem_filter.mp hj).2), zero_mul]
    rw [h0, add_zero]
  rw [hsplit]
  calc (∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), lam j * (x j : ℤ)).natAbs
      ≤ ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), (lam j * (x j : ℤ)).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), p * x j :=
        Finset.sum_le_sum fun j _ => by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_right (x j) (hlam j)
    _ = p * ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), x j := (Finset.mul_sum _ _ _).symm
    _ = x i - 1 := by
        have hg := geom_sum_mul_add p (m' + 1 - i.val)
        rw [htail_sum, mul_comm]
        dsimp only [x]
        omega

private theorem deuber_mpc_one_color (m' : ℕ) {p c : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c)
    (col : Fin (deuberBound (m' + 1) p c 1) → Fin 1) :
    ∃ (col₀ : Fin 1) (x : Fin (m' + 2) → ℕ), IsMonoMPC (p := p) (c := c) col col₀ x := by
  let x : Fin (m' + 2) → ℕ := fun i => (p + 1) ^ (m' + 1 - i.val)
  refine ⟨0, x, fun i => Nat.one_le_pow _ _ (Nat.succ_pos p), fun i lam hzero hlam => ?_⟩
  dsimp only
  set S : ℤ := ∑ j : Fin (m' + 2), lam j * (x j : ℤ)
  have htail : S.natAbs ≤ x i - 1 := deuber_mpc_one_color_tail m' p i lam hzero hlam
  have hxi_pos : 1 ≤ x i := Nat.one_le_pow _ _ (Nat.succ_pos p)
  have hxi_le : x i ≤ (p + 1) ^ (m' + 2) :=
    Nat.pow_le_pow_right (Nat.succ_pos p) (by omega)
  have hS_bd : -((x i - 1 : ℕ) : ℤ) ≤ S ∧ S ≤ ((x i - 1 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq S with h | h <;> omega
  have hval_pos : 0 < (c : ℤ) * (x i : ℤ) + S := by
    have : (x i : ℤ) ≤ (c : ℤ) * (x i : ℤ) := by nlinarith
    omega
  have hval_le : ((c : ℤ) * (x i : ℤ) + S).toNat ≤ deuberBound (m' + 1) p c 1 := by
    have h1 : ((c : ℤ) * (x i : ℤ) + S).toNat ≤ (c + 1) * x i := by
      have hle_xi : ((x i - 1 : ℕ) : ℤ) ≤ (x i : ℤ) := by omega
      have : (c : ℤ) * (x i : ℤ) + S ≤ ((c + 1) * x i : ℕ) := by
        push_cast
        linarith
      omega
    exact h1.trans (Nat.mul_le_mul (by omega) hxi_le)
  have hpos : 1 ≤ ((c : ℤ) * (x i : ℤ) + S).toNat := by omega
  exact ⟨hpos, hval_le, hval_pos, Subsingleton.elim _ _⟩

private theorem deuber_ap_eval_color {m' p c r'' a₀ d L K W : ℕ} (hc : 1 ≤ c)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2))
    (hN_eq : deuberBound (m' + 1) p c (r'' + 2) = c * L * W)
    (ha'W : (a₀ + 1) + 2 * K * L.factorial * d ≤ W)
    {ψ : Fin L → Fin (r'' + 2)}
    (hvdw : ∀ (i : Fin (2 * K * L.factorial + 1)) (y : Fin L),
      col ⟨c * (y.val + 1) * ((a₀ + i.val * d) + 1) - 1, Nat.sub_one_lt_of_le
        (Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos _)) (Nat.succ_pos _))
        (by
          rw [hN_eq]
          have hi : a₀ + i.val * d + 1 ≤ W := by
            have := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp i.isLt)
            omega
          exact Nat.mul_le_mul (Nat.mul_le_mul_left c y.isLt) hi)⟩ = ψ y)
    {y : ℕ} (hy1 : 1 ≤ y) (hyL : y ≤ L) {w : ℤ} (hw : w.natAbs ≤ K) :
    let d₀ : ℕ := (a₀ + 1) + K * L.factorial * d
    let d₁ : ℕ := L.factorial * d
    let val : ℤ := (c : ℤ) * ((y : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ))
    ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c (r'' + 2)),
      0 < val ∧
      col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ =
        ψ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩ := by
  intro d₀ d₁ val
  let Q := L.factorial
  obtain ⟨qy, hQeq⟩ := Nat.dvd_factorial hy1 hyL
  have hqy_le : qy ≤ Q := by
    have : 1 * qy ≤ y * qy := Nat.mul_le_mul_right qy hy1
    omega
  set sZ : ℤ := (K * Q : ℕ) + w * (qy : ℤ)
  have hws : (w * (qy : ℤ)).natAbs ≤ K * Q := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hw hqy_le
  have hsZ_nn : 0 ≤ sZ := by
    rcases Int.natAbs_eq (w * (qy : ℤ)) with h | h <;> omega
  have hs_le : sZ.toNat ≤ 2 * K * Q := by
    have : sZ ≤ ((2 * K * Q : ℕ) : ℤ) := by
      have h2KQ : ((2 * K * Q : ℕ) : ℤ) = (K * Q : ℕ) + (K * Q : ℕ) := by
        push_cast
        ring
      rw [h2KQ]
      rcases Int.natAbs_eq (w * (qy : ℤ)) with h | h <;> omega
    omega
  have hval_eq : val = ((c * y * ((a₀ + 1) + sZ.toNat * d) : ℕ) : ℤ) := by
    have hs_cast : (sZ.toNat : ℤ) = sZ := Int.toNat_of_nonneg hsZ_nn
    have hQ_cast : (Q : ℤ) = (y : ℤ) * (qy : ℤ) := by exact_mod_cast hQeq
    dsimp only [val, d₀, d₁]
    push_cast
    rw [hs_cast]
    dsimp only [sZ]
    push_cast
    rw [hQ_cast]
    ring
  have h2 : c * y * ((a₀ + 1) + sZ.toNat * d) ≤ deuberBound (m' + 1) p c (r'' + 2) := by
    rw [hN_eq]
    have := Nat.mul_le_mul_right d hs_le
    dsimp only [Q] at this
    exact Nat.mul_le_mul (Nat.mul_le_mul_left c hyL) (by omega)
  refine monoMPC_of_nat hval_eq (Nat.mul_pos (Nat.mul_pos hc hy1) (by omega)) h2 ?_
  have heqy := hvdw ⟨sZ.toNat, Nat.lt_succ_of_le hs_le⟩ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩
  have hidx_eq : a₀ + sZ.toNat * d + 1 = (a₀ + 1) + sZ.toNat * d := by omega
  have hy_eq : y - 1 + 1 = y := by omega
  simpa only [hidx_eq, hy_eq] using heqy

private theorem deuber_ap_product_coloring {m' p c r'' : ℕ} (hc : 1 ≤ c)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2)) :
    let M' := deuberBound (m' + 1) p c (r'' + 1)
    let K := max p c * M'
    let L := deuberBound m' p c (r'' + 2)
    let N := deuberBound (m' + 1) p c (r'' + 2)
    ∃ (ψ : Fin L → Fin (r'' + 2)) (d₀ d₁ : ℕ),
      1 ≤ d₀ ∧ 1 ≤ d₁ ∧
      (∀ t : Fin M', 1 ≤ c ^ 2 * (t.val + 1) * d₁ ∧ c ^ 2 * (t.val + 1) * d₁ ≤ N) ∧
      (∀ (y : ℕ) (hy1 : 1 ≤ y) (hyL : y ≤ L) (w : ℤ), w.natAbs ≤ K →
        let val : ℤ := (c : ℤ) * ((y : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ))
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ N),
          0 < val ∧
          col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ =
            ψ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩) := by
  intro M' K L N
  let Q := L.factorial
  let W := shelahVDW (2 * K * Q + 1) ((r'' + 2) ^ L)
  have hN_eq : N = c * L * W := rfl
  have hL_pos : 1 ≤ L := deuberBound_pos m' hc
  let eCol : (Fin L → Fin (r'' + 2)) ≃ Fin ((r'' + 2) ^ L) :=
    Fintype.equivFinOfCardEq (by simp)
  let prodCol : Fin W → Fin ((r'' + 2) ^ L) := fun u =>
    eCol fun y : Fin L =>
      col ⟨c * (y.val + 1) * (u.val + 1) - 1, Nat.sub_one_lt_of_le
        (Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos _)) (Nat.succ_pos _))
        (Nat.mul_le_mul (Nat.mul_le_mul_left c y.isLt) u.isLt)⟩
  obtain ⟨ψ_idx, a₀, d, hbW, hd_pos, hvdw⟩ :=
    van_der_waerden_ap (k := 2 * K * Q + 1) (r := (r'' + 2) ^ L)
      (Nat.succ_pos _) (Nat.one_le_pow _ _ (by omega)) prodCol
  let ψ : Fin L → Fin (r'' + 2) := eCol.symm ψ_idx
  have ha'W : (a₀ + 1) + 2 * K * Q * d ≤ W := by
    have h := hbW ⟨2 * K * Q, Nat.lt_succ_self _⟩
    dsimp only at h
    omega
  let d₀ : ℕ := (a₀ + 1) + K * Q * d
  let d₁ : ℕ := Q * d
  have hd₁_pos : 1 ≤ d₁ := Nat.mul_pos (Nat.factorial_pos L) hd_pos
  have hvdw_pt : ∀ (i : Fin (2 * K * Q + 1)) (y : Fin L),
      col ⟨c * (y.val + 1) * ((a₀ + i.val * d) + 1) - 1, _⟩ = ψ y := fun i y => by
    have hv := congrArg eCol.symm (hvdw i)
    rw [Equiv.symm_apply_apply] at hv
    exact congrFun hv y
  refine ⟨ψ, d₀, d₁, Nat.le_add_right_of_le (Nat.succ_pos a₀), hd₁_pos, fun t => ?_,
    fun y hy1 hyL w hw => deuber_ap_eval_color hc col hN_eq ha'W hvdw_pt hy1 hyL hw⟩
  have hKd₁_lt : K * d₁ < d₀ := by
    have : K * d₁ = K * Q * d := by
      dsimp only [d₁]
      ring
    dsimp only [d₀]
    omega
  have h2 : c ^ 2 * (t.val + 1) * d₁ ≤ c * K * d₁ := by
    calc c ^ 2 * (t.val + 1) * d₁ = c * (c * (t.val + 1)) * d₁ := by ring
      _ ≤ c * (max p c * M') * d₁ :=
        Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_left c (Nat.mul_le_mul (le_max_right p c) t.isLt))
  have h4 : c * d₀ ≤ N := by
    rw [hN_eq]
    have hd0W : d₀ ≤ W := by
      have : K * Q * d ≤ 2 * K * Q * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_left K (by decide)))
      dsimp only [d₀]
      omega
    calc c * d₀ = c * 1 * d₀ := by ring
      _ ≤ c * L * W := Nat.mul_le_mul (Nat.mul_le_mul_left c hL_pos) hd0W
  have h3 : c * K * d₁ ≤ c * d₀ := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c hKd₁_lt.le
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hc) (Nat.succ_pos _)) hd₁_pos,
    h2.trans (h3.trans h4)⟩

private theorem deuber_mpc_step_hit {m' p c r'' d₀ d₁ : ℕ} (hc : 1 ≤ c)
    (hd₀_pos : 1 ≤ d₀) (hd₁_pos : 1 ≤ d₁)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2))
    {ψ : Fin (deuberBound m' p c (r'' + 2)) → Fin (r'' + 2)} {col₀ : Fin (r'' + 2)}
    {z : Fin (m' + 1) → ℕ} (hz_mpc : IsMonoMPC (p := p) (c := c) ψ col₀ z)
    (hkey : ∀ (y : ℕ) (hy1 : 1 ≤ y) (hyL : y ≤ deuberBound m' p c (r'' + 2)) (w : ℤ)
      (_ : w.natAbs ≤ max p c * deuberBound (m' + 1) p c (r'' + 1)),
      let val : ℤ := (c : ℤ) * ((y : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ))
      ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c (r'' + 2)),
        0 < val ∧
        col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ =
          ψ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩)
    {t : Fin (deuberBound (m' + 1) p c (r'' + 1))}
    (ht_bound : 1 ≤ c ^ 2 * (t.val + 1) * d₁ ∧
      c ^ 2 * (t.val + 1) * d₁ ≤ deuberBound (m' + 1) p c (r'' + 2))
    (ht_col : col ⟨c ^ 2 * (t.val + 1) * d₁ - 1,
      Nat.sub_one_lt_of_le ht_bound.1 ht_bound.2⟩ = col₀) :
    ∃ x : Fin (m' + 2) → ℕ, IsMonoMPC (p := p) (c := c) col col₀ x := by
  let x : Fin (m' + 2) → ℕ :=
    Fin.snoc (fun i : Fin (m' + 1) => c * z i * d₀) (c * (t.val + 1) * d₁)
  refine ⟨x, ?_, fun i lam hzero hlam => ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · simp only [x, Fin.snoc_last]
      exact Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos _)) hd₁_pos
    · simp only [x, Fin.snoc_castSucc]
      exact Nat.mul_pos (Nat.mul_pos hc (hz_mpc.1 i₀)) hd₀_pos
  · revert hzero
    refine Fin.lastCases (fun hzero => ?_) (fun i₀ hzero => ?_) i
    · have hval : (c : ℤ) * (x (Fin.last (m' + 1)) : ℤ) +
          ∑ j : Fin (m' + 2), lam j * (x j : ℤ) = ((c ^ 2 * (t.val + 1) * d₁ : ℕ) : ℤ) := by
        rw [Finset.sum_eq_zero fun j _ => by rw [hzero j (Fin.le_last j), zero_mul], add_zero]
        simp only [x, Fin.snoc_last]
        push_cast
        ring
      exact monoMPC_of_nat hval ht_bound.1 ht_bound.2 ht_col
    · let lam₀ : Fin (m' + 1) → ℤ := fun j => lam j.castSucc
      obtain ⟨hy_pos, hy_ub, hy_gt, hy_col⟩ :=
        hz_mpc.2 i₀ lam₀ (fun j hj => hzero j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj))
          (fun j => hlam j.castSucc)
      set yZ : ℤ := (c : ℤ) * (z i₀ : ℤ) + ∑ j : Fin (m' + 1), lam₀ j * (z j : ℤ)
      let w : ℤ := lam (Fin.last (m' + 1)) * ((t.val + 1 : ℕ) : ℤ)
      have hw_le : w.natAbs ≤ max p c * deuberBound (m' + 1) p c (r'' + 1) := by
        dsimp only [w]
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul ((hlam _).trans (le_max_left p c)) t.isLt
      obtain ⟨hv_pos, hv_ub, hv_gt, hv_col⟩ := hkey yZ.toNat hy_pos hy_ub w hw_le
      have hval_eq : (c : ℤ) * (x i₀.castSucc : ℤ) + ∑ j : Fin (m' + 2), lam j * (x j : ℤ) =
          (c : ℤ) * ((yZ.toNat : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ)) := by
        rw [Fin.sum_univ_castSucc, Int.toNat_of_nonneg hy_gt.le]
        simp only [x, Fin.snoc_castSucc, Fin.snoc_last, yZ, lam₀, w]
        push_cast
        sum_ring
      dsimp only
      simp only [hval_eq]
      exact ⟨hv_pos, hv_ub, hv_gt, hv_col.trans hy_col⟩

private theorem deuber_mpc_step_miss {m' p c r'' d₁ : ℕ} (hc : 1 ≤ c) (hd₁_pos : 1 ≤ d₁)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2))
    (col₀ : Fin (r'' + 2))
    (ht_bound : ∀ t : Fin (deuberBound (m' + 1) p c (r'' + 1)),
      1 ≤ c ^ 2 * (t.val + 1) * d₁ ∧
      c ^ 2 * (t.val + 1) * d₁ ≤ deuberBound (m' + 1) p c (r'' + 2))
    (hcase : ∀ t : Fin (deuberBound (m' + 1) p c (r'' + 1)),
      col ⟨c ^ 2 * (t.val + 1) * d₁ - 1,
        Nat.sub_one_lt_of_le (ht_bound t).1 (ht_bound t).2⟩ ≠ col₀)
    (ih_r : ∀ col' : Fin (deuberBound (m' + 1) p c (r'' + 1)) → Fin (r'' + 1),
      ∃ (col₁ : Fin (r'' + 1)) (x' : Fin (m' + 2) → ℕ),
        IsMonoMPC (p := p) (c := c) col' col₁ x') :
    ∃ (colStar : Fin (r'' + 2)) (x : Fin (m' + 2) → ℕ),
      IsMonoMPC (p := p) (c := c) col colStar x := by
  choose col' hcol' using fun t => Fin.exists_succAbove_eq (hcase t)
  obtain ⟨col₁, x', hx'_pos, hx'_mpc⟩ := ih_r col'
  let x : Fin (m' + 2) → ℕ := fun i => c ^ 2 * d₁ * x' i
  refine ⟨col₀.succAbove col₁, x,
    fun i => Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hc) hd₁_pos) (hx'_pos i),
    fun i lam hzero hlam => ?_⟩
  obtain ⟨hv'_pos, hv'_ub, hv'_gt, hv'_col⟩ := hx'_mpc i lam hzero hlam
  set v' : ℤ := (c : ℤ) * (x' i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x' j : ℤ)
  let t : Fin (deuberBound (m' + 1) p c (r'' + 1)) :=
    ⟨v'.toNat - 1, Nat.sub_one_lt_of_le hv'_pos hv'_ub⟩
  have hval_eq : (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x j : ℤ) =
      ((c ^ 2 * (t.val + 1) * d₁ : ℕ) : ℤ) := by
    have ht_val : t.val + 1 = v'.toNat := Nat.sub_add_cancel hv'_pos
    rw [ht_val]
    push_cast
    rw [Int.toNat_of_nonneg hv'_gt.le]
    dsimp only [v', x]
    push_cast
    sum_ring
  exact monoMPC_of_nat hval_eq (ht_bound t).1 (ht_bound t).2
    ((hcol' t).symm.trans (congrArg col₀.succAbove hv'_col))

/-- Deuber's `(m, p, c)`-sets theorem ([Deuber1973]) with explicit primitive-recursive bound
`deuberBound m p c r`: every `r`-coloring of `{1, …, deuberBound m p c r}` admits a positive tuple
`x : Fin (m + 1) → ℕ` whose entire `(m, p, c)`-set lies in `{1, …, deuberBound m p c r}` and is
monochromatic. -/
theorem deuber_mpc_monochromatic (m : ℕ) {p c r : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c) (hr : 1 ≤ r)
    (col : Fin (deuberBound m p c r) → Fin r) :
    ∃ (col₀ : Fin r) (x : Fin (m + 1) → ℕ),
      (∀ i : Fin (m + 1), 1 ≤ x i) ∧
      ∀ (i : Fin (m + 1)) (lam : Fin (m + 1) → ℤ),
        (∀ j : Fin (m + 1), j ≤ i → lam j = 0) →
        (∀ j : Fin (m + 1), (lam j).natAbs ≤ p) →
        let val : ℤ := (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m + 1), lam j * (x j : ℤ)
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound m p c r),
          0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  change ∃ (col₀ : Fin r) (x : Fin (m + 1) → ℕ), IsMonoMPC (p := p) (c := c) col col₀ x
  revert col
  induction m generalizing r with
  | zero =>
    intro col
    have hdb : deuberBound 0 p c r = c := by simp [deuberBound, max_eq_right hc]
    refine ⟨col ⟨c - 1, by omega⟩, fun _ => 1, fun _ => le_rfl, fun i lam hzero _ => ?_⟩
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hsum0 : (∑ j : Fin 1, lam j * (1 : ℤ)) = 0 := by simp [hzero 0 (by rw [hi0])]
    exact monoMPC_of_nat (n := c) (by simpa using hsum0) hc (by omega) rfl
  | succ m' ih_m =>
    induction r with
    | zero => omega
    | succ r' ih_r =>
      cases r' with
      | zero => exact deuber_mpc_one_color m' hp hc
      | succ r'' =>
        intro col
        obtain ⟨ψ, d₀, d₁, hd₀_pos, hd₁_pos, ht_bound, hkey⟩ := deuber_ap_product_coloring hc col
        obtain ⟨col₀, z, hz_mpc⟩ := ih_m (by omega : 1 ≤ r'' + 2) ψ
        by_cases hcase : ∃ t : Fin (deuberBound (m' + 1) p c (r'' + 1)),
            col ⟨c ^ 2 * (t.val + 1) * d₁ - 1,
              Nat.sub_one_lt_of_le (ht_bound t).1 (ht_bound t).2⟩ = col₀
        · rcases hcase with ⟨t, ht_col⟩
          obtain ⟨x, hx_mpc⟩ :=
            deuber_mpc_step_hit hc hd₀_pos hd₁_pos col hz_mpc hkey (ht_bound t) ht_col
          exact ⟨col₀, x, hx_mpc⟩
        · push Not at hcase
          exact deuber_mpc_step_miss hc hd₁_pos col col₀ ht_bound hcase (ih_r (Nat.succ_pos r''))

/-- Brauer's strengthened common-difference arithmetic progression theorem ([Brauer1928]): every
`r`-coloring of `Fin (deuberBound 1 k 1 r + 1)` admits `1 ≤ a, 1 ≤ d` with `a + k * d < N` such
that `d, a, a + d, …, a + k * d` all share a single color. -/
theorem brauer_common_diff_ap {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let N := deuberBound 1 k 1 r + 1
    ∀ c : Fin N → Fin r,
      ∃ (col : Fin r) (a d : ℕ) (hd : d < N) (hb : a + k * d < N),
        1 ≤ a ∧ 1 ≤ d ∧ c ⟨d, hd⟩ = col ∧
        ∀ (j : ℕ) (hj : j ≤ k),
          c ⟨a + j * d,
            lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) a) hb⟩ = col := by
  intro N c
  let col : Fin (deuberBound 1 k 1 r) → Fin r := fun u => c ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩
  obtain ⟨col₀, x, hx_pos, hx_mpc⟩ := deuber_mpc_monochromatic 1 hk le_rfl hr col
  let a := x 0
  let d := x 1
  obtain ⟨hd_pos, hd_ub, hd_col⟩ := nat_of_monoMPC (n := d) (by simp [d])
    (hx_mpc 1 (fun _ => 0) (fun _ _ => rfl) (fun _ => by simp))
  have hterm : ∀ j ≤ k,
      ∃ hub : a + j * d ≤ deuberBound 1 k 1 r,
        c ⟨a + j * d, Nat.lt_succ_of_le hub⟩ = col₀ := fun j hj => by
    let lam : Fin 2 → ℤ := fun t => if t = 1 then (j : ℤ) else 0
    obtain ⟨hpos', hub', hcol⟩ := nat_of_monoMPC (n := a + j * d) (by simp [lam, a, d])
      (hx_mpc 0 lam (fun t ht => by
        have ht0 : t = 0 := Fin.ext (Nat.le_zero.mp ht)
        subst ht0
        rfl) (fun t => by
        fin_cases t
        · simp [lam]
        · simpa [lam] using hj))
    refine ⟨hub', ?_⟩
    simpa only [col, Nat.sub_add_cancel hpos'] using hcol
  obtain ⟨hbk_le, _⟩ := hterm k le_rfl
  refine ⟨col₀, a, d, Nat.lt_succ_of_le hd_ub, Nat.lt_succ_of_le hbk_le, hx_pos 0, hx_pos 1, ?_,
    fun j hj => (hterm j hj).2⟩
  simpa only [col, Nat.sub_add_cancel hd_pos] using hd_col

private theorem folkman_rado_sanders {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
      ∃ (col₀ : Fin r) (x : Fin m → ℕ),
        (∀ i : Fin m, 1 ≤ x i) ∧
        StrictAnti x ∧
        (∑ i : Fin m, x i ≤ N) ∧
        ∀ S : Finset (Fin m), S.Nonempty →
          ∃ (hpos : 1 ≤ ∑ i ∈ S, x i) (hub : ∑ i ∈ S, x i ≤ N),
            col ⟨(∑ i ∈ S, x i) - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  cases m with
  | zero => omega
  | succ m' =>
    refine ⟨deuberBound m' 1 1 r, deuberBound_pos m' le_rfl, fun col => ?_⟩
    obtain ⟨col₀, x, hx_pos, hx_mpc⟩ := deuber_mpc_monochromatic m' le_rfl le_rfl hr col
    have hx_anti : StrictAnti x := fun i j hij => by
      let lam : Fin (m' + 1) → ℤ := fun k => if k = j then -1 else 0
      obtain ⟨_, _, hval_pos, _⟩ := hx_mpc i lam
        (fun k hk => by simp [lam, ne_of_lt (lt_of_le_of_lt hk hij)])
        (fun k => by
          dsimp only [lam]
          split_ifs <;> decide)
      have hsum : (∑ k : Fin (m' + 1), lam k * (x k : ℤ)) = -(x j : ℤ) := by
        simp [lam]
      rw [hsum, Nat.cast_one, one_mul] at hval_pos
      omega
    have hS_col : ∀ S : Finset (Fin (m' + 1)), S.Nonempty →
        ∃ (hpos : 1 ≤ ∑ i ∈ S, x i) (hub : ∑ i ∈ S, x i ≤ deuberBound m' 1 1 r),
          col ⟨(∑ i ∈ S, x i) - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := fun S hS => by
      let i₀ := S.min' hS
      let lam : Fin (m' + 1) → ℤ := fun j => if i₀ < j ∧ j ∈ S then 1 else 0
      have hval : ((1 : ℕ) : ℤ) * (x i₀ : ℤ) + ∑ j : Fin (m' + 1), lam j * (x j : ℤ) =
          ((∑ j ∈ S, x j : ℕ) : ℤ) := by
        rw [Nat.cast_one, one_mul, Nat.cast_sum,
          ← Finset.add_sum_erase S (fun j => (x j : ℤ)) (S.min'_mem hS)]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ (S.erase i₀))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hlt : i₀ < j := lt_of_le_of_ne (S.min'_le j (mem_erase.mp hj).2)
            (mem_erase.mp hj).1.symm
          simp [lam, hlt, (mem_erase.mp hj).2]
        · intro j _ hj_not
          have : ¬ (i₀ < j ∧ j ∈ S) := fun ⟨hlt, hjS⟩ =>
            hj_not (mem_erase.mpr ⟨ne_of_gt hlt, hjS⟩)
          simp [lam, this]
      exact nat_of_monoMPC hval (hx_mpc i₀ lam
        (fun j hj => by
          dsimp only [lam]
          rw [ite_eq_right fun h => not_lt.mpr hj h.1])
        (fun j => by
          dsimp only [lam]
          split_ifs <;> decide))
    obtain ⟨_, huniv_ub, _⟩ := hS_col univ ⟨⟨0, Nat.succ_pos m'⟩, mem_univ _⟩
    exact ⟨col₀, x, hx_pos, hx_anti, huniv_ub, hS_col⟩

/-- Internal predicate packaging a monochromatic Schur triple `x + y = z` inside `{1, …, N}`. -/
private def HasMonoSchur {N r : ℕ} (col : Fin N → Fin r) : Prop :=
  ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ N),
    col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
      col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
    col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
      col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩

private theorem schur_of_frs {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r, HasMonoSchur col := by
  obtain ⟨N, hN, hcol⟩ := folkman_rado_sanders (m := 2) (by decide) hr
  refine ⟨N, hN, fun col => ?_⟩
  obtain ⟨col₀, x, hx_pos, _, _, hS⟩ := hcol col
  obtain ⟨_, _, hc0⟩ := hS {0} (singleton_nonempty 0)
  obtain ⟨_, _, hc1⟩ := hS {1} (singleton_nonempty 1)
  obtain ⟨_, h01u, hc01⟩ := hS {0, 1} ⟨0, by simp⟩
  have hsum01 : (∑ i ∈ ({0, 1} : Finset (Fin 2)), x i) = x 0 + x 1 := Finset.sum_pair (by decide)
  have h01_ub : x 0 + x 1 ≤ N := hsum01 ▸ h01u
  have hc0' : col ⟨x 0 - 1, Nat.sub_one_lt_of_le (hx_pos 0)
      (Nat.le_trans (Nat.le_add_right (x 0) (x 1)) h01_ub)⟩ = col₀ := by
    simpa using hc0
  have hc1' : col ⟨x 1 - 1, Nat.sub_one_lt_of_le (hx_pos 1)
      (Nat.le_trans (Nat.le_add_left (x 1) (x 0)) h01_ub)⟩ = col₀ := by
    simpa using hc1
  have hc01' : col ⟨x 0 + x 1 - 1, Nat.sub_one_lt_of_le
      (Nat.le_trans (hx_pos 0) (Nat.le_add_right (x 0) (x 1))) h01_ub⟩ = col₀ := by
    simpa [hsum01] using hc01
  exact ⟨x 0, x 1, hx_pos 0, hx_pos 1, h01_ub, hc0'.trans hc1'.symm, hc0'.trans hc01'.symm⟩

private theorem schur_two_color_five (col : Fin 5 → Fin 2) : HasMonoSchur col := by
  have hcase : ∀ (c0 c1 : Fin 2), c0 ≠ c1 → col 0 = c0 → HasMonoSchur col := by
    intro c0 c1 hne hc0
    have hdich : ∀ z : Fin 2, z = c0 ∨ z = c1 := fun z => by
      fin_cases c0 <;> fin_cases c1 <;> fin_cases z <;> simp_all
    rcases hdich (col 1) with hc1 | hc1
    · exact ⟨1, 1, by decide, by decide, by decide, rfl, hc0.trans hc1.symm⟩
    · rcases hdich (col 3) with hc3 | hc3
      · rcases hdich (col 2) with hc2 | hc2
        · exact ⟨1, 3, by decide, by decide, by decide, hc0.trans hc2.symm, hc0.trans hc3.symm⟩
        · rcases hdich (col 4) with hc4 | hc4
          · exact ⟨1, 4, by decide, by decide, by decide, hc0.trans hc3.symm, hc0.trans hc4.symm⟩
          · exact ⟨2, 3, by decide, by decide, by decide, hc1.trans hc2.symm, hc1.trans hc4.symm⟩
      · exact ⟨2, 2, by decide, by decide, by decide, rfl, hc1.trans hc3.symm⟩
  have h01 : col 0 = 0 ∨ col 0 = 1 := by
    generalize col 0 = z
    fin_cases z <;> simp
  rcases h01 with h | h
  · exact hcase 0 1 (by decide) h
  · exact hcase 1 0 (by decide) h

private theorem schur_two_color_four : ∃ col : Fin 4 → Fin 2, ¬ HasMonoSchur col := by
  refine ⟨![0, 1, 1, 0], ?_⟩
  rintro ⟨x, y, hx, hy, hxy, h1, h2⟩
  have hcases : (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨ (x = 2 ∧ y = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp_all

/-- Folkman–Rado–Sanders finite-sums theorem (with strictly decreasing, hence distinct, positive
generators `StrictAnti x`) and Schur's theorem ([Schur1916]), together with the exact two-color
Schur threshold `S(2) = 5` versus the monochromatic-sum-free coloring on `{1, …, 4}`. -/
theorem folkman_rado_sanders_and_schur :
    (∀ {m r : ℕ}, 1 ≤ m → 1 ≤ r →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
        ∃ (col₀ : Fin r) (x : Fin m → ℕ),
          (∀ i : Fin m, 1 ≤ x i) ∧
          StrictAnti x ∧
          (∑ i : Fin m, x i ≤ N) ∧
          ∀ S : Finset (Fin m), S.Nonempty →
            ∃ (hpos : 1 ≤ ∑ i ∈ S, x i) (hub : ∑ i ∈ S, x i ≤ N),
              col ⟨(∑ i ∈ S, x i) - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
      ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ N),
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩) ∧
    ((∀ col : Fin 5 → Fin 2, ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 5),
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩) ∧
      ∃ col : Fin 4 → Fin 2, ∀ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 4),
        ¬ (col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
            col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
          col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
            col ⟨x + y - 1,
              Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩)) := by
  refine ⟨@folkman_rado_sanders, @schur_of_frs, schur_two_color_five, ?_⟩
  obtain ⟨col, hcol⟩ := schur_two_color_four
  exact ⟨col, fun x y hx hy hxy h => hcol ⟨x, y, hx, hy, hxy, h⟩⟩

end Cslib.Combinatorics.RamseyAdditive
