/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Fin.Prefix
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sharp Detectability Lemma (Anshu–Arad–Vidick 2016)

This module formalizes the **Anshu–Arad–Vidick (2016) Sharp Detectability Lemma**
([AnshuAradVidick2016], Lemma 2, sharpening [AharonovAradLandauVazirani2009]) for an arbitrary
layered projector Hamiltonian `H = ∑_{i=0}^{m-1} Q_i` on a complex Hilbert space `H`.

Given `m` orthogonal projections `Q_i : H →L[ℂ] H` partitioned into `g` commuting layers
(`LayeredProjectorHamiltonian`), define the layer projections `Π_r = ∏_{i ∈ L_r} (I - Q_i)` and
the detectability operator `DL(H) = Π_{g-1} ⋯ Π_0`.

1. **Greedy layer coloring** (`exists_layerColoring_of_conflictDegree_lt`): any family of
   operators whose non-commutation graph has maximum degree strictly less than `g` admits a
   `g`-layer commuting partition.
2. **Sharp AAV16 energy-drop and spectral-norm bounds** (`energy_dlOp_le`,
   `detectability_lemma_aav16`, `detectability_lemma_aav16_of_gap`,
   `detectability_lemma_aav16_norm`, `detectability_lemma_aav16_pow_norm`): if every `Q_i` fails
   to commute with at most `d` other projectors `Q_j`, then every state `ψ` satisfies
   `⟨DL(H) ψ, H (DL(H) ψ)⟩ ≤ d² (‖ψ‖² - ‖DL(H) ψ‖²)`. Consequently, for a frustration-free
   Hamiltonian with spectral gap `γ ≥ 0` on `(groundSubspace)ᗮ` and `0 < d`,
   `‖DL(H)^ℓ - Π_GS‖ ≤ (γ / d² + 1)^{-ℓ / 2}` for every `ℓ : ℕ`.
3. **Sharp converse disturbance bounds** (`detectability_lemma_converse`,
   `norm_sq_sub_norm_sq_dlOp_le_sqrt`, `norm_sq_sub_norm_sq_dlOp_le_linear`): sharp bounds
   `‖(I - DL(H)) ψ‖² ≤ energy(ψ)`, `‖ψ‖² - ‖DL(H) ψ‖² ≤ 2 ‖ψ‖ √(energy(ψ))`, and
   `‖ψ‖² - ‖DL(H) ψ‖² ≤ (g (g + 1) / 2) · energy(ψ)`.

## Main definitions

* `Cslib.Quantum.LayeredProjectorHamiltonian`: `m` orthogonal projections partitioned into `g`
  commuting layers on a complex Hilbert space.
* `Cslib.Quantum.LayeredProjectorHamiltonian.hamOp`, `.energy`: the Hamiltonian `∑ i, Q i` and
  its expectation value `Re ⟪ψ, H ψ⟫`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.layerProj`, `.dlOp`: layer projections
  `Π_r = ∏_{i ∈ L_r} (I - Q_i)` and the detectability operator `DL(H) = Π_{g-1} ⋯ Π_0`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.groundSubspace`, `.gsProj`: the frustration-free
  ground subspace `⋂ i, ker(Q i)` and its orthogonal projection.

## Main results

* `Cslib.Quantum.exists_layerColoring_of_conflictDegree_lt`: greedy `g`-layer coloring from
  conflict degree `< g`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.energy_dlOp_le`: exact AAV16 energy-drop inequality
  `energy (dlOp ψ) ≤ d² (‖ψ‖² - ‖dlOp ψ‖²)`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_aav16`,
  `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_aav16_norm`,
  `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_aav16_pow_norm`: AAV16 sharp
  detectability bounds ([AnshuAradVidick2016], Lemma 2).
* `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_converse`: sharp converse
  disturbance bound `‖(1 - dlOp) ψ‖² ≤ energy ψ`.

## References

* [D. Aharonov, I. Arad, Z. Landau, U. Vazirani, *The Detectability Lemma and Quantum Gap
  Amplification*][AharonovAradLandauVazirani2009].
* [A. Anshu, I. Arad, T. Vidick, *Simple Proof of the Detectability Lemma and Spectral Gap
  Amplification*][AnshuAradVidick2016], Lemma 2.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped InnerProductSpace

/-! ### Elementary orthogonal-projection helpers -/

section OrthoProjHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem one_sub_isIdemp {P : H →L[ℂ] H} (hId : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hId, sub_self, sub_zero]

private theorem proj_mul_one_sub {P : H →L[ℂ] H} (hId : P * P = P) :
    P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hId, sub_self]

private theorem comm_one_sub_right {A B : H →L[ℂ] H} (h : A * B = B * A) :
    A * (1 - B) = (1 - B) * A := by
  rw [mul_sub, sub_mul, mul_one, one_mul, h]

private theorem comm_one_sub_both {A B : H →L[ℂ] H} (h : A * B = B * A) :
    (1 - A) * (1 - B) = (1 - B) * (1 - A) :=
  comm_one_sub_right (comm_one_sub_right h.symm).symm

private theorem listProd_comm_left {A : H →L[ℂ] H} {L : List (H →L[ℂ] H)}
    (hcomm : ∀ B ∈ L, A * B = B * A) : A * L.prod = L.prod * A := by
  induction L with
  | nil => simp only [List.prod_nil, mul_one, one_mul]
  | cons B bs ih =>
    rw [List.prod_cons, ← mul_assoc, hcomm B List.mem_cons_self, mul_assoc,
      ih fun C hC => hcomm C (List.mem_cons_of_mem B hC), ← mul_assoc]

private theorem listProd_prop_of_comm {P : (H →L[ℂ] H) → Prop} (h1 : P 1)
    (hmul : ∀ A B, P A → P B → A * B = B * A → P (A * B)) {L : List (H →L[ℂ] H)}
    (hP : ∀ A ∈ L, P A) (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : P L.prod := by
  induction L with
  | nil => exact h1
  | cons A as ih =>
    exact hmul A as.prod (hP A List.mem_cons_self)
      (ih (fun B hB => hP B (List.mem_cons_of_mem A hB))
        (fun B hB C hC => hcomm B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC)))
      (listProd_comm_left fun B hB => hcomm A List.mem_cons_self B (List.mem_cons_of_mem A hB))

private theorem listProd_isIdemp_of_comm {L : List (H →L[ℂ] H)}
    (hId : ∀ A ∈ L, A * A = A)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : L.prod * L.prod = L.prod :=
  listProd_prop_of_comm (P := fun A => A * A = A) (mul_one 1)
    (fun _ B hA hB hc => by rw [mul_assoc, ← mul_assoc B, ← hc, mul_assoc, hB, ← mul_assoc, hA])
    hId hcomm

private theorem listProd_isSelfAdjoint_of_comm [CompleteSpace H] {L : List (H →L[ℂ] H)}
    (hSA : ∀ A ∈ L, IsSelfAdjoint A)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : IsSelfAdjoint L.prod :=
  listProd_prop_of_comm (IsSelfAdjoint.one (R := H →L[ℂ] H))
    (fun _ _ hA hB hc => by rw [IsSelfAdjoint, star_mul, hB.star_eq, hA.star_eq, hc]) hSA hcomm

private theorem listProd_eq_self_of_forall_eq {L : List (H →L[ℂ] H)} {ψ : H}
    (h : ∀ A ∈ L, A ψ = ψ) (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : L.prod ψ = ψ :=
  listProd_prop_of_comm (P := fun A => A ψ = ψ) rfl
    (fun _ _ hA hB _ => by rw [mul_apply_eq_comp, hB, hA]) h hcomm

private theorem listProd_reverse_of_comm {L : List (H →L[ℂ] H)}
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : L.reverse.prod = L.prod := by
  induction L with
  | nil => rfl
  | cons A as ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      ih fun B hB C hC => hcomm B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC)]
    exact (listProd_comm_left fun B hB =>
      hcomm A List.mem_cons_self B (List.mem_cons_of_mem A hB)).symm

private theorem mul_listProd_eq_of_mem {A : H →L[ℂ] H} {L : List (H →L[ℂ] H)}
    (hmem : A ∈ L) (hId : A * A = A)
    (hcomm : ∀ B ∈ L, A * B = B * A) : A * L.prod = L.prod := by
  induction L with
  | nil => cases hmem
  | cons B bs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [← mul_assoc, hId]
    · rw [← mul_assoc, hcomm B List.mem_cons_self, mul_assoc,
        ih hmem' fun C hC => hcomm C (List.mem_cons_of_mem B hC)]

variable [CompleteSpace H]

private theorem inner_proj_left {P : H →L[ℂ] H} (hSA : IsSelfAdjoint P) (x y : H) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  rw [← P.adjoint_inner_right, show P.adjoint = P from hSA]

private theorem re_inner_self_proj {P : H →L[ℂ] H} (hId : P * P = P) (hSA : IsSelfAdjoint P)
    (x : H) : (⟪x, P x⟫_ℂ).re = ‖P x‖ ^ 2 := by
  have hpp : P (P x) = P x := by rw [← mul_apply_eq_comp, hId]
  rw [show ⟪x, P x⟫_ℂ = ⟪P x, P x⟫_ℂ by rw [inner_proj_left hSA, hpp], inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow ‖P x‖ 2 ▸ Complex.ofReal_re (‖P x‖ ^ 2) : ((‖P x‖ : ℂ) ^ 2).re = _)

private theorem one_sub_isSelfAdjoint {P : H →L[ℂ] H} (hSA : IsSelfAdjoint P) :
    IsSelfAdjoint (1 - P) :=
  (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hSA

private theorem inner_proj_one_sub {P : H →L[ℂ] H} (hId : P * P = P) (hSA : IsSelfAdjoint P)
    (x y : H) : ⟪P x, (1 - P) y⟫_ℂ = 0 := by
  rw [inner_proj_left hSA, ← mul_apply_eq_comp, proj_mul_one_sub hId, zero_apply, inner_zero_right]

private theorem norm_sq_eq_proj_add_one_sub {P : H →L[ℂ] H} (hId : P * P = P)
    (hSA : IsSelfAdjoint P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 := by
  simpa only [sq, sub_apply, one_apply_eq_self, add_sub_cancel]
    using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) ((1 - P) x)
      (inner_proj_one_sub hId hSA x x)

private theorem norm_proj_le {P : H →L[ℂ] H} (hId : P * P = P) (hSA : IsSelfAdjoint P) (x : H) :
    ‖P x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_eq_proj_add_one_sub hId hSA x, sq_nonneg ‖(1 - P) x‖,
    norm_nonneg (P x), norm_nonneg x]

private theorem norm_sq_one_sub_mul_le {A : H →L[ℂ] H} (hId : A * A = A) (hSA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (ψ : H) :
    ‖(1 - A * B) ψ‖ ^ 2 ≤ ‖(1 - A) ψ‖ ^ 2 + ‖(1 - B) ψ‖ ^ 2 := by
  have hdecomp : (1 - A * B) ψ = (1 - A) ψ + A ((1 - B) ψ) := by
    simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp, map_sub]
    abel
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    ((1 - A) ψ) (A ((1 - B) ψ))
    (by rw [← inner_conj_symm, inner_proj_one_sub hId hSA, map_zero])
  have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_proj_le hId hSA ((1 - B) ψ)) 2
  rw [hdecomp]
  nlinarith

private theorem norm_sq_one_sub_listProd_le {L : List (H →L[ℂ] H)}
    (hId : ∀ A ∈ L, A * A = A) (hSA : ∀ A ∈ L, IsSelfAdjoint A) (ψ : H) :
    ‖(1 - L.prod) ψ‖ ^ 2 ≤ (L.map (fun A => ‖(1 - A) ψ‖ ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons A as ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (norm_sq_one_sub_mul_le (hId A List.mem_cons_self)
        (hSA A List.mem_cons_self) as.prod ψ).trans
      (add_le_add le_rfl (ih (fun B hB => hId B (List.mem_cons_of_mem A hB))
        (fun B hB => hSA B (List.mem_cons_of_mem A hB))))

end OrthoProjHelpers

/-! ### Conflict graph and greedy layer coloring -/

section GreedyColoring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite set of indices `j ≠ i` whose operator `Q j` fails to commute with `Q i`. -/
@[expose]
noncomputable def conflictNeighbors {m : ℕ} (Q : Fin m → (H →L[ℂ] H)) (i : Fin m) :
    Finset (Fin m) :=
  letI := Classical.decPred fun j : Fin m => j ≠ i ∧ Q i * Q j ≠ Q j * Q i
  Finset.univ.filter fun j : Fin m => j ≠ i ∧ Q i * Q j ≠ Q j * Q i

theorem mem_conflictNeighbors_iff {m : ℕ} (Q : Fin m → (H →L[ℂ] H)) (i j : Fin m) :
    j ∈ conflictNeighbors Q i ↔ j ≠ i ∧ Q i * Q j ≠ Q j * Q i := by
  classical
  simp only [conflictNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Greedy layer coloring: if every operator `Q i` fails to commute with strictly fewer than `g`
other operators `Q j`, then there exists a `g`-coloring `layer : Fin m → Fin g` whose color
classes consist of pairwise commuting operators. -/
theorem exists_layerColoring_of_conflictDegree_lt {m g : ℕ}
    (Q : Fin m → (H →L[ℂ] H))
    (hdeg : ∀ i : Fin m, (conflictNeighbors Q i).card < g) :
    ∃ layer : Fin m → Fin g, ∀ i j : Fin m, layer i = layer j → Q i * Q j = Q j * Q i := by
  classical
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨fun i => (Nat.not_lt_zero _ (hdeg i)).elim, fun i => (Nat.not_lt_zero _ (hdeg i)).elim⟩
  suffices h : ∀ k ≤ m, ∃ c : Fin m → Fin g,
      ∀ i j : Fin m, i.val < k → j.val < k → c i = c j → Q i * Q j = Q j * Q i by
    obtain ⟨c, hc⟩ := h m (le_refl m)
    exact ⟨c, fun i j hij => hc i j i.isLt j.isLt hij⟩
  intro k hk
  induction k with
  | zero => exact ⟨fun _ => ⟨0, hg⟩, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin m := ⟨k, hk⟩
    let N : Finset (Fin m) :=
      Finset.univ.filter fun j : Fin m => j.val < k ∧ Q i₀ * Q j ≠ Q j * Q i₀
    have hcard : (N.image c).card < (Finset.univ : Finset (Fin g)).card := by
      calc (N.image c).card ≤ N.card := Finset.card_image_le
        _ ≤ (conflictNeighbors Q i₀).card := Finset.card_le_card fun j hj => by
          simp only [N, mem_conflictNeighbors_iff, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj ⊢
          exact ⟨fun heq => by subst heq; exact Nat.lt_irrefl _ hj.1, hj.2⟩
        _ < g := hdeg i₀
        _ = (Finset.univ : Finset (Fin g)).card := by simp
    obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hnew (j : Fin m) (hj : j.val < k) (hcj : c j = col) : Q i₀ * Q j = Q j * Q i₀ :=
      by_contra fun hnc => hcol <| Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hnc⟩, hcj⟩
    have hupd (x : Fin m) (hx : x.val < k) : Function.update c i₀ col x = c x :=
      Function.update_of_ne (fun h => Nat.ne_of_lt hx (congrArg Fin.val h)) col c
    refine ⟨Function.update c i₀ col, fun i j hi hj hij => ?_⟩
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hi).imp_right (Fin.ext (b := i₀)) with hi | rfl <;>
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hj).imp_right (Fin.ext (b := i₀)) with hj | rfl
    · exact hc i j hi hj (by simpa only [hupd i hi, hupd j hj] using hij)
    · exact (hnew i hi (by simpa only [hupd i hi, Function.update_self] using hij)).symm
    · exact hnew j hj (by simpa only [hupd j hj, Function.update_self] using hij.symm)
    · rfl

end GreedyColoring

/-! ### Layered projector Hamiltonians and the detectability operator -/

/-- A layered projector Hamiltonian `H = ∑_{i : Fin m} Q_i` on a complex Hilbert space, where the
`m` orthogonal projections `Q_i` are partitioned into `g` mutually commuting layers. -/
structure LayeredProjectorHamiltonian (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (m g : ℕ) where
  /-- The local projector terms `Q_i`. -/
  Q : Fin m → (H →L[ℂ] H)
  /-- Each `Q_i` is idempotent. -/
  isIdemp : ∀ i, Q i * Q i = Q i
  /-- Each `Q_i` is self-adjoint. -/
  isSelfAdjoint : ∀ i, IsSelfAdjoint (Q i)
  /-- Partition of projector indices into `g` layers. -/
  layer : Fin m → Fin g
  /-- Projectors in the same layer commute. -/
  comm_same_layer : ∀ i j, layer i = layer j → Q i * Q j = Q j * Q i

namespace LayeredProjectorHamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m g : ℕ}

/-- The Hamiltonian operator `H = ∑ i : Fin m, Q i`. -/
@[expose] noncomputable def hamOp (L : LayeredProjectorHamiltonian H m g) : H →L[ℂ] H :=
  ∑ i : Fin m, L.Q i

/-- The energy expectation value `Re ⟪ψ, H ψ⟫_ℂ` of a vector `ψ`. -/
@[expose] noncomputable def energy (L : LayeredProjectorHamiltonian H m g) (ψ : H) : ℝ :=
  (⟪ψ, L.hamOp ψ⟫_ℂ).re

/-- Exact sum-of-squares formula `energy ψ = ∑ i, ‖Q_i ψ‖²`. -/
theorem energy_eq_sum_norm_sq (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    L.energy ψ = ∑ i : Fin m, ‖L.Q i ψ‖ ^ 2 := by
  simp only [energy, hamOp, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => re_inner_self_proj (L.isIdemp i) (L.isSelfAdjoint i) ψ

/-- Every vector has nonnegative energy under a projector Hamiltonian. -/
theorem energy_nonneg (L : LayeredProjectorHamiltonian H m g) (ψ : H) : 0 ≤ L.energy ψ :=
  L.energy_eq_sum_norm_sq ψ ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The canonical list of projector indices belonging to layer `r`. -/
@[expose]
def layerIndices (L : LayeredProjectorHamiltonian H m g) (r : Fin g) : List (Fin m) :=
  (List.finRange m).filter (fun i => decide (L.layer i = r))

private theorem mem_layerIndices_iff (L : LayeredProjectorHamiltonian H m g) (r : Fin g)
    (i : Fin m) : i ∈ L.layerIndices r ↔ L.layer i = r := by
  simp only [layerIndices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem nodup_layerIndices (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    (L.layerIndices r).Nodup :=
  (List.nodup_finRange m).filter _

/-- Orthogonal projection onto the simultaneous ground space of layer `r`:
`Π_r = ∏_{i : layer i = r} (I - Q_i)`. -/
@[expose]
noncomputable def layerProj (L : LayeredProjectorHamiltonian H m g) (r : Fin g) : H →L[ℂ] H :=
  ((L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i)).prod

/-- Defining product expansion of the layer projection `Π_r = ∏_{i : layer i = r} (I - Q_i)`. -/
theorem layerProj_eq_prod (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    L.layerProj r =
      (((List.finRange m).filter (fun i => decide (L.layer i = r))).map
        (fun i => (1 : H →L[ℂ] H) - L.Q i)).prod := by
  rfl

private theorem layerProj_list_isIdemp (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    ∀ A ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i), A * A = A :=
  fun _ hA => match List.mem_map.mp hA with | ⟨i, _, h⟩ => h ▸ one_sub_isIdemp (L.isIdemp i)

private theorem layerProj_list_isSelfAdjoint (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    ∀ A ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i), IsSelfAdjoint A :=
  fun _ hA => match List.mem_map.mp hA with
    | ⟨i, _, h⟩ => h ▸ one_sub_isSelfAdjoint (L.isSelfAdjoint i)

private theorem layerProj_list_comm (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    ∀ A ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i),
      ∀ B ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i), A * B = B * A := by
  intro _ hA _ hB
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
  exact comm_one_sub_both (L.comm_same_layer i j
    (((L.mem_layerIndices_iff r i).mp hi).trans ((L.mem_layerIndices_iff r j).mp hj).symm))

/-- Each layer operator `Π_r` is idempotent. -/
theorem layerProj_isIdemp (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    L.layerProj r * L.layerProj r = L.layerProj r :=
  listProd_isIdemp_of_comm (L.layerProj_list_isIdemp r) (L.layerProj_list_comm r)

/-- Each layer operator `Π_r` is self-adjoint. -/
theorem layerProj_isSelfAdjoint (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    IsSelfAdjoint (L.layerProj r) :=
  listProd_isSelfAdjoint_of_comm (L.layerProj_list_isSelfAdjoint r) (L.layerProj_list_comm r)

/-- Each layer operator `Π_r` is a contraction (`‖Π_r ψ‖ ≤ ‖ψ‖`). -/
theorem norm_layerProj_le (L : LayeredProjectorHamiltonian H m g) (r : Fin g) (ψ : H) :
    ‖L.layerProj r ψ‖ ≤ ‖ψ‖ :=
  norm_proj_le (L.layerProj_isIdemp r) (L.layerProj_isSelfAdjoint r) ψ

/-- Each projector `Q_i` annihilates its own layer projection: `Q_i * Π_{layer i} = 0`. -/
theorem Q_mul_layerProj (L : LayeredProjectorHamiltonian H m g) (i : Fin m) :
    L.Q i * L.layerProj (L.layer i) = 0 := by
  have hmem : (1 : H →L[ℂ] H) - L.Q i ∈
      (L.layerIndices (L.layer i)).map (fun j => (1 : H →L[ℂ] H) - L.Q j) :=
    List.mem_map.mpr ⟨i, (L.mem_layerIndices_iff _ _).mpr rfl, rfl⟩
  rw [layerProj, ← mul_listProd_eq_of_mem hmem (one_sub_isIdemp (L.isIdemp i))
      (L.layerProj_list_comm (L.layer i) _ hmem),
    ← mul_assoc, proj_mul_one_sub (L.isIdemp i), zero_mul]

/-- Layer union bound: `‖(I - Π_r) ψ‖² ≤ ∑_{i : layer i = r} ‖Q_i ψ‖²`. -/
theorem norm_sq_one_sub_layerProj_le (L : LayeredProjectorHamiltonian H m g) (r : Fin g) (ψ : H) :
    ‖(1 - L.layerProj r) ψ‖ ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => L.layer i = r), ‖L.Q i ψ‖ ^ 2 := by
  have h1 := norm_sq_one_sub_listProd_le (L.layerProj_list_isIdemp r)
    (L.layerProj_list_isSelfAdjoint r) ψ
  rw [List.map_map] at h1
  refine h1.trans_eq ?_
  have hfn : ((fun A : H →L[ℂ] H => ‖(1 - A) ψ‖ ^ 2) ∘ fun i => 1 - L.Q i) =
      fun i => ‖L.Q i ψ‖ ^ 2 := funext fun i => by simp only [Function.comp_apply, sub_sub_cancel]
  rw [hfn, ← List.sum_toFinset _ (L.nodup_layerIndices r)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [List.mem_toFinset, L.mem_layerIndices_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- Prefix product of the first `k` layer projections: `dlPrefix 0 = 1` and
`dlPrefix (k + 1) = Π_k * dlPrefix k`. -/
@[expose]
noncomputable def dlPrefix (L : LayeredProjectorHamiltonian H m g) :
    (k : ℕ) → k ≤ g → (H →L[ℂ] H)
  | 0, _ => 1
  | k + 1, hk => L.layerProj ⟨k, hk⟩ * L.dlPrefix k (Nat.le_of_succ_le hk)

/-- The detectability lemma operator `DL(H) = Π_{g-1} ⋯ Π_1 Π_0`. -/
@[expose]
noncomputable def dlOp (L : LayeredProjectorHamiltonian H m g) : H →L[ℂ] H :=
  L.dlPrefix g (le_refl g)

/-- Every prefix `dlPrefix k` is a contraction (`‖dlPrefix k ψ‖ ≤ ‖ψ‖`). -/
private theorem norm_dlPrefix_le (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) (ψ : H), ‖L.dlPrefix k hk ψ‖ ≤ ‖ψ‖
  | 0, _, ψ => by rw [dlPrefix]; exact le_refl _
  | k + 1, hk, ψ => by
    rw [dlPrefix]
    exact (L.norm_layerProj_le ⟨k, hk⟩ _).trans (L.norm_dlPrefix_le k (Nat.le_of_succ_le hk) ψ)

/-- The detectability operator `DL(H)` is a contraction (`‖DL(H) ψ‖ ≤ ‖ψ‖`). -/
theorem norm_dlOp_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖L.dlOp ψ‖ ≤ ‖ψ‖ :=
  L.norm_dlPrefix_le g (le_refl g) ψ

/-- Operator norm bound `‖DL(H)‖ ≤ 1`. -/
theorem opNorm_dlOp_le_one (L : LayeredProjectorHamiltonian H m g) : ‖L.dlOp‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    simpa only [one_mul] using L.norm_dlOp_le ψ

/-! ### Exact AAV16 energy-drop inequality and sharp detectability lemma -/

section AAV16

/-- Concatenation of layer index lists for layers `0, 1, ..., k - 1`. -/
private def flatLayerPrefix (L : LayeredProjectorHamiltonian H m g) : (k : ℕ) → k ≤ g → List (Fin m)
  | 0, _ => []
  | k + 1, hk => L.flatLayerPrefix k (Nat.le_of_succ_le hk) ++ L.layerIndices ⟨k, hk⟩

/-- All `m` projector indices ordered by increasing layer `0, ..., g - 1`. -/
private def flatLayerIndices (L : LayeredProjectorHamiltonian H m g) : List (Fin m) :=
  L.flatLayerPrefix g (le_refl g)

private theorem mem_flatLayerPrefix_iff (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) (i : Fin m),
      i ∈ L.flatLayerPrefix k hk ↔ (L.layer i).val < k
  | 0, _, _ => by simp only [flatLayerPrefix, List.not_mem_nil, Nat.not_lt_zero]
  | k + 1, hk, i => by
    simp only [flatLayerPrefix, List.mem_append, L.mem_flatLayerPrefix_iff k (Nat.le_of_succ_le hk),
      L.mem_layerIndices_iff, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]

private theorem nodup_flatLayerPrefix (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g), (L.flatLayerPrefix k hk).Nodup
  | 0, _ => List.nodup_nil
  | k + 1, hk => List.nodup_append.mpr
    ⟨L.nodup_flatLayerPrefix k (Nat.le_of_succ_le hk), L.nodup_layerIndices ⟨k, hk⟩,
      fun i hi _ hj hij => by
        subst hij
        rw [L.mem_flatLayerPrefix_iff] at hi
        rw [(L.mem_layerIndices_iff _ _).mp hj] at hi
        exact Nat.lt_irrefl k hi⟩

private theorem length_flatLayerIndices (L : LayeredProjectorHamiltonian H m g) :
    L.flatLayerIndices.length = m := by
  have htoFinset : L.flatLayerIndices.toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, flatLayerIndices, L.mem_flatLayerPrefix_iff, Finset.mem_univ,
      (L.layer i).isLt]
  have hcard : L.flatLayerIndices.toFinset.card = L.flatLayerIndices.length :=
    List.toFinset_card_of_nodup (L.nodup_flatLayerPrefix g (le_refl g))
  simpa only [htoFinset, Finset.card_univ, Fintype.card_fin] using hcard.symm

/-- Sequential product applying `1 - Q i` along a list `xs` from left to right (so head is
applied first, tail last). -/
private noncomputable def seqApplyOp (L : LayeredProjectorHamiltonian H m g) (xs : List (Fin m)) :
    H →L[ℂ] H :=
  (xs.reverse.map (fun i => (1 : H →L[ℂ] H) - L.Q i)).prod

private theorem seqApplyOp_nil (L : LayeredProjectorHamiltonian H m g) :
    L.seqApplyOp [] = 1 := by
  simp only [seqApplyOp, List.reverse_nil, List.map_nil, List.prod_nil]

private theorem seqApplyOp_append (L : LayeredProjectorHamiltonian H m g) (xs ys : List (Fin m)) :
    L.seqApplyOp (xs ++ ys) = L.seqApplyOp ys * L.seqApplyOp xs := by
  simp only [seqApplyOp, List.reverse_append, List.map_append, List.prod_append]

private theorem seqApplyOp_layerIndices (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    L.seqApplyOp (L.layerIndices r) = L.layerProj r := by
  rw [seqApplyOp, List.map_reverse, layerProj]
  exact listProd_reverse_of_comm (L.layerProj_list_comm r)

private theorem seqApplyOp_flatLayerPrefix (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g), L.seqApplyOp (L.flatLayerPrefix k hk) = L.dlPrefix k hk
  | 0, _ => L.seqApplyOp_nil
  | k + 1, hk => by
    rw [flatLayerPrefix, L.seqApplyOp_append, L.seqApplyOp_layerIndices,
      L.seqApplyOp_flatLayerPrefix k (Nat.le_of_succ_le hk), dlPrefix]

private theorem seqApplyOp_flatLayerIndices (L : LayeredProjectorHamiltonian H m g) :
    L.seqApplyOp L.flatLayerIndices = L.dlOp :=
  L.seqApplyOp_flatLayerPrefix g (le_refl g)

/-- The bijection `σ : Fin m ≃ Fin m` enumerating all `m` projectors in layer-application order. -/
private noncomputable def layerOrderEquiv (L : LayeredProjectorHamiltonian H m g) : Fin m ≃ Fin m :=
  let f : Fin m → Fin m := fun a => L.flatLayerIndices[a.val]'(by
    rw [L.length_flatLayerIndices]; exact a.isLt)
  have hfinj : Function.Injective f := fun _ _ hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff (L.nodup_flatLayerPrefix g (le_refl g))).mp hab)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)

/-- Intermediate state `ψ_k = (I - Q_{σ(k-1)}) ⋯ (I - Q_{σ(0)}) ψ` after the first `k` single-term
projections in layer order. -/
private noncomputable def stepState (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    (k : ℕ) → k ≤ m → H
  | 0, _ => ψ
  | k + 1, hk => ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv ⟨k, hk⟩))
      (L.stepState ψ k (Nat.le_of_succ_le hk))

private theorem stepState_eq_seqApplyOp_take (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∀ (k : ℕ) (hk : k ≤ m),
      L.stepState ψ k hk = L.seqApplyOp (L.flatLayerIndices.take k) ψ
  | 0, _ => by simp only [stepState, List.take_zero, L.seqApplyOp_nil, one_apply_eq_self]
  | k + 1, hk => by
    have hlt : k < L.flatLayerIndices.length := L.length_flatLayerIndices.symm ▸ hk
    rw [List.take_succ_eq_append_getElem hlt, L.seqApplyOp_append, mul_apply_eq_comp,
      ← L.stepState_eq_seqApplyOp_take ψ k (Nat.le_of_succ_le hk)]
    simp only [stepState, seqApplyOp, List.reverse_singleton, List.map_singleton,
      List.prod_singleton, layerOrderEquiv, Equiv.ofBijective_apply]

private theorem stepState_end (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    L.stepState ψ m (le_refl m) = L.dlOp ψ := by
  rw [L.stepState_eq_seqApplyOp_take, List.take_of_length_le L.length_flatLayerIndices.le,
    L.seqApplyOp_flatLayerIndices]

/-- Pythagoras telescoping identity along the sequential projector ordering:
`‖ψ‖² - ‖DL(H) ψ‖² = ∑ a : Fin m, ‖Q_{σ a} ψ_a‖²`. -/
private theorem norm_sq_sub_norm_sq_stepState (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ‖ψ‖ ^ 2 - ‖L.stepState ψ k hk‖ ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val < k),
          ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ a.val (Nat.le_of_lt a.isLt))‖ ^ 2
  | 0, _ => by
    simp only [stepState, sub_self, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
  | k + 1, hk => by
    have hpyth := norm_sq_eq_proj_add_one_sub (L.isIdemp (L.layerOrderEquiv ⟨k, hk⟩))
      (L.isSelfAdjoint (L.layerOrderEquiv ⟨k, hk⟩)) (L.stepState ψ k (Nat.le_of_succ_le hk))
    have hsplit := Fin.sum_filter_val_lt_succ hk (fun _ => True)
      (fun a : Fin m => ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ a.val (Nat.le_of_lt a.isLt))‖ ^ 2)
    simp only [and_true, ite_true] at hsplit
    rw [hsplit, ← L.norm_sq_sub_norm_sq_stepState ψ k (Nat.le_of_succ_le hk), stepState]
    linarith

/-- Non-commuting indices strictly between `a` and `k` in layer order. -/
private noncomputable def afterConflictTo (L : LayeredProjectorHamiltonian H m g)
    (a : Fin m) (k : ℕ) : Finset (Fin m) :=
  open Classical in
  Finset.univ.filter fun b : Fin m =>
    b.val < k ∧ (a.val < b.val ∧
      L.Q (L.layerOrderEquiv a) * L.Q (L.layerOrderEquiv b) ≠
      L.Q (L.layerOrderEquiv b) * L.Q (L.layerOrderEquiv a))

private theorem mem_afterConflictTo_iff (L : LayeredProjectorHamiltonian H m g)
    (a b : Fin m) (k : ℕ) :
    b ∈ L.afterConflictTo a k ↔
      b.val < k ∧ a.val < b.val ∧
        L.Q (L.layerOrderEquiv a) * L.Q (L.layerOrderEquiv b) ≠
        L.Q (L.layerOrderEquiv b) * L.Q (L.layerOrderEquiv a) := by
  classical
  simp only [afterConflictTo, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Core AAV16 commutator induction: moving `Q_{σ a}` past `P_{k-1} ⋯ P_{a+1}` accumulates only
terms `b` with `a < b < k` where `Q_{σ a}` and `Q_{σ b}` fail to commute. -/
private theorem norm_Q_stepState_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) (a : Fin m) :
    ∀ (k : ℕ) (_hak : a.val + 1 ≤ k) (hk : k ≤ m),
      ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ k hk)‖ ≤
        ∑ b ∈ L.afterConflictTo a k,
          ‖L.Q (L.layerOrderEquiv b) (L.stepState ψ b.val (Nat.le_of_lt b.isLt))‖ := by
  classical
  let σ := L.layerOrderEquiv
  intro k hak hk
  induction k with
  | zero => omega
  | succ k ih =>
    let b₀ : Fin m := ⟨k, hk⟩
    let ψk := L.stepState ψ k (Nat.le_of_succ_le hk)
    by_cases hbase : k = a.val
    · have hzero : L.Q (σ a) (L.stepState ψ (k + 1) hk) = 0 := by
        rw [stepState, ← mul_apply_eq_comp, show (⟨k, hk⟩ : Fin m) = a from Fin.ext hbase,
          proj_mul_one_sub (L.isIdemp _), zero_apply]
      rw [hzero, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · have hih := ih (by omega) (Nat.le_of_succ_le hk)
      have hsplit := Fin.sum_filter_val_lt_succ hk
        (fun b : Fin m => a.val < b.val ∧ L.Q (σ a) * L.Q (σ b) ≠ L.Q (σ b) * L.Q (σ a))
        (fun b => ‖L.Q (σ b) (L.stepState ψ b.val (Nat.le_of_lt b.isLt))‖)
      change _ ≤ ∑ b ∈ Finset.univ.filter _, _
      rw [hsplit]
      by_cases hcomm : L.Q (σ a) * L.Q (σ b₀) = L.Q (σ b₀) * L.Q (σ a)
      · have hstep : ‖L.Q (σ a) (L.stepState ψ (k + 1) hk)‖ ≤ ‖L.Q (σ a) ψk‖ := by
          rw [stepState, ← mul_apply_eq_comp, comm_one_sub_right hcomm, mul_apply_eq_comp]
          exact norm_proj_le (one_sub_isIdemp (L.isIdemp _))
            (one_sub_isSelfAdjoint (L.isSelfAdjoint _)) _
        rw [ite_eq_right fun h => h.2 hcomm, add_zero]
        exact hstep.trans hih
      · have hstep : ‖L.Q (σ a) (L.stepState ψ (k + 1) hk)‖ ≤
            ‖L.Q (σ a) ψk‖ + ‖L.Q (σ b₀) ψk‖ := by
          rw [stepState, sub_apply, one_apply_eq_self, map_sub]
          linarith [norm_sub_le (L.Q (σ a) ψk) (L.Q (σ a) (L.Q (σ b₀) ψk)),
            norm_proj_le (L.isIdemp (σ a)) (L.isSelfAdjoint (σ a)) (L.Q (σ b₀) ψk)]
        rw [ite_eq_left ⟨by change a.val < k; omega, hcomm⟩]
        exact hstep.trans (add_le_add hih le_rfl)

/-- **AAV16 Exact Energy-Drop Inequality** ([AnshuAradVidick2016], Lemma 2): if every projector
`Q_i` fails to commute with at most `d` other projectors `Q_j`, then for every state `ψ`,
`energy (dlOp ψ) ≤ d² * (‖ψ‖² - ‖dlOp ψ‖²)`. -/
theorem energy_dlOp_le (L : LayeredProjectorHamiltonian H m g) {d : ℕ}
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    (ψ : H) :
    L.energy (L.dlOp ψ) ≤ (d : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2) := by
  classical
  let σ := L.layerOrderEquiv
  let term (b : Fin m) : ℝ := ‖L.Q (σ b) (L.stepState ψ b.val (Nat.le_of_lt b.isLt))‖
  let after (a : Fin m) : Finset (Fin m) := L.afterConflictTo a m
  let before (b : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun a : Fin m =>
      a.val < b.val ∧ L.Q (σ a) * L.Q (σ b) ≠ L.Q (σ b) * L.Q (σ a)
  have hcard_le (S : Finset (Fin m)) (x : Fin m)
      (hS : ∀ y ∈ S, y ≠ x ∧ L.Q (σ x) * L.Q (σ y) ≠ L.Q (σ y) * L.Q (σ x)) : S.card ≤ d := by
    rw [← Finset.card_image_of_injective S σ.injective]
    refine (Finset.card_le_card fun j hj => ?_).trans (hd (σ x))
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    exact (mem_conflictNeighbors_iff _ _ _).mpr ⟨σ.injective.ne (hS y hy).1, (hS y hy).2⟩
  have hafter_card (a : Fin m) : (after a).card ≤ d := hcard_le (after a) a fun b hb => by
    have h := (L.mem_afterConflictTo_iff a b m).mp hb
    exact ⟨Fin.ne_of_val_ne h.2.1.ne', h.2.2⟩
  have hbefore_card (b : Fin m) : (before b).card ≤ d := hcard_le (before b) b fun a ha => by
    have h := (Finset.mem_filter.mp ha).2
    exact ⟨Fin.ne_of_val_ne h.1.ne, h.2.symm⟩
  have hpoint (a : Fin m) : ‖L.Q (σ a) (L.dlOp ψ)‖ ^ 2 ≤ (d : ℝ) * ∑ b ∈ after a, term b ^ 2 := by
    have hle := L.stepState_end ψ ▸ L.norm_Q_stepState_le ψ a m (Nat.succ_le_of_lt a.isLt) le_rfl
    exact ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans sq_sum_le_card_mul_sum_sq).trans <|
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hafter_card a))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdouble : ∑ a : Fin m, ∑ b ∈ after a, term b ^ 2 =
      ∑ b : Fin m, ((before b).card : ℝ) * term b ^ 2 := by
    rw [show (∑ a : Fin m, ∑ b ∈ after a, term b ^ 2) =
        ∑ a : Fin m, ∑ b : Fin m, if b ∈ after a then term b ^ 2 else 0 from
      Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcond (a : Fin m) : b ∈ after a ↔ a ∈ before b := by
      simp only [after, before, L.mem_afterConflictTo_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, b.isLt, σ]
    simp only [hcond, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  calc L.energy (L.dlOp ψ)
      = ∑ a : Fin m, ‖L.Q (σ a) (L.dlOp ψ)‖ ^ 2 := by
        rw [L.energy_eq_sum_norm_sq, ← Equiv.sum_comp σ]
    _ ≤ ∑ a : Fin m, (d : ℝ) * ∑ b ∈ after a, term b ^ 2 := Finset.sum_le_sum fun a _ => hpoint a
    _ = (d : ℝ) * ∑ b : Fin m, ((before b).card : ℝ) * term b ^ 2 := by
        rw [← Finset.mul_sum, hdouble]
    _ ≤ (d : ℝ) * ∑ b : Fin m, (d : ℝ) * term b ^ 2 := by
        gcongr with b _
        exact Nat.cast_le.mpr (hbefore_card b)
    _ = (d : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2) := by
        rw [← Finset.mul_sum, ← mul_assoc, sq, ← L.stepState_end ψ,
          L.norm_sq_sub_norm_sq_stepState, Finset.filter_true_of_mem fun a _ => a.isLt]

/-- **Sharp Detectability Lemma** ([AnshuAradVidick2016], Lemma 2):
for any state `ψ` whose post-detectability energy satisfies `ε * ‖DL(H) ψ‖² ≤ energy (DL(H) ψ)`
with `0 ≤ ε`, conflict degree `≤ d`, and `0 < d`,
`‖DL(H) ψ‖² ≤ ‖ψ‖² / (ε / d² + 1)`. -/
theorem detectability_lemma_aav16 (L : LayeredProjectorHamiltonian H m g)
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {ε : ℝ} (hε : 0 ≤ ε) (ψ : H)
    (hE : ε * ‖L.dlOp ψ‖ ^ 2 ≤ L.energy (L.dlOp ψ)) :
    ‖L.dlOp ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 / (ε / (d : ℝ) ^ 2 + 1) := by
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hd_pos) 2
  have h1 := hE.trans (L.energy_dlOp_le hd ψ)
  rw [le_div_iff₀ (by positivity)]
  have h2 : (ε / (d : ℝ) ^ 2 + 1) * (d : ℝ) ^ 2 = ε + (d : ℝ) ^ 2 := by field_simp
  nlinarith

end AAV16

/-! ### Ground subspace, spectral gap, and operator-norm bounds -/

section GroundSubspace

/-- The frustration-free ground subspace `⋂_{i : Fin m} ker(Q_i)`. -/
@[expose]
def groundSubspace (L : LayeredProjectorHamiltonian H m g) : Submodule ℂ H :=
  ⨅ i : Fin m, LinearMap.ker (L.Q i).toLinearMap

theorem mem_groundSubspace_iff (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ψ ∈ L.groundSubspace ↔ ∀ i : Fin m, L.Q i ψ = 0 := by
  simp only [groundSubspace, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

theorem isClosed_groundSubspace (L : LayeredProjectorHamiltonian H m g) :
    IsClosed (L.groundSubspace : Set H) := by
  rw [groundSubspace, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (L.Q i).continuous

instance instHasOrthogonalProjectionGroundSubspace (L : LayeredProjectorHamiltonian H m g) :
    L.groundSubspace.HasOrthogonalProjection :=
  haveI : CompleteSpace L.groundSubspace := L.isClosed_groundSubspace.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace L.groundSubspace

/-- Orthogonal projection `Π_GS` onto the frustration-free ground subspace. -/
@[expose]
noncomputable def gsProj (L : LayeredProjectorHamiltonian H m g) : H →L[ℂ] H :=
  L.groundSubspace.starProjection

theorem gsProj_apply_mem (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    L.gsProj ψ ∈ L.groundSubspace :=
  L.groundSubspace.starProjection_apply_mem ψ

theorem gsProj_eq_self_of_mem (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspace) : L.gsProj ψ = ψ :=
  L.groundSubspace.starProjection_eq_self_iff.mpr hψ

theorem gsProj_eq_zero_of_mem_orthogonal (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspaceᗮ) : L.gsProj ψ = 0 :=
  L.groundSubspace.starProjection_apply_eq_zero_iff.mpr hψ

theorem sub_gsProj_mem_orthogonal (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ψ - L.gsProj ψ ∈ L.groundSubspaceᗮ :=
  L.groundSubspace.sub_starProjection_mem_orthogonal ψ

theorem norm_sub_gsProj_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖ψ - L.gsProj ψ‖ ≤ ‖ψ‖ := by
  simpa only [gsProj, Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.coe_id',
    id_eq] using L.groundSubspaceᗮ.norm_starProjection_apply_le ψ

theorem layerProj_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g)
    (r : Fin g) {ψ : H} (hψ : ψ ∈ L.groundSubspace) :
    L.layerProj r ψ = ψ :=
  listProd_eq_self_of_forall_eq (fun _ hA => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    simp only [sub_apply, one_apply_eq_self, (L.mem_groundSubspace_iff ψ).mp hψ i, sub_zero])
    (L.layerProj_list_comm r)

private theorem dlPrefix_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) {ψ : H}, ψ ∈ L.groundSubspace → L.dlPrefix k hk ψ = ψ
  | 0, _, _, _ => rfl
  | k + 1, hk, ψ, hψ => by
    rw [dlPrefix, mul_apply_eq_comp,
      L.dlPrefix_eq_self_of_mem_groundSubspace k (Nat.le_of_succ_le hk) hψ,
      L.layerProj_eq_self_of_mem_groundSubspace ⟨k, hk⟩ hψ]

/-- The detectability operator fixes every frustration-free ground state. -/
theorem dlOp_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspace) : L.dlOp ψ = ψ :=
  L.dlPrefix_eq_self_of_mem_groundSubspace g (le_refl g) hψ

private theorem adjoint_dlPrefix_eq_self_of_mem_groundSubspace
    (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) {ψ : H},
      ψ ∈ L.groundSubspace → ContinuousLinearMap.adjoint (L.dlPrefix k hk) ψ = ψ
  | 0, _, _, _ => by
    change star (1 : H →L[ℂ] H) _ = _
    simp only [star_one, one_apply_eq_self]
  | k + 1, hk, ψ, hψ => by
    change star (L.dlPrefix (k + 1) hk) ψ = ψ
    rw [dlPrefix, star_mul, mul_apply_eq_comp,
      (L.layerProj_isSelfAdjoint ⟨k, hk⟩).star_eq,
      L.layerProj_eq_self_of_mem_groundSubspace ⟨k, hk⟩ hψ]
    exact L.adjoint_dlPrefix_eq_self_of_mem_groundSubspace k (Nat.le_of_succ_le hk) hψ

/-- The adjoint `DL(H)†` also fixes every frustration-free ground state. -/
theorem adjoint_dlOp_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspace) : ContinuousLinearMap.adjoint L.dlOp ψ = ψ :=
  L.adjoint_dlPrefix_eq_self_of_mem_groundSubspace g (le_refl g) hψ

/-- The detectability operator maps `(groundSubspace)ᗮ` into itself. -/
theorem dlOp_mem_groundSubspace_orthogonal (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspaceᗮ) : L.dlOp ψ ∈ L.groundSubspaceᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun φ hφ => by
    rw [← ContinuousLinearMap.adjoint_inner_left L.dlOp ψ φ,
      L.adjoint_dlOp_eq_self_of_mem_groundSubspace hφ]
    exact (Submodule.mem_orthogonal _ _).mp hψ φ hφ

/-- Every power `DL(H)^ℓ` fixes the frustration-free ground subspace. -/
theorem dlOp_pow_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g)
    (ℓ : ℕ) {ψ : H} (hψ : ψ ∈ L.groundSubspace) : (L.dlOp ^ ℓ) ψ = ψ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, L.dlOp_eq_self_of_mem_groundSubspace hψ]

/-- Every power `DL(H)^ℓ` maps `(groundSubspace)ᗮ` into itself. -/
theorem dlOp_pow_mem_groundSubspace_orthogonal (L : LayeredProjectorHamiltonian H m g)
    (ℓ : ℕ) {ψ : H} (hψ : ψ ∈ L.groundSubspaceᗮ) : (L.dlOp ^ ℓ) ψ ∈ L.groundSubspaceᗮ := by
  induction ℓ with
  | zero => exact hψ
  | succ ℓ ih => exact pow_succ' L.dlOp ℓ ▸ L.dlOp_mem_groundSubspace_orthogonal ih

/-- Decomposition `(DL(H)^ℓ - Π_GS) ψ = DL(H)^ℓ (ψ - Π_GS ψ)` for all `ℓ : ℕ`. -/
theorem dlOp_pow_sub_gsProj_apply (L : LayeredProjectorHamiltonian H m g) (ℓ : ℕ) (ψ : H) :
    (L.dlOp ^ ℓ - L.gsProj) ψ = (L.dlOp ^ ℓ) (ψ - L.gsProj ψ) := by
  simp only [sub_apply, map_sub,
    L.dlOp_pow_eq_self_of_mem_groundSubspace ℓ (L.gsProj_apply_mem ψ)]

/-- **Sharp Detectability Lemma on `(groundSubspace)ᗮ`** ([AnshuAradVidick2016], Lemma 2):
for a frustration-free Hamiltonian with spectral gap `γ ≥ 0` on `(groundSubspace)ᗮ` and conflict
degree `≤ d` (`0 < d`), every `ψ ∈ (groundSubspace)ᗮ` obeys
`‖DL(H) ψ‖² ≤ ‖ψ‖² / (γ / d² + 1)`. -/
theorem detectability_lemma_aav16_of_gap (L : LayeredProjectorHamiltonian H m g)
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ)
    {ψ : H} (hψ : ψ ∈ L.groundSubspaceᗮ) :
    ‖L.dlOp ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 / (γ / (d : ℝ) ^ 2 + 1) :=
  L.detectability_lemma_aav16 hd_pos hd hγ ψ
    (hgap (L.dlOp ψ) (L.dlOp_mem_groundSubspace_orthogonal hψ))

/-- Pointwise contraction bound on `(groundSubspace)ᗮ`. -/
theorem norm_dlOp_le_of_gap (L : LayeredProjectorHamiltonian H m g)
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ)
    {ψ : H} (hψ : ψ ∈ L.groundSubspaceᗮ) :
    ‖L.dlOp ψ‖ ≤ (1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) * ‖ψ‖ := by
  have hden : 0 < γ / (d : ℝ) ^ 2 + 1 := by positivity
  have hrhs : 0 ≤ (1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) * ‖ψ‖ := by positivity
  have hsq : ‖L.dlOp ψ‖ ^ 2 ≤ ((1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) * ‖ψ‖) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hden.le, inv_mul_eq_div]
    exact L.detectability_lemma_aav16_of_gap hd_pos hd hγ hgap hψ
  nlinarith [norm_nonneg (L.dlOp ψ)]

/-- **Iterated Sharp Detectability Lemma** ([AnshuAradVidick2016], Lemma 2):
for every `ℓ : ℕ`, `‖DL(H)^ℓ - Π_GS‖ ≤ (1 / √(γ / d² + 1))^ℓ`. -/
theorem detectability_lemma_aav16_pow_norm (L : LayeredProjectorHamiltonian H m g)
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ) (ℓ : ℕ) :
    ‖L.dlOp ^ ℓ - L.gsProj‖ ≤ (1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) ^ ℓ := by
  have hpow_orth : ∀ k : ℕ, ∀ φ ∈ L.groundSubspaceᗮ,
      ‖(L.dlOp ^ k) φ‖ ≤ (1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) ^ k * ‖φ‖ := fun k => by
    induction k with
    | zero => intro φ _; simp
    | succ k ih =>
      intro φ hφ
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_assoc]
      exact (L.norm_dlOp_le_of_gap hd_pos hd hγ hgap
        (L.dlOp_pow_mem_groundSubspace_orthogonal k hφ)).trans
        (mul_le_mul_of_nonneg_left (ih φ hφ) (by positivity))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  rw [L.dlOp_pow_sub_gsProj_apply ℓ ψ]
  exact (hpow_orth ℓ (ψ - L.gsProj ψ) (L.sub_gsProj_mem_orthogonal ψ)).trans
    (mul_le_mul_of_nonneg_left (L.norm_sub_gsProj_le ψ) (by positivity))

/-- **Sharp Detectability Lemma (spectral norm bound)** ([AnshuAradVidick2016], Lemma 2):
`‖DL(H) - Π_GS‖ ≤ 1 / √(γ / d² + 1)`. -/
theorem detectability_lemma_aav16_norm (L : LayeredProjectorHamiltonian H m g)
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ) :
    ‖L.dlOp - L.gsProj‖ ≤ 1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1) := by
  simpa only [pow_one] using L.detectability_lemma_aav16_pow_norm hd_pos hd hγ hgap 1

end GroundSubspace

/-! ### Sharp converse disturbance bounds -/

section Converse

private theorem dlPrefix_eq_prod (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g),
      L.dlPrefix k hk = (((List.finRange k).map (Fin.castLE hk)).reverse.map L.layerProj).prod
  | 0, _ => rfl
  | k + 1, hk => by
    rw [dlPrefix, List.finRange_succ_last, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, List.map_map,
      show (Fin.castLE hk ∘ Fin.castSucc : Fin k → Fin g) = Fin.castLE (Nat.le_of_succ_le hk)
        from funext fun _ => rfl,
      ← L.dlPrefix_eq_prod k (Nat.le_of_succ_le hk)]
    rfl

/-- Defining product expansion of `DL(H) = Π_{g-1} ⋯ Π_1 Π_0`. -/
theorem dlOp_eq_prod (L : LayeredProjectorHamiltonian H m g) :
    L.dlOp = ((List.finRange g).reverse.map L.layerProj).prod := by
  simpa only [dlOp, List.map_id'' (Fin.castLE_refl le_rfl)] using L.dlPrefix_eq_prod g le_rfl

private theorem norm_sq_one_sub_dlPrefix_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∀ (k : ℕ) (hk : k ≤ g),
      ‖(1 - L.dlPrefix k hk) ψ‖ ^ 2 ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k), ‖(1 - L.layerProj r) ψ‖ ^ 2
  | 0, _ => by simp [dlPrefix]
  | k + 1, hk => by
    have hsplit := Fin.sum_filter_val_lt_succ hk (fun _ => True)
      (fun r : Fin g => ‖(1 - L.layerProj r) ψ‖ ^ 2)
    simp only [and_true, ite_true] at hsplit
    rw [dlPrefix, hsplit, add_comm]
    exact (norm_sq_one_sub_mul_le (L.layerProj_isIdemp ⟨k, hk⟩)
      (L.layerProj_isSelfAdjoint ⟨k, hk⟩) _ ψ).trans
      (add_le_add le_rfl (L.norm_sq_one_sub_dlPrefix_le ψ k (Nat.le_of_succ_le hk)))

private theorem sum_norm_sq_one_sub_layerProj_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∑ r : Fin g, ‖(1 - L.layerProj r) ψ‖ ^ 2 ≤ L.energy ψ :=
  (Finset.sum_le_sum fun r _ => L.norm_sq_one_sub_layerProj_le r ψ).trans_eq <|
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).trans
      (L.energy_eq_sum_norm_sq ψ).symm

/-- **Sharp Converse Detectability Bound**: `‖(I - DL(H)) ψ‖² ≤ energy(ψ)`. -/
theorem detectability_lemma_converse (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖(1 - L.dlOp) ψ‖ ^ 2 ≤ L.energy ψ := by
  have h1 := L.norm_sq_one_sub_dlPrefix_le ψ g (le_refl g)
  rw [Finset.filter_true_of_mem fun r _ => r.isLt] at h1
  exact h1.trans (L.sum_norm_sq_one_sub_layerProj_le ψ)

/-- Square-root norm-drop converse: `‖ψ‖² - ‖DL(H) ψ‖² ≤ 2 ‖ψ‖ √(energy(ψ))`. -/
theorem norm_sq_sub_norm_sq_dlOp_le_sqrt (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2 ≤ 2 * ‖ψ‖ * Real.sqrt (L.energy ψ) := by
  have hdiff : ‖ψ‖ - ‖L.dlOp ψ‖ ≤ Real.sqrt (L.energy ψ) :=
    (norm_sub_norm_le ψ (L.dlOp ψ)).trans <|
      Real.le_sqrt_of_sq_le (L.detectability_lemma_converse ψ)
  have hle := L.norm_dlOp_le ψ
  have hmul := mul_le_mul (by linarith : ‖ψ‖ + ‖L.dlOp ψ‖ ≤ 2 * ‖ψ‖) hdiff (by linarith)
    (by positivity)
  linarith

private theorem norm_sq_sub_norm_sq_dlPrefix_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∀ (k : ℕ) (hk : k ≤ g),
      ‖ψ‖ ^ 2 - ‖L.dlPrefix k hk ψ‖ ^ 2 ≤ (((k : ℝ) * ((k : ℝ) + 1)) / 2) * L.energy ψ
  | 0, _ => by simp [dlPrefix]
  | k + 1, hk => by
    let r₀ : Fin g := ⟨k, hk⟩
    let ψk := L.dlPrefix k (Nat.le_of_succ_le hk) ψ
    have hpyth := norm_sq_eq_proj_add_one_sub (L.layerProj_isIdemp r₀)
      (L.layerProj_isSelfAdjoint r₀) ψk
    have hih := L.norm_sq_sub_norm_sq_dlPrefix_le ψ k (Nat.le_of_succ_le hk)
    have hstep_sq : ‖(1 - L.layerProj r₀) ψk‖ ^ 2 ≤ ((k : ℝ) + 1) * L.energy ψ := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hle : ‖(1 - L.layerProj r₀) ψ‖ ^ 2 ≤ ∑ r : Fin g, ‖(1 - L.layerProj r) ψ‖ ^ 2 :=
          Finset.single_le_sum (f := fun r : Fin g => ‖(1 - L.layerProj r) ψ‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ r₀)
        simpa only [ψk, dlPrefix, one_apply_eq_self, Nat.cast_zero, zero_add,
          one_mul] using hle.trans (L.sum_norm_sq_one_sub_layerProj_le ψ)
      · have hdecomp : (1 - L.layerProj r₀) ψk = (1 - L.layerProj r₀) ψ -
            (1 - L.layerProj r₀) ((1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ) := by
          rw [← map_sub]
          congr 1
          simp only [sub_apply, one_apply_eq_self, sub_sub_cancel, ψk]
        have htri : ‖(1 - L.layerProj r₀) ψk‖ ≤
            ‖(1 - L.layerProj r₀) ψ‖ + ‖(1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ‖ := by
          rw [hdecomp]
          linarith [norm_sub_le ((1 - L.layerProj r₀) ψ)
              ((1 - L.layerProj r₀) ((1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ)),
            norm_proj_le (one_sub_isIdemp (L.layerProj_isIdemp r₀))
              (one_sub_isSelfAdjoint (L.layerProj_isSelfAdjoint r₀))
              ((1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ)]
        have hsum_le : ‖(1 - L.layerProj r₀) ψ‖ ^ 2 +
            ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.val < k), ‖(1 - L.layerProj s) ψ‖ ^ 2 ≤
            L.energy ψ := by
          rw [← Finset.sum_insert (f := fun s : Fin g => ‖(1 - L.layerProj s) ψ‖ ^ 2)
            (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀,
              lt_self_iff_false, not_false_eq_true])]
          exact (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
            (L.sum_norm_sq_one_sub_layerProj_le ψ)
        have hpref := L.norm_sq_one_sub_dlPrefix_le ψ k (Nat.le_of_succ_le hk)
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
        have hE := L.energy_nonneg ψ
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          sq_nonneg (‖(1 - L.layerProj r₀) ψ‖ - ‖(1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ‖)]
    rw [dlPrefix, mul_apply_eq_comp, Nat.cast_add, Nat.cast_one]
    linarith

/-- Linear norm-drop converse: `‖ψ‖² - ‖DL(H) ψ‖² ≤ (g (g + 1) / 2) · energy(ψ)`
(sharp at `g = 1`, where it equals `energy(ψ)`). -/
theorem norm_sq_sub_norm_sq_dlOp_le_linear (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2 ≤ ((g * (g + 1) : ℝ) / 2) * L.energy ψ :=
  L.norm_sq_sub_norm_sq_dlPrefix_le ψ g (le_refl g)

end Converse

end LayeredProjectorHamiltonian

end Cslib.Quantum
