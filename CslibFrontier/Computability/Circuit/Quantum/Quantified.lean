/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform verifiers with independent mixed-state proofs

The proof registers are consecutive blocks after the classical input. All registers
outside those blocks are in their specified computational basis state. The joint
input is the tensor product of the independent proof density matrices and that
basis state, relabeled to the verifier's wire order.

## Main definitions

* `Cslib.Quantum.UniformQuantifiedVerifier`: a uniform circuit and proof layout.
* `Cslib.Quantum.UniformQuantifiedVerifier.inputDensity`: the joint initial state.
* `Cslib.Quantum.UniformQuantifiedVerifier.acceptProb`: unitary evolution and basis readout.
* `Cslib.Quantum.UniformQuantifiedVerifier.ofPhaseCircuitFamily`: a phase-gate circuit family
  viewed as a verifier with zero-width proof registers.
* `Cslib.Quantum.UniformQuantifiedVerifier.appendNot`: complement acceptance via a final NOT on
  qubit `0`.
* `Cslib.Quantum.UniformQuantifiedVerifier.appendUnused`: append an unused proof register by
  relabelling workspace wires.

## Main results

* `Cslib.Quantum.UniformQuantifiedVerifier.isDensityMatrix_inputDensity`: initialization
  produces a valid density matrix.
* `Cslib.Quantum.UniformQuantifiedVerifier.acceptProb_le_one`: acceptance probability is at most
  one.
* `Cslib.Quantum.UniformQuantifiedVerifier.acceptProb_of_mul_eq_zero`: empty proof blocks recover
  the underlying circuit's acceptance probability.
* `Cslib.Quantum.UniformQuantifiedVerifier.acceptProb_appendNot`: appending a NOT gate on qubit
  `0` complements the acceptance probability.
* `Cslib.Quantum.UniformQuantifiedVerifier.acceptProb_appendUnused`: appending an unused proof
  register preserves the acceptance probability.
-/

public section

namespace Cslib.Quantum

open scoped Kronecker
open Turing.MultiTapeTM

/-- A mixed proof of `p` qubits is a density operator on its computational basis. -/
abbrev MixedProof (p : ℕ) := {ρ : Matrix (Fin p → Bool) (Fin p → Bool) ℂ // IsDensityMatrix ρ}

/-- A uniform verifier with `k` consecutive equal-width proof registers after the input. -/
structure UniformQuantifiedVerifier (k : ℕ) extends UniformPhaseCircuitFamily where
  /-- Each proof register's separately computed width. -/
  proofWidth : ℕ → ℕ
  computableInPolyTime_proofWidth : ComputableInPolyTime proofWidth encUnary encUnary
  add_proofWidth_le : ∀ n, n + k * proofWidth n ≤ width n

namespace UniformQuantifiedVerifier

variable {k : ℕ} (V : UniformQuantifiedVerifier k)

private def proofWires (n : ℕ) : Fin (k * V.proofWidth n) ↪ Fin (V.width n) :=
  blockEmb n (V.add_proofWidth_le n)

private def splitProofs (n : ℕ) :
    (Fin (k * V.proofWidth n) → Bool) ≃ (Fin k → Fin (V.proofWidth n) → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

/-- Prepare the independent proof registers, the encoded input, and zero workspace. -/
@[expose] noncomputable def inputDensity (x : List Bool)
    (states : Fin k → MixedProof (V.proofWidth x.length)) :
    Matrix (Fin (V.width x.length) → Bool) (Fin (V.width x.length) → Bool) ℂ :=
  let e := blockEmb x.length (V.add_proofWidth_le x.length)
  let proofBasis :
      (Fin (k * V.proofWidth x.length) → Bool) ≃ (Fin k → Fin (V.proofWidth x.length) → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  let jointProof := (productDensity fun i => (states i).val).submatrix proofBasis proofBasis
  let fixedBits := fun j : {j // ¬∃ i, e i = j} => inputState (V.width x.length) x j.val
  (jointProof ⊗ₖ pureState (ket fixedBits)).submatrix (splitEquiv e) (splitEquiv e)

/-- Product-state initialization preserves positivity and total trace. -/
theorem isDensityMatrix_inputDensity (x : List Bool)
    (states : Fin k → MixedProof (V.proofWidth x.length)) :
    IsDensityMatrix (V.inputDensity x states) := by
  have hproof := isDensityMatrix_productDensity (fun i => (states i).val)
    (fun i => (states i).property)
  exact ((hproof.submatrix_equiv (V.splitProofs x.length)).kronecker
    (isDensityMatrix_pureState (norm_ket _))).submatrix_equiv (splitEquiv (V.proofWires x.length))

private noncomputable def finalDensity (x : List Bool)
    (states : Fin k → MixedProof (V.proofWidth x.length)) :
    Matrix (Fin (V.width x.length) → Bool) (Fin (V.width x.length) → Bool) ℂ :=
  densityConj (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length)).matrix.val
    (V.inputDensity x states)

private theorem isDensityMatrix_finalDensity (x : List Bool)
    (states : Fin k → MixedProof (V.proofWidth x.length)) :
    IsDensityMatrix (V.finalDensity x states) := by
  rw [finalDensity, densityConj_apply]
  exact (V.isDensityMatrix_inputDensity x states).conj_unitary
    (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length)).matrix.property

/-- Evolve the joint density matrix and sum the basis probabilities on accepting outcomes. -/
@[expose] noncomputable def acceptProb (x : List Bool)
    (states : Fin k → MixedProof (V.proofWidth x.length)) : ℝ :=
  ∑ y ∈ accepting (V.width x.length),
    POVM.basis.densityProb
      (densityConj (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length)).matrix.val
        (V.inputDensity x states)) y

/-- The sum of the accepting basis probabilities is at most one. -/
theorem acceptProb_le_one (x : List Bool) (states : Fin k → MixedProof (V.proofWidth x.length)) :
    V.acceptProb x states ≤ 1 := by
  have hfinal := V.isDensityMatrix_finalDensity x states
  calc
    V.acceptProb x states ≤ ∑ y, POVM.basis.densityProb (V.finalDensity x states) y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
        POVM.basis.densityProb_nonneg hfinal.posSemidef y
    _ = 1 := by rw [POVM.sum_densityProb, hfinal.trace_eq_one, Complex.one_re]

private theorem inputDensity_of_mul_eq_zero (x : List Bool) (hk : k * V.proofWidth x.length = 0)
    (states : Fin k → MixedProof (V.proofWidth x.length)) :
    V.inputDensity x states = pureState (ket (inputState (V.width x.length) x)) := by
  have hnoWire (j : Fin (V.width x.length)) : ¬∃ i, V.proofWires x.length i = j := by
    rintro ⟨i, -⟩
    exact absurd i.isLt (by omega)
  have hprod (u v : Fin k → Fin (V.proofWidth x.length) → Bool) :
      productDensity (fun i => (states i).val) u v = 1 := by
    rw [productDensity_apply]
    rcases Nat.mul_eq_zero.mp hk with rfl | hp
    · simp
    · refine Finset.prod_eq_one fun i _ => ?_
      have hsub : ∀ a b : Fin (V.proofWidth x.length) → Bool, a = b := fun a b =>
        funext fun j => absurd j.isLt (by omega)
      have htr := (states i).property.trace_eq_one
      rw [Matrix.trace, Finset.sum_eq_single (u i)] at htr
      · simpa [Matrix.diag_apply, hsub (v i) (u i)] using htr
      · intro b _ hb
        exact absurd (hsub b (u i)) hb
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hfixed (y : Fin (V.width x.length) → Bool) :
      ((splitEquiv (V.proofWires x.length) y).2 =
        fun j => inputState (V.width x.length) x j.val) ↔
        y = inputState (V.width x.length) x := by
    constructor
    · intro h
      funext j
      exact congrFun h ⟨j, hnoWire j⟩
    · rintro rfl
      rfl
  ext y z
  dsimp only [proofWires] at hfixed
  simp only [inputDensity, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hprod, one_mul,
    pureState_apply, ket_apply]
  exact congrArg₂ (· * ·) (if_congr (hfixed y) rfl rfl)
    (congrArg star (if_congr (hfixed z) rfl rfl))

/-- When the combined proof block has zero width, the verifier's acceptance probability agrees
with running its underlying phase-gate circuit on the classical input. -/
theorem acceptProb_of_mul_eq_zero (x : List Bool) (hk : k * V.proofWidth x.length = 0)
    (states : Fin k → MixedProof (V.proofWidth x.length)) :
    V.acceptProb x states =
      measureProb (Circuit.run (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
        (inputState (V.width x.length) x)) (accepting (V.width x.length)) := by
  have hrun :
      (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length)).matrix.val.toEuclideanLin
        (ket (inputState (V.width x.length) x)) =
      Circuit.run (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
        (inputState (V.width x.length) x) := by
    ext y
    rfl
  simp only [acceptProb]
  rw [V.inputDensity_of_mul_eq_zero x hk states, densityConj_pureState, hrun]
  simp only [POVM.densityProb_pureState, POVM.prob_basis, measureProb]

/-- A uniform family of phase-gate circuits viewed as a verifier with `k` zero-width proof
registers. -/
@[expose] def ofPhaseCircuitFamily (k : ℕ) (F : UniformPhaseCircuitFamily) :
    UniformQuantifiedVerifier k where
  toUniformPhaseCircuitFamily := F
  proofWidth _ := 0
  computableInPolyTime_proofWidth := .const 0
  add_proofWidth_le n := by simpa using F.le_width n

/-- The verifier with a final NOT gate on qubit `0`, complementing its acceptance probability. -/
@[expose] def appendNot : UniformQuantifiedVerifier k where
  width := V.width
  gates n := V.gates n ++ [⟨false, ⟨false, 0, []⟩⟩]
  computableInPolyTime_width := V.computableInPolyTime_width
  computableInPolyTime_gates := by
    have _ := V.computableInPolyTime_gates
    polytime
  le_width := V.le_width
  width_pos := V.width_pos
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact V.wellFormed n g hg
    · rw [List.mem_singleton.mp hg]
      simp [PhaseGateCode.WellFormed, GateCode.WellFormed, V.width_pos n]
  proofWidth := V.proofWidth
  computableInPolyTime_proofWidth := V.computableInPolyTime_proofWidth
  add_proofWidth_le := V.add_proofWidth_le

/-- Appending a final NOT gate on qubit `0` complements the acceptance probability. -/
@[simp] theorem acceptProb_appendNot (x : List Bool)
    (states : Fin k → MixedProof (V.proofWidth x.length)) :
    V.appendNot.acceptProb x states = 1 - V.acceptProb x states := by
  have hm : 0 < V.width x.length := V.width_pos x.length
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? (V.width x.length) ⟨false, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
      (by simp [GateCode.WellFormed, hm]))
  let U := (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length)).matrix
  let final := V.finalDensity x states
  have hfinal : IsDensityMatrix final := V.isDensityMatrix_finalDensity x states
  have hmat :
      (Circuit.ofPhaseCodes (V.width x.length)
        (V.gates x.length ++ [⟨false, ⟨false, 0, []⟩⟩])).matrix.val = g.matrix.val * U.val := by
    have hcodes :
        Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length ++ [⟨false, ⟨false, 0, []⟩⟩]) =
          Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length) ++ [g] := by
      simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, hg]
    rw [hcodes, Circuit.matrix_append]
    simp [U]
  let flip : (Fin (V.width x.length) → Bool) → Fin (V.width x.length) → Bool :=
    fun y => Function.update y ⟨0, hm⟩ (!y ⟨0, hm⟩)
  have hflip : Function.Involutive flip := fun y =>
    funext fun j => by by_cases hj : j = ⟨0, hm⟩ <;> simp [flip, hj]
  have hrow (y z : Fin (V.width x.length) → Bool) :
      g.matrix.val y z = if z = flip y then 1 else 0 := by
    have hket : g.eval (ket z) = ket (flip z) := by
      simpa only [List.all_nil, Bool.xor_true] using GateCode.eval_toPlacedGate_ket hg hm z
    rw [← g.eval_ket_apply, hket, ket_apply]
    exact if_congr (eq_comm.trans hflip.eq_iff) rfl rfl
  have hrow_star (y z : Fin (V.width x.length) → Bool) :
      star (g.matrix.val y z) = if z = flip y then 1 else 0 := by
    rw [hrow]; split_ifs <;> simp
  have hprob (y : Fin (V.width x.length) → Bool) :
      POVM.basis.densityProb (densityConj g.matrix.val final) y =
        POVM.basis.densityProb final (flip y) := by
    simp only [POVM.densityProb_basis, densityConj_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hrow_star]
    simp only [hrow, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_compl :
      ∑ y ∈ accepting (V.width x.length),
          POVM.basis.densityProb (densityConj g.matrix.val final) y =
        ∑ y ∈ (accepting (V.width x.length))ᶜ, POVM.basis.densityProb final y := by
    simp_rw [hprob]
    refine Finset.sum_nbij' flip flip
      (fun y hy => by
        rw [Finset.mem_compl, mem_accepting hm]
        simp [flip, (mem_accepting hm).mp hy])
      (fun y hy => by
        rw [Finset.mem_compl, mem_accepting hm] at hy
        simpa [mem_accepting hm, flip] using hy)
      (fun y _ => hflip y) (fun y _ => hflip y) (fun _ _ => rfl)
  have htotal :
      (∑ y ∈ accepting (V.width x.length), POVM.basis.densityProb final y) +
        ∑ y ∈ (accepting (V.width x.length))ᶜ, POVM.basis.densityProb final y = 1 := by
    rw [Finset.sum_add_sum_compl, POVM.sum_densityProb, hfinal.trace_eq_one, Complex.one_re]
  have haccept : V.appendNot.acceptProb x states =
      ∑ y ∈ accepting (V.width x.length),
        POVM.basis.densityProb (densityConj g.matrix.val final) y := by
    dsimp only [acceptProb, appendNot]
    rw [hmat, densityConj_mul]
    rfl
  rw [haccept, hsum_compl]
  change _ = 1 - ∑ y ∈ accepting (V.width x.length), POVM.basis.densityProb final y
  linarith

private def insertGap (cut shift w : ℕ) : ℕ :=
  if w < cut then w else w + shift

private def insertGapEmb {m : ℕ} (cut shift : ℕ) : Fin m ↪ Fin (m + shift) :=
  ⟨fun w => ⟨insertGap cut shift w.val, by unfold insertGap; split_ifs <;> omega⟩, by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp only [insertGap] at hv
    exact Fin.ext (by split_ifs at hv <;> omega)⟩

private theorem insertGapEmb_apply_val {m cut shift : ℕ} (w : Fin m) :
    (insertGapEmb cut shift w : ℕ) = if w.val < cut then w.val else w.val + shift :=
  rfl

private theorem insertGapEmb_val_of_lt {m cut shift : ℕ} {w : Fin m} (hw : w.val < cut) :
    (insertGapEmb cut shift w : ℕ) = w.val := by
  rw [insertGapEmb_apply_val, ite_eq_left hw]

private theorem insertGapEmb_val_of_le {m cut shift : ℕ} {w : Fin m} (hw : cut ≤ w.val) :
    (insertGapEmb cut shift w : ℕ) = w.val + shift := by
  rw [insertGapEmb_apply_val, ite_eq_right (by omega)]

private def gapBlockEmb {m cut shift : ℕ} (hcut : cut ≤ m) : Fin shift ↪ Fin (m + shift) :=
  blockEmb cut (by omega)

private theorem gapBlockEmb_apply_val {m cut shift : ℕ} (hcut : cut ≤ m) (r : Fin shift) :
    (gapBlockEmb hcut r : ℕ) = r.val + cut :=
  rfl

private theorem insertGapEmb_ne_gapBlockEmb {m cut shift : ℕ} (hcut : cut ≤ m)
    (i : Fin m) (r : Fin shift) :
    insertGapEmb cut shift i ≠ gapBlockEmb hcut r := by
  intro h
  have hv := congrArg Fin.val h
  rw [insertGapEmb_apply_val, gapBlockEmb_apply_val] at hv
  have := r.isLt
  split_ifs at hv <;> omega

private def insertGapComplEquiv {m cut shift : ℕ} (hcut : cut ≤ m) :
    {j : Fin (m + shift) // ¬∃ i : Fin m, insertGapEmb cut shift i = j} ≃ Fin shift where
  toFun j := ⟨j.val.val - cut, by
    have hjlt := j.val.isLt
    by_contra hlt
    by_cases hj : j.val.val < cut
    · exact j.property ⟨⟨j.val.val, by omega⟩,
        Fin.ext (insertGapEmb_val_of_lt (w := ⟨j.val.val, by omega⟩) hj)⟩
    · refine j.property ⟨⟨j.val.val - shift, by omega⟩, Fin.ext ?_⟩
      rw [insertGapEmb_val_of_le (show cut ≤ j.val.val - shift by omega)]
      change j.val.val - shift + shift = j.val.val
      omega⟩
  invFun r := ⟨gapBlockEmb hcut r, fun ⟨i, hi⟩ => insertGapEmb_ne_gapBlockEmb hcut i r hi⟩
  left_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hjlt := j.val.isLt
    have hge : cut ≤ j.val.val := by
      by_contra hlt
      exact j.property ⟨⟨j.val.val, by omega⟩,
        Fin.ext (insertGapEmb_val_of_lt (w := ⟨j.val.val, by omega⟩)
          (by change j.val.val < cut; omega))⟩
    change (gapBlockEmb hcut ⟨j.val.val - cut, _⟩ : ℕ) = j.val.val
    rw [gapBlockEmb_apply_val]
    change j.val.val - cut + cut = j.val.val
    omega
  right_inv r := by
    apply Fin.ext
    change (gapBlockEmb hcut r : ℕ) - cut = r.val
    rw [gapBlockEmb_apply_val]
    omega

private noncomputable def insertGapSplitEquiv {m cut shift : ℕ} (hcut : cut ≤ m) :
    (Fin (m + shift) → Bool) ≃ (Fin m → Bool) × (Fin shift → Bool) :=
  (splitEquiv (insertGapEmb cut shift)).trans
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (insertGapComplEquiv hcut) (Equiv.refl Bool)))

private theorem matrix_mapWires_insertGap {m cut shift : ℕ} (hcut : cut ≤ m) (C : Circuit m) :
    (Circuit.matrix (C.mapWires (insertGapEmb cut shift)) : Matrix _ _ ℂ) =
      ((Circuit.matrix C : Matrix _ _ ℂ) ⊗ₖ
        (1 : Matrix (Fin shift → Bool) (Fin shift → Bool) ℂ)).submatrix
          (insertGapSplitEquiv hcut) (insertGapSplitEquiv hcut) := by
  ext y z
  have hagree : AgreeOff (insertGapEmb cut shift) y z ↔
      (insertGapSplitEquiv hcut y).2 = (insertGapSplitEquiv hcut z).2 := by
    constructor
    · intro h
      funext r
      exact h (gapBlockEmb hcut r) (fun i => insertGapEmb_ne_gapBlockEmb hcut i r)
    · intro h j hj
      have hj' : ¬∃ i : Fin m, insertGapEmb cut shift i = j := by simpa using hj
      have hjeq : j = gapBlockEmb hcut (insertGapComplEquiv hcut ⟨j, hj'⟩) :=
        (congrArg Subtype.val ((insertGapComplEquiv hcut).symm_apply_apply ⟨j, hj'⟩)).symm
      rw [hjeq]
      exact congrFun h (insertGapComplEquiv hcut ⟨j, hj'⟩)
  rw [Circuit.matrix_mapWires]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    insertGapSplitEquiv, Equiv.trans_apply, mul_ite, mul_one, mul_zero]
  exact if_congr hagree rfl rfl

private theorem wellFormed_relabel_insertGap {m cut shift : ℕ} {c : PhaseGateCode}
    (hc : c.WellFormed m) :
    (c.relabel (insertGap cut shift)).WellFormed (m + shift) := by
  have hfinj : Function.Injective (insertGap cut shift) := by
    intro a b hab
    dsimp only [insertGap] at hab
    split_ifs at hab <;> omega
  have hflt {w : ℕ} (hw : w < m) : insertGap cut shift w < m + shift := by
    dsimp only [insertGap]; split_ifs <;> omega
  have hlist {t : ℕ} {cs : List ℕ} {bound : ℕ}
      (h : cs.length ≤ bound ∧ (t :: cs).Nodup ∧ ∀ i ∈ t :: cs, i < m) :
      (cs.map (insertGap cut shift)).length ≤ bound ∧
        (insertGap cut shift t :: cs.map (insertGap cut shift)).Nodup ∧
        ∀ i ∈ insertGap cut shift t :: cs.map (insertGap cut shift), i < m + shift := by
    refine ⟨by simpa using h.1, by simpa [List.map_cons] using h.2.1.map hfinj, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact hflt (h.2.2 t List.mem_cons_self)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
      exact hflt (h.2.2 w (List.mem_cons_of_mem _ hw))
  match c, hc with
  | ⟨false, ⟨true, t, []⟩⟩, ⟨ht, rfl⟩ => exact ⟨hflt ht, rfl⟩
  | ⟨false, ⟨true, _, _ :: _⟩⟩, ⟨_, hnil⟩ => exact absurd hnil (List.cons_ne_nil _ _)
  | ⟨false, ⟨false, _, _⟩⟩, h => exact hlist h
  | ⟨true, ⟨_, _, _⟩⟩, h => exact hlist h

private theorem computableInPolyTime_relabel_insertGap {cut shift : ℕ → ℕ}
    {gates : ℕ → List PhaseGateCode}
    (hcut : ComputableInPolyTime cut encUnary encUnary)
    (hshift : ComputableInPolyTime shift encUnary encUnary)
    (hgates : ComputableInPolyTime gates encUnary (encList encPhaseGateCode)) :
    ComputableInPolyTime
      (fun n => (gates n).map (PhaseGateCode.relabel (insertGap (cut n) (shift n))))
      encUnary (encList encPhaseGateCode) := by
  polytime [PhaseGateCode.relabel, GateCode.relabel, insertGap]

/-- Append one unused proof register after the existing `k + 1` proof registers, shifting the
workspace wires above the new block while preserving acceptance probabilities. -/
@[expose] def appendUnused {k : ℕ} (V : UniformQuantifiedVerifier (k + 1)) :
    UniformQuantifiedVerifier (k + 2) where
  width n := V.width n + V.proofWidth n
  gates n := (V.gates n).map
    (PhaseGateCode.relabel fun w =>
      if w < n + (k + 1) * V.proofWidth n then w else w + V.proofWidth n)
  computableInPolyTime_width := by
    have _ := V.computableInPolyTime_width
    have _ := V.computableInPolyTime_proofWidth
    polytime
  computableInPolyTime_gates := by
    have _ := V.computableInPolyTime_proofWidth
    exact computableInPolyTime_relabel_insertGap (by polytime)
      V.computableInPolyTime_proofWidth V.computableInPolyTime_gates
  le_width n := Nat.le_trans (V.le_width n) (Nat.le_add_right _ _)
  width_pos n := Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)
  wellFormed n c hc := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact wellFormed_relabel_insertGap (V.wellFormed n g hg)
  proofWidth := V.proofWidth
  computableInPolyTime_proofWidth := V.computableInPolyTime_proofWidth
  add_proofWidth_le n := by
    have := V.add_proofWidth_le n
    have : n + (k + 2) * V.proofWidth n = n + (k + 1) * V.proofWidth n + V.proofWidth n := by ring
    omega

private theorem inputDensity_apply {k : ℕ} (V : UniformQuantifiedVerifier k) (x : List Bool)
    (states : Fin k → MixedProof (V.proofWidth x.length))
    (y z : Fin (V.width x.length) → Bool) :
    V.inputDensity x states y z =
      (∏ i, (states i).val
        (V.splitProofs x.length (y ∘ V.proofWires x.length) i)
        (V.splitProofs x.length (z ∘ V.proofWires x.length) i)) *
      ((if (splitEquiv (V.proofWires x.length) y).2 =
          fun j => inputState (V.width x.length) x j.val then 1 else 0) *
        star (if (splitEquiv (V.proofWires x.length) z).2 =
          fun j => inputState (V.width x.length) x j.val then 1 else 0)) := by
  simp only [inputDensity, proofWires, splitProofs, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, productDensity_apply, splitEquiv_apply_fst, pureState_apply,
    ket_apply]
  exact congrArg₂ (· * ·) rfl
    (congrArg₂ (· * ·) (if_congr Iff.rfl rfl rfl) (congrArg star (if_congr Iff.rfl rfl rfl)))

private theorem inputDensity_appendUnused {k : ℕ} (V : UniformQuantifiedVerifier (k + 1))
    (x : List Bool) (states : Fin (k + 2) → MixedProof (V.proofWidth x.length)) :
    (V.appendUnused.inputDensity x states :
        Matrix (Fin (V.width x.length + V.proofWidth x.length) → Bool)
          (Fin (V.width x.length + V.proofWidth x.length) → Bool) ℂ) =
      (V.inputDensity x (Fin.init states) ⊗ₖ (states (Fin.last (k + 1))).val).submatrix
        (insertGapSplitEquiv (V.add_proofWidth_le x.length))
        (insertGapSplitEquiv (V.add_proofWidth_le x.length)) := by
  let n := x.length
  let m := V.width n
  let p := V.proofWidth n
  let cut := n + (k + 1) * p
  let hcut : cut ≤ m := V.add_proofWidth_le n
  let e : Fin m ↪ Fin (m + p) := insertGapEmb cut p
  let e' : (Fin (m + p) → Bool) ≃ (Fin m → Bool) × (Fin p → Bool) := insertGapSplitEquiv hcut
  let pw' : Fin ((k + 2) * p) ↪ Fin (m + p) := V.appendUnused.proofWires n
  have hmul : (k + 2) * p = (k + 1) * p + p := by ring
  have hinputState (j : Fin m) : inputState (m + p) x (e j) = inputState m x j := by
    simp only [inputState, List.getD_eq_getElem?_getD]
    by_cases hjn : j.val < n
    · rw [insertGapEmb_val_of_lt (by omega)]
    · have hge : n ≤ (e j : ℕ) := by
        rw [insertGapEmb_apply_val]
        split_ifs <;> omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hfixed_iff (y : Fin (m + p) → Bool) :
      ((splitEquiv pw' y).2 = fun j => inputState (m + p) x j.val) ↔
        ((splitEquiv (V.proofWires n) (y ∘ e)).2 = fun j => inputState m x j.val) := by
    constructor
    · intro h
      funext j
      have hnot' : ¬∃ i, pw' i = e j.val := by
        rintro ⟨i, hi⟩
        have hi_lt : i.val < (k + 2) * p := i.isLt
        have hv : i.val + n = (e j.val : ℕ) := congrArg Fin.val hi
        rw [insertGapEmb_apply_val] at hv
        have hjnot : ¬(n ≤ j.val.val ∧ j.val.val < cut) := by
          rintro ⟨h1, h2⟩
          exact j.property ⟨⟨j.val.val - n, by change j.val.val - n < (k + 1) * p; omega⟩,
            Fin.ext (by change (j.val.val - n) + n = j.val.val; omega)⟩
        split_ifs at hv <;> omega
      simpa [hinputState j.val] using congrFun h ⟨e j.val, hnot'⟩
    · intro h
      funext j
      have hj_in_e : ∃ i : Fin m, e i = j.val := by
        by_contra hno
        have hlast :=
          congrArg Subtype.val ((insertGapComplEquiv hcut).symm_apply_apply ⟨j.val, hno⟩)
        set r := insertGapComplEquiv hcut ⟨j.val, hno⟩
        have hr_lt : r.val < p := r.isLt
        exact j.property ⟨⟨(k + 1) * p + r.val, by omega⟩, Fin.ext (by
          have hv : (gapBlockEmb hcut r : ℕ) = j.val.val := congrArg Fin.val hlast
          rw [gapBlockEmb_apply_val] at hv
          change ((k + 1) * p + r.val) + n = j.val.val
          omega)⟩
      obtain ⟨i, hi⟩ := hj_in_e
      have hinot : ¬∃ q, V.proofWires n q = i := by
        rintro ⟨q, rfl⟩
        have hq_lt : q.val < (k + 1) * p := q.isLt
        have hqlt : (V.proofWires n q : ℕ) < cut := by
          change q.val + n < n + (k + 1) * p; omega
        have heq : (e (V.proofWires n q) : ℕ) = (V.proofWires n q : ℕ) :=
          insertGapEmb_val_of_lt hqlt
        exact j.property ⟨⟨q.val, by omega⟩, Fin.ext (by
          change q.val + n = j.val.val
          have hi' := congrArg Fin.val hi
          rw [heq] at hi'
          exact hi')⟩
      have hstep := congrFun h ⟨i, hinot⟩
      change y j.val = inputState (m + p) x j.val
      change y (e i) = inputState m x i at hstep
      rw [← hi, hstep, hinputState i]
  have hsplit_cast (y : Fin (m + p) → Bool) (i : Fin (k + 1)) (r : Fin p) :
      V.appendUnused.splitProofs n (y ∘ pw') i.castSucc r =
        V.splitProofs n ((y ∘ e) ∘ V.proofWires n) i r := by
    have hlt : (V.proofWires n (finProdFinEquiv (i, r)) : ℕ) < cut := by
      have := (finProdFinEquiv (i, r)).isLt
      change (finProdFinEquiv (i, r) : ℕ) + n < n + (k + 1) * p
      omega
    have hidx : (pw' (finProdFinEquiv (i.castSucc, r)) : ℕ) =
        (e (V.proofWires n (finProdFinEquiv (i, r))) : ℕ) := by
      rw [insertGapEmb_val_of_lt hlt]
      rfl
    exact congrArg y (Fin.ext hidx)
  have hsplit_last (y : Fin (m + p) → Bool) (r : Fin p) :
      V.appendUnused.splitProofs n (y ∘ pw') (Fin.last (k + 1)) r = (e' y).2 r := by
    have hidx : (pw' (finProdFinEquiv (Fin.last (k + 1), r)) : ℕ) = (gapBlockEmb hcut r : ℕ) := by
      change (r.val + p * (k + 1)) + n = r.val + (n + (k + 1) * p)
      ring
    exact congrArg y (Fin.ext hidx)
  have he'1 (u : Fin (m + p) → Bool) :
      (insertGapSplitEquiv (V.add_proofWidth_le x.length) u).1 = u ∘ e := rfl
  refine Matrix.ext fun (y z : Fin (m + p) → Bool) => ?_
  rw [V.appendUnused.inputDensity_apply x states y z, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, V.inputDensity_apply x (Fin.init states), he'1, he'1,
    Fin.prod_univ_castSucc]
  have hprod_eq :
      (∏ i : Fin (k + 1), (states i.castSucc).val
        (V.appendUnused.splitProofs n (y ∘ pw') i.castSucc)
        (V.appendUnused.splitProofs n (z ∘ pw') i.castSucc)) =
      ∏ i : Fin (k + 1), (Fin.init states i).val
        (V.splitProofs n ((y ∘ e) ∘ V.proofWires n) i)
        (V.splitProofs n ((z ∘ e) ∘ V.proofWires n) i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [funext (hsplit_cast y i), funext (hsplit_cast z i)]; rfl
  have hlast_eq :
      (states (Fin.last (k + 1))).val
        (V.appendUnused.splitProofs n (y ∘ pw') (Fin.last (k + 1)))
        (V.appendUnused.splitProofs n (z ∘ pw') (Fin.last (k + 1))) =
      (states (Fin.last (k + 1))).val (e' y).2 (e' z).2 := by
    rw [funext (hsplit_last y), funext (hsplit_last z)]
  rw [show ∀ a b c d : ℂ, a * b * (c * star d) = a * (c * star d) * b from fun _ _ _ _ => by ring]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) hprod_eq
      (congrArg₂ (· * ·) (if_congr (hfixed_iff y) rfl rfl)
        (congrArg star (if_congr (hfixed_iff z) rfl rfl))))
    hlast_eq

/-- Appending an unused proof register preserves acceptance probabilities, depending only on the
first `k + 1` proofs. -/
@[simp] theorem acceptProb_appendUnused {k : ℕ} (V : UniformQuantifiedVerifier (k + 1))
    (x : List Bool) (states : Fin (k + 2) → MixedProof (V.proofWidth x.length)) :
    V.appendUnused.acceptProb x states = V.acceptProb x (Fin.init states) := by
  let n := x.length
  let m := V.width n
  let p := V.proofWidth n
  let cut := n + (k + 1) * p
  let hcut : cut ≤ m := V.add_proofWidth_le n
  let e : Fin m ↪ Fin (m + p) := insertGapEmb cut p
  let e' : (Fin (m + p) → Bool) ≃ (Fin m → Bool) × (Fin p → Bool) := insertGapSplitEquiv hcut
  let U := (Circuit.ofPhaseCodes m (V.gates n)).matrix
  let U' := (Circuit.ofPhaseCodes (m + p) (V.appendUnused.gates n)).matrix
  let init' : Matrix (Fin (m + p) → Bool) (Fin (m + p) → Bool) ℂ :=
    V.appendUnused.inputDensity x states
  let τ : Matrix (Fin p → Bool) (Fin p → Bool) ℂ := (states (Fin.last (k + 1))).val
  let final := densityConj U.val (V.inputDensity x (Fin.init states))
  have hU' : U'.val = (U.val ⊗ₖ (1 : Matrix (Fin p → Bool) (Fin p → Bool) ℂ)).submatrix e' e' := by
    have hcirc : Circuit.ofPhaseCodes (m + p) (V.appendUnused.gates n) =
        (Circuit.ofPhaseCodes m (V.gates n)).mapWires e :=
      Circuit.ofPhaseCodes_map_relabel e (insertGap cut p) (fun _ => rfl) (V.wellFormed n)
    change (Circuit.matrix (Circuit.ofPhaseCodes (m + p) (V.appendUnused.gates n))).val = _
    rw [hcirc]
    exact matrix_mapWires_insertGap hcut _
  have hinit : init' = (V.inputDensity x (Fin.init states) ⊗ₖ τ).submatrix e' e' :=
    V.inputDensity_appendUnused x states
  have hfinal' : densityConj U'.val init' = (final ⊗ₖ τ).submatrix e' e' := by
    rw [densityConj_apply, hU', hinit, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, ← densityConj_apply]
  have hm : 0 < m := V.width_pos n
  have he0 : e ⟨0, hm⟩ = ⟨0, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩ := by
    apply Fin.ext
    rw [insertGapEmb_apply_val]
    change (if 0 < n + (k + 1) * p then 0 else 0 + p) = 0
    by_cases hp : p = 0
    · simp [hp]
    · rw [ite_eq_left (by
        have := Nat.mul_pos (by omega : 0 < k + 1) (Nat.pos_of_ne_zero hp)
        omega)]
  have hacc_iff (y : Fin (m + p) → Bool) : y ∈ accepting (m + p) ↔ (e' y).1 ∈ accepting m := by
    rw [mem_accepting (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)), mem_accepting hm]
    change y ⟨0, _⟩ = true ↔ y (e ⟨0, hm⟩) = true
    rw [he0]
  have hsum :
      ∑ y ∈ accepting (m + p), POVM.basis.densityProb ((final ⊗ₖ τ).submatrix e' e') y =
        ∑ ab ∈ accepting m ×ˢ (Finset.univ : Finset (Fin p → Bool)),
          (final ab.1 ab.1 * τ ab.2 ab.2).re := by
    refine Finset.sum_nbij' (fun y => e' y) (fun ab => e'.symm ab)
      (fun y hy => Finset.mem_product.mpr ⟨(hacc_iff y).mp hy, Finset.mem_univ _⟩)
      (fun ab hab => (hacc_iff (e'.symm ab)).mpr (by simpa using (Finset.mem_product.mp hab).1))
      (fun y _ => e'.symm_apply_apply y)
      (fun ab _ => e'.apply_symm_apply ab)
      (fun y _ => by simp [POVM.densityProb_basis])
  change ∑ y ∈ accepting (m + p), POVM.basis.densityProb (densityConj U'.val init') y =
    ∑ a ∈ accepting m, POVM.basis.densityProb final a
  rw [hfinal', hsum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Complex.re_sum, ← Finset.mul_sum]
  have htr : ∑ b : Fin p → Bool, τ b b = 1 := (states (Fin.last (k + 1))).property.trace_eq_one
  rw [htr, mul_one, POVM.densityProb_basis]

end UniformQuantifiedVerifier
end Cslib.Quantum
