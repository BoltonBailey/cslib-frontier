/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.Observables
import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.CappedNet
import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.AcceptCutBounds
import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.StateLinearCutBounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRankSubmodularity

/-!
# Packaged compiled wire-segment tensor networks for quantum circuits

Packages the degree-`d` (`d ∈ {3, 4}`) compiled wire-segment multigraph (`CompiledQuantumNet`)
together with its vertex count, bounds on `connectedRankOn` for closed sets,
and single-cut correlation, sign-rank, fidelity and output-support bounds
(`exists_compiledQuantumNet`, `CompiledQuantumNet.cutRank_linBlockMatrix_le`).

## Main definitions

* `Cslib.Circuits.Frontier.CompiledQuantumNet`: packaged finite degree-`d` wire network compiled
  from `C : Quantum.Circuit N` together with its closed-set and single-cut bounds.

## Main results

* `Cslib.Circuits.Frontier.exists_compiledQuantumNet`: compiles any `AllBondRankTwo` (`d = 3`) or
  `TwoLocal` (`d = 4`) quantum circuit into a `CompiledQuantumNet`.
* `Cslib.Circuits.Frontier.CompiledQuantumNet.cutRank_linBlockMatrix_le`: sharp single-cut
  linear-synthesis cut-rank bound allowing arbitrary output garbage and input-dependent phases.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset Kronecker

/-! ### Packaged compiled wire network for quantum circuits -/

open Classical in
/-- Packaged finite degree-`d` wire-segment multigraph compiled from `C : Quantum.Circuit N`
with data qubits `e : Fin n ↪ Fin N` and extra tracked qubit `q_extra : Fin N`, bundling the
vertex bound, closed-set inequalities and single-cut rank/correlation/fidelity bounds.
The leaf inequalities use `connectedRankOn` on closed sets with at least as many edges as vertices
minus one. On a single connected component this term equals its cycle rank. -/
structure CompiledQuantumNet {n N : ℕ} (d : ℕ) (e : Fin n ↪ Fin N) (q_extra : Fin N)
    (C : Quantum.Circuit N) where
  /-- Vertex type of the compiled wire network. -/
  V : Type
  /-- Edge type of the compiled wire network. -/
  E : Type
  instFV : Fintype V
  instFE : Fintype E
  instDE : DecidableEq E
  /-- Underlying loopless degree-`d` multigraph. -/
  G : Multigraph V E
  loopless : G.Loopless
  maxDeg : G.MaxDegreeLE d
  card_V_le : (Nat.card V : ℝ) ≤ 2 * n + 6 * (twoQubitCount C : ℝ) + 2
  /-- Input leaf vertices of the `n` data qubits. -/
  leafIn : Fin n ↪ V
  /-- Output leaf vertices of the `n` data qubits. -/
  leafOut : Fin n ↪ V
  /-- Joint `2 * n` input/output leaf vertices (`inl2n` = inputs, `inr2n` = outputs). -/
  leaf2n : Fin (2 * n) ↪ V
  leaf2n_inl : ∀ i : Fin n, leaf2n (inl2n n i) = leafIn i
  leaf2n_inr : ∀ j : Fin n, leaf2n (inr2n n j) = leafOut j
  /-- The connected rank expression plus the number of input leaves in a closed set. -/
  connectedRankOn_leafIn_le : ∀ Comp : Set V, G.edgeCut Comp = ∅ →
    Comp.ncard ≤ (G.touching Comp).ncard + 1 →
    G.connectedRankOn Comp + {i : Fin n | leafIn i ∈ Comp}.ncard ≤ twoQubitCount C + 1
  /-- The corresponding bound counting output leaves. -/
  connectedRankOn_leafOut_le : ∀ Comp : Set V, G.edgeCut Comp = ∅ →
    Comp.ncard ≤ (G.touching Comp).ncard + 1 →
    G.connectedRankOn Comp + {i : Fin n | leafOut i ∈ Comp}.ncard ≤ twoQubitCount C + 1
  /-- Counting both kinds of leaves doubles the rank term and the bound. -/
  connectedRankOn_leaf2n_le : ∀ Comp : Set V, G.edgeCut Comp = ∅ →
    Comp.ncard ≤ (G.touching Comp).ncard + 1 →
    2 * G.connectedRankOn Comp + {k : Fin (2 * n) | leaf2n k ∈ Comp}.ncard ≤
      2 * (twoQubitCount C + 1)
  sq_quantumCorrelation_mul_le : ∀ (x₀ : Fin N → Bool) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Set V),
    quantumCorrelation {x | BitString.quadForm Q x} (quantumAcceptProb C q_extra e x₀) ^ 2 *
      (2 : ℝ) ^ (Q + Qᵀ).cutRank {i | leafIn i ∈ P} ≤
      4 * (4 : ℝ) ^ (G.edgeCut P).ncard
  signRank_uqp_le : ∀ (x₀ : Fin N → Bool) {f : (Fin n → Bool) → Bool} {θ : ℝ},
    (∀ x, if f x then θ < quantumAcceptProb C q_extra e x₀ x
      else quantumAcceptProb C q_extra e x₀ x < θ) →
    ∀ P : Set V,
    Communication.signRank (fun (a : {i | leafIn i ∈ P} → Bool)
        (b : ↥{i | leafIn i ∈ P}ᶜ → Bool) =>
      f ((Equiv.piEquivPiSubtypeProd (· ∈ {i | leafIn i ∈ P}) fun _ => Bool).symm (a, b))) ≤
      3 * 4 ^ (G.edgeCut P).ncard
  sq_fidelity_phaseState_mul_le : ∀ (x₀ : Fin N → Bool) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Set V),
    ‖inner ℂ (phaseState Q e x₀) (C.run x₀)‖ ^ 2 *
      (2 : ℝ) ^ (Q + Qᵀ).cutRank {i | leafOut i ∈ P} ≤
      4 * (2 : ℝ) ^ (G.edgeCut P).ncard
  card_le_of_output_support_cut : ∀ (x₀ : Fin N → Bool) {f : (Fin n → Bool) → (Fin n → Bool)},
    (∀ x y, (C.run (Quantum.glue e x x₀)).ofLp y ≠ 0 → y ∘ e = f x) →
    ∀ (P : Set V) (S : Set (Fin n → Bool)),
    (∀ x ∈ S, ∀ x' ∈ S,
      f (fun k => if leafIn k ∈ P then x k else x' k) =
        (fun k => if leafOut k ∈ P then f x k else f x' k) →
      x = x') →
    S.ncard ≤ 2 ^ (G.edgeCut P).ncard

attribute [instance] CompiledQuantumNet.instFV CompiledQuantumNet.instFE CompiledQuantumNet.instDE

/-- **Compile a two-local quantum circuit into a `CompiledQuantumNet`.** Under `AllBondRankTwo C`
(`d = 3`) or `TwoLocal C` (`d = 4`), decoupling inactive qubits and splitting active two-qubit
gates produces a `CompiledQuantumNet d e q_extra C`. -/
theorem exists_compiledQuantumNet {n N d : ℕ} (hd : d = 3 ∨ d = 4)
    (e : Fin n ↪ Fin N) (q_extra : Fin N) {C : Quantum.Circuit N}
    (hmodel : if d = 3 then AllBondRankTwo C else TwoLocal C) :
    Nonempty (CompiledQuantumNet d e q_extra C) := by
  have htwo : TwoLocal C := by
    rcases hd with rfl | rfl
    · exact fun g hg => (hmodel g hg).1
    · exact hmodel
  classical
  set Aset := activeSet e q_extra C
  have heA : Set.range e ⊆ Aset := range_subset_activeSet e q_extra C
  have hqA : q_extra ∈ Aset := mem_activeSet_extra e q_extra C
  have hneA : Nonempty ↥Aset := ⟨⟨q_extra, hqA⟩⟩
  obtain ⟨L, inactU, hlenL, hbondL, hsplit⟩ :=
    exists_active_split Aset C htwo (touchingIn_activeSet e q_extra C)
  have hcap : CappedWireNet d ↥Aset (evalAct L) (twoQubitCount C) := by
    rw [← hlenL]
    rcases hd with rfl | rfl
    · exact (exists_cappedWireNet L).2 (hbondL hmodel)
    · exact (exists_cappedWireNet L).1
  obtain ⟨V_fin, E_fin, instFV, _, instFE, instDE, G, inVert, outVert, F,
    hG_loop, hG_deg, hdisj_io, _, hreach, hV_card, hG_ρ, hcontract, hloc_in, hloc_out, hloc_edge⟩ :=
    hcap.exists_net
  let embA : Fin n ↪ ↥Aset :=
    ⟨fun i => ⟨e i, heA ⟨i, rfl⟩⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
  let leafIn : Fin n ↪ V_fin := embA.trans inVert
  let leafOut : Fin n ↪ V_fin := embA.trans outVert
  let leaf2n : Fin (2 * n) ↪ V_fin :=
    ⟨fun k => if hk : k.val < n then leafIn ⟨k.val, hk⟩ else leafOut ⟨k.val - n, by omega⟩,
      fun k₁ k₂ hk => by
        dsimp only at hk
        by_cases h1 : k₁.val < n <;> by_cases h2 : k₂.val < n <;>
          simp only [h1, h2, ↓reduceDIte] at hk
        · exact Fin.ext (Fin.mk.inj (leafIn.injective hk))
        · exact (Set.disjoint_left.mp hdisj_io ⟨_, rfl⟩ ⟨_, hk.symm⟩).elim
        · exact (Set.disjoint_left.mp hdisj_io ⟨_, rfl⟩ ⟨_, hk⟩).elim
        · have := Fin.mk.inj (leafOut.injective hk)
          ext; omega⟩
  have hV_ub : (Nat.card V_fin : ℝ) ≤ 2 * n + 6 * (twoQubitCount C : ℝ) + 2 := by
    rw [Nat.card_eq_fintype_card]
    have hA_card : Fintype.card ↥Aset ≤ n + 2 * twoQubitCount C + 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact ncard_activeSet_le e q_extra htwo
    exact_mod_cast (by omega : Fintype.card V_fin ≤ 2 * n + 6 * twoQubitCount C + 2)
  have hcard_le (Comp : Set V_fin) (f : Fin n → V_fin)
      (hf : ∀ i, f i ∈ Comp → inVert (embA i) ∈ Comp) :
      {i : Fin n | f i ∈ Comp}.ncard ≤ {q : ↥Aset | inVert q ∈ Comp}.ncard := by
    rw [← ncard_image_of_injective _ embA.injective]
    refine ncard_le_ncard ?_ (toFinite _)
    rintro _ ⟨i, hi, rfl⟩
    exact hf i hi
  have hout_le (Comp : Set V_fin) (hcut : G.edgeCut Comp = ∅) :=
    hcard_le Comp leafOut fun i hi => (mem_closed_iff_of_reachable hcut (hreach (embA i))).mpr hi
  refine ⟨{
    V := V_fin, E := E_fin, instFV, instFE, instDE, G
    loopless := hG_loop, maxDeg := hG_deg, card_V_le := hV_ub, leafIn, leafOut, leaf2n
    leaf2n_inl := fun i => dite_eq_left i.isLt
    leaf2n_inr := fun j =>
      (dite_eq_right (by omega : ¬ n + j.val < n)).trans
        (congrArg leafOut (Fin.ext (by simp [inr2n])))
    connectedRankOn_leafIn_le := fun Comp hcut hcard => by
      have := hcard_le Comp leafIn fun _ h => h
      have := hG_ρ Comp hcut hcard
      omega
    connectedRankOn_leafOut_le := fun Comp hcut hcard => by
      have := hout_le Comp hcut
      have := hG_ρ Comp hcut hcard
      omega
    connectedRankOn_leaf2n_le := fun Comp hcut hcard => by
      have hsub2n : {k : Fin (2 * n) | leaf2n k ∈ Comp} ⊆
          inl2n n '' {i | leafIn i ∈ Comp} ∪ inr2n n '' {j | leafOut j ∈ Comp} := fun k hk => by
        change (if hk : k.val < n then leafIn ⟨k.val, hk⟩ else leafOut ⟨k.val - n, _⟩) ∈ Comp at hk
        by_cases hk_lt : k.val < n
        · simp only [hk_lt, ↓reduceDIte] at hk
          exact .inl ⟨⟨k.val, hk_lt⟩, hk, Fin.ext rfl⟩
        · simp only [hk_lt, ↓reduceDIte] at hk
          refine .inr ⟨⟨k.val - n, by omega⟩, hk, Fin.ext ?_⟩
          simp only [inr2n]
          omega
      have hcard2n : {k : Fin (2 * n) | leaf2n k ∈ Comp}.ncard ≤
          2 * {q : ↥Aset | inVert q ∈ Comp}.ncard :=
        calc {k : Fin (2 * n) | leaf2n k ∈ Comp}.ncard
            ≤ (inl2n n '' {i | leafIn i ∈ Comp}).ncard +
                (inr2n n '' {j | leafOut j ∈ Comp}).ncard :=
              (ncard_le_ncard hsub2n (toFinite _)).trans (ncard_union_le _ _)
          _ = {i : Fin n | leafIn i ∈ Comp}.ncard + {j : Fin n | leafOut j ∈ Comp}.ncard := by
              rw [ncard_image_of_injective _ (inl2n_injective n),
                ncard_image_of_injective _ (inr2n_injective n)]
          _ ≤ 2 * {q : ↥Aset | inVert q ∈ Comp}.ncard := by
              rw [two_mul]
              exact add_le_add (hcard_le Comp leafIn fun _ h => h) (hout_le Comp hcut)
      have := hG_ρ Comp hcut hcard
      omega
    sq_quantumCorrelation_mul_le := fun x₀ Q P =>
      sq_quantumCorrelation_mul_le_of_capped (x₀ := x₀) heA hqA hsplit G inVert outVert F
        hcontract hloc_in hloc_out hloc_edge Q P
    signRank_uqp_le := fun x₀ {_ _} huqp P =>
      signRank_uqp_le_of_capped (x₀ := x₀) heA hqA hsplit G inVert outVert F
        hcontract hloc_in hloc_out hloc_edge huqp P
    sq_fidelity_phaseState_mul_le := fun x₀ Q P =>
      sq_fidelity_phaseState_mul_le_of_capped (x₀ := x₀) heA hsplit G inVert outVert F
        hcontract hloc_in hloc_out hloc_edge Q P
    card_le_of_output_support_cut := fun x₀ {_} hcorrect P S hsep =>
      card_le_of_output_support_cut (x₀ := x₀) heA hsplit G inVert outVert F
        hcontract hloc_in hloc_out hloc_edge P hcorrect S hsep
  }⟩

open Classical in
/-- Single-cut `𝔽₂` linear synthesis bound with unrestricted output garbage and phases: if every
nonzero amplitude of `C.run (Quantum.glue e x x₀)` agrees with `boolMulVec R x` on the designated
wires `e`, then across any vertex cut `P`, the joint input/output cut `U = {k | net.leaf2n k ∈ P}`
satisfies `(linBlockMatrix n R + (linBlockMatrix n R)ᵀ).cutRank U ≤ (net.G.edgeCut P).ncard`. -/
theorem CompiledQuantumNet.cutRank_linBlockMatrix_le {n N d : ℕ}
    {e : Fin n ↪ Fin N} {q_extra : Fin N} {C : Quantum.Circuit N}
    (net : CompiledQuantumNet d e q_extra C)
    (x₀ : Fin N → Bool) {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hcorrect : ∀ x y, (C.run (Quantum.glue e x x₀)).ofLp y ≠ 0 → y ∘ e = boolMulVec R x)
    (P : Set net.V) :
    (linBlockMatrix n R + (linBlockMatrix n R)ᵀ).cutRank {k | net.leaf2n k ∈ P} ≤
      (net.G.edgeCut P).ncard := by
  classical
  let U : Set (Fin (2 * n)) := {k | net.leaf2n k ∈ P}
  let X : Set (Fin n) := {i | net.leafIn i ∈ P}
  let Y : Set (Fin n) := {j | net.leafOut j ∈ P}
  have hcr_eq : (linBlockMatrix n R + (linBlockMatrix n R)ᵀ).cutRank U =
      R.blockRank Yᶜ X + R.blockRank Y Xᶜ := by
    let e2 : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
    have he2_inl (i : Fin n) : e2 (Sum.inl i) = inl2n n i := Fin.ext rfl
    have he2_inr (j : Fin n) : e2 (Sum.inr j) = inr2n n j := Fin.ext rfl
    have hnot_inr (i : Fin n) : inl2n n i ∉ Set.range (inr2n n) := by
      rintro ⟨j, hj⟩
      have hval : n + j.val = i.val := congrArg Fin.val hj
      omega
    have hnot_inl (j : Fin n) : inr2n n j ∉ Set.range (inl2n n) := by
      rintro ⟨i, hi⟩
      have hval : i.val = n + j.val := congrArg Fin.val hi
      omega
    have hsub : (linBlockMatrix n R + (linBlockMatrix n R)ᵀ).submatrix e2 e2 =
        Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) (ZMod 2)) Rᵀ R 0 := by
      ext (i | i) (j | j)
      · simp [he2_inl, linBlockMatrix, Matrix.extendBlock_eq_zero R (Or.inl (hnot_inr i)),
          Matrix.extendBlock_eq_zero R (Or.inl (hnot_inr j))]
      · simp [he2_inl, he2_inr, linBlockMatrix,
          Matrix.extendBlock_eq_zero R (Or.inl (hnot_inr i)),
          Matrix.extendBlock_apply_apply (inr2n_injective n) (inl2n_injective n)]
      · simp [he2_inl, he2_inr, linBlockMatrix,
          Matrix.extendBlock_eq_zero R (Or.inr (hnot_inl i)),
          Matrix.extendBlock_apply_apply (inr2n_injective n) (inl2n_injective n)]
      · simp [he2_inr, linBlockMatrix, Matrix.extendBlock_eq_zero R (Or.inr (hnot_inl j)),
          Matrix.extendBlock_eq_zero R (Or.inr (hnot_inl i))]
    have hpre : ((linBlockMatrix n R + (linBlockMatrix n R)ᵀ).submatrix e2 e2).cutRank
        (e2 ⁻¹' U) = (linBlockMatrix n R + (linBlockMatrix n R)ᵀ).cutRank U := by
      rw [Matrix.cutRank, Matrix.blockRank_submatrix _ e2.injective e2.injective,
        ← Set.preimage_compl, Set.image_preimage_eq _ e2.surjective,
        Set.image_preimage_eq _ e2.surjective, Matrix.cutRank]
    have hX : Sum.inl ⁻¹' (e2 ⁻¹' U) = X :=
      Set.ext fun i => by simp [U, X, he2_inl, net.leaf2n_inl]
    have hY : Sum.inr ⁻¹' (e2 ⁻¹' U) = Y :=
      Set.ext fun j => by simp [U, Y, he2_inr, net.leaf2n_inr]
    rw [← hpre, hsub, Cslib.ForMathlib.Matrix.cutRank_fromBlocks_zero, Matrix.blockRank_transpose,
      Set.preimage_compl, Set.preimage_compl, hX, hY]
  let T₁ := (R.submatrix ((↑) : ↥Yᶜ → Fin n) ((↑) : X → Fin n)).mulVecLin
  let T₂ := (R.submatrix ((↑) : Y → Fin n) ((↑) : ↥Xᶜ → Fin n)).mulVecLin
  have hcard (S₁ S₂ : Set (Fin n)) [Fintype S₂] :
      Nat.card (LinearMap.range
        (R.submatrix ((↑) : S₁ → Fin n) ((↑) : S₂ → Fin n)).mulVecLin) =
        2 ^ R.blockRank S₁ S₂ := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      R.blockRank_eq_rank S₁ S₂, Matrix.rank, Matrix.cRank, Matrix.range_mulVecLin]
    rfl
  let u (a : LinearMap.range T₁) : X → ZMod 2 := Classical.choose a.property
  let v (b : LinearMap.range T₂) : ↥Xᶜ → ZMod 2 := Classical.choose b.property
  let fam (p : LinearMap.range T₁ × LinearMap.range T₂) (k : Fin n) : Bool :=
    decide ((if hk : k ∈ X then u p.1 ⟨k, hk⟩ else v p.2 ⟨k, hk⟩) = 1)
  have hbit (z : ZMod 2) : BitString.bitVal (ZMod 2) (decide (z = 1)) = z := by
    fin_cases z <;> rfl
  have hsep_idx (p q : LinearMap.range T₁ × LinearMap.range T₂)
      (h : boolMulVec R (fun k => if net.leafIn k ∈ P then fam p k else fam q k) =
        fun k => if net.leafOut k ∈ P then boolMulVec R (fam p) k else boolMulVec R (fam q) k) :
      p = q := by
    have hmul_split (a : LinearMap.range T₁) (b : LinearMap.range T₂) (k : Fin n) :
        (R *ᵥ fun l => BitString.bitVal (ZMod 2) (fam (a, b) l)) k =
          (∑ l : X, R k l.val * u a l) + ∑ l : ↥Xᶜ, R k l.val * v b l := by
      simp only [Matrix.mulVec, dotProduct, fam, hbit]
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ X)]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
      · simp [l.property]
      · simp [show l.val ∉ X from l.property]
    have hmix_eq : (fun l => if net.leafIn l ∈ P then fam p l else fam q l) = fam (p.1, q.2) :=
      funext fun k => by by_cases hk : net.leafIn k ∈ P <;> simp [fam, X, hk]
    have hvec (k : Fin n) :
        (R *ᵥ fun l => BitString.bitVal (ZMod 2) (fam (p.1, q.2) l)) k =
          if k ∈ Y then (R *ᵥ fun l => BitString.bitVal (ZMod 2) (fam p l)) k
          else (R *ᵥ fun l => BitString.bitVal (ZMod 2) (fam q l)) k := by
      have hk := congrArg (BitString.bitVal (ZMod 2)) (congrFun h k)
      rw [hmix_eq] at hk
      by_cases hy : net.leafOut k ∈ P <;>
        simp only [boolMulVec, Y, mem_ofPred_eq, hy, ↓reduceIte, hbit] at hk ⊢ <;>
        exact hk
    refine Prod.ext (Subtype.ext (funext fun k => ?_)) (Subtype.ext (funext fun k => ?_))
    · have hk := hvec k.val
      simp only [show k.val ∉ Y from k.property, ↓reduceIte, hmul_split] at hk
      exact (congrFun (Classical.choose_spec p.1.property) k).symm.trans
        ((add_right_cancel hk).trans (congrFun (Classical.choose_spec q.1.property) k))
    · have hk := hvec k.val
      simp only [k.property, ↓reduceIte, hmul_split] at hk
      exact (congrFun (Classical.choose_spec p.2.property) k).symm.trans
        ((add_left_cancel hk).symm.trans (congrFun (Classical.choose_spec q.2.property) k))
  have hinj : Function.Injective fam := fun p q hpq =>
    hsep_idx p q (funext fun k => by simp [hpq])
  have hbound := net.card_le_of_output_support_cut x₀ hcorrect P (Set.range fam) (by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    rw [hsep_idx p q h])
  rw [Set.ncard_range_of_injective hinj, Nat.card_prod] at hbound
  dsimp only [T₁, T₂] at hbound
  rw [hcard Yᶜ X, hcard Y Xᶜ, ← pow_add, ← hcr_eq] at hbound
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hbound

/-- Non-vacuity and strict enlargement over clean ancillas: a `CNOT` copying wire `0` into an
ancilla wire `1` followed by `H` on wire `1` satisfies `AllBondRankTwo` and the output-support
hypothesis for `boolMulVec 1` with superposition ancilla garbage and an input-dependent `-1` phase,
while violating the clean-ket condition `C.run (glue e x x₀) = ket (glue e (boolMulVec 1 x) x₀)`. -/
private example :
    let e : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
    let x₀ : Fin 2 → Bool := fun _ => false
    let cnot01 : Quantum.PlacedGate 2 :=
      ⟨2, Quantum.Gate.cnot, ⟨![0, 1], by decide⟩⟩
    let had1 : Quantum.PlacedGate 2 :=
      ⟨1, Quantum.Gate.hadamard, ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩⟩
    let C : Quantum.Circuit 2 := [cnot01, had1]
    AllBondRankTwo C ∧
      (∀ x y, (C.run (Quantum.glue e x x₀)).ofLp y ≠ 0 →
        y ∘ e = boolMulVec (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) x) ∧
      ∃ x, C.run (Quantum.glue e x x₀) ≠
        Quantum.ket (Quantum.glue e (boolMulVec (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) x) x₀) := by
  intro e x₀ cnot01 had1 C
  have hrun (x : Fin 1 → Bool) (y : Fin 2 → Bool) :
      (C.run (Quantum.glue e x x₀)).ofLp y =
        (had1.eval (Quantum.ket (fun _ : Fin 2 => x 0))).ofLp y := by
    have hket : cnot01.eval (Quantum.ket (Quantum.glue e x x₀)) =
        Quantum.ket (fun _ : Fin 2 => x 0) := by
      ext z
      rw [Quantum.PlacedGate.eval_ket_apply, Quantum.PlacedGate.matrix_apply, Quantum.ket_apply]
      have hall : ∀ j : Fin 2, (¬∃ i : Fin 2, cnot01.wires i = j) →
          z j = Quantum.glue e x x₀ j := fun j hj => by
        fin_cases j
        · exact absurd ⟨0, rfl⟩ hj
        · exact absurd ⟨1, rfl⟩ hj
      have h0 : Quantum.glue e x x₀ 0 = x 0 := Quantum.glue_apply_emb e x x₀ 0
      have h1 : Quantum.glue e x x₀ 1 = false := Quantum.glue_of_not e x x₀ (by decide)
      rw [ite_eq_left hall]
      simp only [cnot01, Quantum.Gate.cnot, Quantum.Gate.ofInvolutive, Quantum.Gate.ofPerm_apply,
        Function.Involutive.toPerm, Equiv.coe_fn_mk]
      refine if_congr ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩ rfl rfl
      · have hj := congrFun h j
        fin_cases j
        · simpa [Function.update, h0] using hj
        · simpa [Function.update, h0, h1] using hj
      · fin_cases j
        · simpa [Function.update, h0] using congrFun h 0
        · simpa [Function.update, h0, h1] using congrFun h 1
    simp only [C, Quantum.Circuit.run, Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil, hket]
  refine ⟨?_, fun x y hy => ?_, ⟨fun _ => true, fun h => ?_⟩⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by decide, fun _ => cnot_hasBondRankTwo⟩
    · exact ⟨by decide, fun h => by simp [had1] at h⟩
  · rw [hrun, Quantum.PlacedGate.eval_ket_apply, Quantum.PlacedGate.matrix_apply] at hy
    have h0 : y 0 = x 0 := by
      by_contra hne
      apply hy
      rw [ite_eq_right]
      intro hall
      exact hne (hall 0 (by decide))
    funext i
    fin_cases i
    change y 0 = boolMulVec (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) x 0
    rw [h0]
    cases hx : x 0 <;> simp [boolMulVec, Matrix.mulVec, dotProduct, BitString.bitVal, hx]
  · have hamp := congrArg (fun ψ : Quantum.Qubits 2 => ψ.ofLp (fun _ => true)) h
    rw [hrun, Quantum.PlacedGate.eval_ket_apply, Quantum.PlacedGate.matrix_apply,
      Quantum.ket_apply] at hamp
    have hneq : (fun _ : Fin 2 => true) ≠
        Quantum.glue e (boolMulVec (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (fun _ => true)) x₀ := by
      intro heq
      have h1 := congrFun heq 1
      rw [Quantum.glue_of_not e _ x₀ (by decide)] at h1
      simp [x₀] at h1
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_right hneq] at hamp
    simp only [had1, Quantum.Gate.hadamard, Matrix.submatrix_apply, Equiv.funUnique_apply,
      Function.comp_apply, Quantum.Gate.hadamardMatrix, Bool.and_self, ↓reduceIte, neg_mul,
      one_mul, neg_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_eq_zero'] at hamp
    norm_num at hamp

/-- Concrete non-trivial cut-size regime witness: any compiled wire network computing the 2-bit
swap `boolMulVec !![0, 1; 1, 0]` with arbitrary output garbage across a cut placing wire `0` in `P`
and wire `1` outside `P` separates all `4` inputs (`Set.univ.ncard = 4`), forcing
`2 ≤ (net.G.edgeCut P).ncard` (ruling out `|edgeCut P| ≤ 1`). -/
private example {N d : ℕ} {e : Fin 2 ↪ Fin N} {q_extra : Fin N} {C : Quantum.Circuit N}
    (net : CompiledQuantumNet d e q_extra C) (x₀ : Fin N → Bool) (P : Set net.V)
    (hcorrect : ∀ x y, (C.run (Quantum.glue e x x₀)).ofLp y ≠ 0 →
      y ∘ e = boolMulVec !![(0 : ZMod 2), 1; 1, 0] x)
    (hin0 : net.leafIn 0 ∈ P) (hin1 : net.leafIn 1 ∉ P)
    (hout0 : net.leafOut 0 ∈ P) (hout1 : net.leafOut 1 ∉ P) :
    2 ≤ (net.G.edgeCut P).ncard := by
  have hswap (x : Fin 2 → Bool) :
      boolMulVec !![(0 : ZMod 2), 1; 1, 0] x 0 = x 1 ∧
        boolMulVec !![(0 : ZMod 2), 1; 1, 0] x 1 = x 0 := by
    constructor <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [boolMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, BitString.bitVal, h0, h1]
  have hle := net.card_le_of_output_support_cut x₀ hcorrect P Set.univ fun x _ x' _ h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [hin0, hin1, hout0, hout1, ↓reduceIte, (hswap _).1, (hswap _).2] at h0 h1
    funext k
    fin_cases k
    · exact h1
    · exact h0.symm
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hle
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hle

end Cslib.Circuits.Frontier
