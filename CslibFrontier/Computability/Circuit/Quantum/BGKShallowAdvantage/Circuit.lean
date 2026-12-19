/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Defs
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Internal

/-!
# Depth-4 1D-local and depth-6 coherent `QNC⁰` circuits for the 1D magic-square relation

Defines both the depth-4 geometrically 1D-local Clifford circuit (`bgkLayeredCircuit`, `bgkCircuit`)
and the single input-independent depth-6 arity-5 coherent circuit (`bgkCoherentLayeredCircuit`,
`bgkCoherentCircuit`), and proves all structural properties (depth, bounded arity, pairwise
wire-disjointness, input-independence, site-locality, and 1D nearest-neighbor geometry).

## Main definitions

* `Cslib.Quantum.bgkLayeredCircuit`, `Cslib.Quantum.bgkCircuit`: depth-4 1D-local Clifford circuit.
* `Cslib.Quantum.bgkCoherentLayeredCircuit`, `Cslib.Quantum.bgkCoherentCircuit`: input-independent
  depth-6 coherent circuit.

## Main results

* `Cslib.Quantum.bgkLayeredCircuit_eq`, `Cslib.Quantum.bgkLayeredCircuit_depth`,
  `Cslib.Quantum.bgkLayeredCircuit_gate_arity`, `Cslib.Quantum.bgkLayeredCircuit_disjoint`,
  `Cslib.Quantum.bgkLayeredCircuit_init_indep`,
  `Cslib.Quantum.bgkLayeredCircuit_layer4_site_local`,
  `Cslib.Quantum.bgkLayeredCircuit_nearestNeighbor`: structural properties of `bgkLayeredCircuit`.
* `Cslib.Quantum.bgkCoherentLayeredCircuit_take_three`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit_layer3`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit_oddLayer`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit_depth`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit_gate_arity`,
  `Cslib.Quantum.bgkCoherentLayeredCircuit_disjoint`: structural properties of
  `bgkCoherentLayeredCircuit`.
-/

public section

namespace Cslib.Quantum

open Finset Cslib.Quantum.Internal
open scoped Cslib.Quantum.Internal

/-! ### 1. Depth-4 1D-local Clifford `QNC⁰` circuit -/

/-- The depth-4 geometrically 1D-local Clifford `QNC⁰` layered circuit for the 1D 2-track
magic-square relation. -/
noncomputable def bgkLayeredCircuit (N : ℕ) (τ : Fin N → BGKSiteTag) :
    List (List (PlacedGate (bgkQubits N))) :=
  [bgkLayer1 N, bgkLayer2 N, bgkLayer3 N, bgkLayer4 N τ]

/-- Defining equation exposing all four layers and concrete Clifford/`H`/`CZ` gates of
`bgkLayeredCircuit N τ`. -/
theorem bgkLayeredCircuit_eq (N : ℕ) (τ : Fin N → BGKSiteTag) :
    bgkLayeredCircuit N τ =
      let czLayer (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
          (hne : ∀ t j, bgkTrackQubit N t (w₀ j) ≠ bgkTrackQubit N t (w₁ j)) :
          List (PlacedGate (bgkQubits N)) :=
        ((List.finRange (N - 1)).map fun j =>
            ⟨2, Gate.cz, wire2 (bgkTrackQubit N 0 (w₀ j)) (bgkTrackQubit N 0 (w₁ j)) (hne 0 j)⟩) ++
         ((List.finRange (N - 1)).map fun j =>
            ⟨2, Gate.cz, wire2 (bgkTrackQubit N 1 (w₀ j)) (bgkTrackQubit N 1 (w₁ j)) (hne 1 j)⟩)
      let hL : Gate 2 := place (wire1 0) Gate.hadamard
      let hR : Gate 2 := place (wire1 1) Gate.hadamard
      [(List.finRange (bgkQubits N)).map fun q => ⟨1, Gate.hadamard, wire1 q⟩,
       czLayer (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
         (fun t j h => by
           have hv := congrArg Fin.val h
           simp only [bgkTrackQubit] at hv
           fin_cases t <;> dsimp only at hv <;> omega),
       czLayer (fun j => ⟨2 * j.val + 1, by omega⟩) (fun j => ⟨2 * j.val + 2, by omega⟩)
         (fun t j h => by
           have hv := congrArg Fin.val h
           simp only [bgkTrackQubit] at hv
           fin_cases t <;> dsimp only at hv <;> omega),
       (List.finRange N).flatMap fun s =>
         let evenPos := bgkSitePos N s
         let oddGates : List (PlacedGate (bgkQubits N)) :=
           if hs : s.val + 1 < N then
             let oddPos : Fin (2 * N - 1) := ⟨2 * s.val + 1, by omega⟩
             [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 oddPos)⟩,
              ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 oddPos)⟩]
           else []
         match τ s with
         | .off => []
         | .path =>
             [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 evenPos)⟩,
              ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 evenPos)⟩] ++ oddGates
         | .alice r =>
             [⟨2, match r with
                 | 0 => hL * hR * Gate.swap
                 | 1 => 1
                 | 2 => Gate.swap * hL * Gate.cnot * hR,
               wire2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
                 (fun h => by
                   have hv := congrArg Fin.val h
                   simp only [bgkTrackQubit, Fin.val_zero, Fin.val_one, zero_mul, zero_add,
                     one_mul] at hv
                   omega)⟩] ++ oddGates
         | .bob c =>
             [⟨2, match c with
                 | 0 => Gate.swap * hR
                 | 1 => hL
                 | 2 => hL * Gate.cnot,
               wire2 (bgkTrackQubit N 0 evenPos) (bgkTrackQubit N 1 evenPos)
                 (fun h => by
                   have hv := congrArg Fin.val h
                   simp only [bgkTrackQubit, Fin.val_zero, Fin.val_one, zero_mul, zero_add,
                     one_mul] at hv
                   omega)⟩]] := by
  simp only [bgkLayeredCircuit, bgkLayer1, bgkLayer2, bgkLayer3, bgkLayer4, bgkCZLayer, bgkCZTrack,
    List.cons.injEq, true_and, and_true]
  refine congrArg (fun f => List.flatMap f (List.finRange N)) (funext fun s => ?_)
  dsimp only [bgkSiteLayer4, bgkOddHadamards, bgkEvenPairWires]
  cases τ s with
  | off | path => rfl
  | alice r => fin_cases r <;> rfl
  | bob c => fin_cases c <;> rfl

/-- The flattened `Cslib.Quantum.Circuit` corresponding to `bgkLayeredCircuit`. -/
noncomputable abbrev bgkCircuit (N : ℕ) (τ : Fin N → BGKSiteTag) :
    Circuit (bgkQubits N) :=
  (bgkLayeredCircuit N τ).flatten

/-- Constant depth `4` (independent of `N` and `τ`). -/
theorem bgkLayeredCircuit_depth (N : ℕ) (τ : Fin N → BGKSiteTag) :
    (bgkLayeredCircuit N τ).length = 4 := by
  simp [bgkLayeredCircuit]

/-- Every gate in every layer of `bgkLayeredCircuit N τ` is a 1- or 2-qubit gate (`arity ≤ 2`). -/
theorem bgkLayeredCircuit_gate_arity (N : ℕ) (τ : Fin N → BGKSiteTag) :
    ∀ L ∈ bgkLayeredCircuit N τ, ∀ g ∈ L, g.arity ≤ 2 := by
  intro L hL g hg
  simp only [bgkLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hg
    simp
  · simp only [bgkLayer2, bgkCZLayer, bgkCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp
  · simp only [bgkLayer3, bgkCZLayer, bgkCZTrack, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp
  · obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hg
    rcases bgkSiteLayer4_mem_cases hs with ⟨_, _, rfl, _⟩ | ⟨_, rfl⟩ <;> simp

private theorem isDisjointLayer_czLayer (N : ℕ) (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
    {hne0 : ∀ j, bgkTrackQubit N 0 (w₀ j) ≠ bgkTrackQubit N 0 (w₁ j)}
    {hne1 : ∀ j, bgkTrackQubit N 1 (w₀ j) ≠ bgkTrackQubit N 1 (w₁ j)}
    (hstep : ∀ j₁ j₂ : Fin (N - 1),
      (w₀ j₁ = w₀ j₂ ∨ w₀ j₁ = w₁ j₂ ∨ w₁ j₁ = w₀ j₂ ∨ w₁ j₁ = w₁ j₂) → j₁ = j₂) :
    IsDisjointLayer (bgkCZTrack (t := 0) N w₀ w₁ hne0 ++
      bgkCZTrack (t := 1) N w₀ w₁ hne1) := by
  have htr (t : Fin 2) (hne : ∀ j, bgkTrackQubit N t (w₀ j) ≠ bgkTrackQubit N t (w₁ j)) :
      IsDisjointLayer (bgkCZTrack (t := t) N w₀ w₁ hne) := by
    unfold IsDisjointLayer bgkCZTrack
    rw [List.pairwise_map]
    refine (List.nodup_finRange _).imp fun {j₁ j₂} hne' i j heq => hne' (hstep j₁ j₂ ?_)
    fin_cases i <;> fin_cases j <;> simp_all
  refine List.pairwise_append.2 ⟨htr 0 hne0, htr 1 hne1, fun g₁ hg₁ g₂ hg₂ i j heq => ?_⟩
  obtain ⟨j₁, -, rfl⟩ := List.mem_map.1 hg₁
  obtain ⟨j₂, -, rfl⟩ := List.mem_map.1 hg₂
  have ht : (0 : Fin 2) = 1 := by
    fin_cases i <;> fin_cases j <;> exact (bgkTrackQubit_eq_iff.1 heq).1
  exact absurd ht (by decide)

/-- Every one of the 4 layers of `bgkLayeredCircuit N τ` consists of pairwise wire-disjoint
gates. -/
theorem bgkLayeredCircuit_disjoint (N : ℕ) (τ : Fin N → BGKSiteTag) :
    ∀ L ∈ bgkLayeredCircuit N τ, IsDisjointLayer L := by
  intro L hL
  simp only [bgkLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · unfold IsDisjointLayer bgkLayer1
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun h _ _ => h
  · exact isDisjointLayer_czLayer N _ _ fun j₁ j₂ h => by
      rcases h with h | h | h | h <;>
      · have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
  · exact isDisjointLayer_czLayer N _ _ fun j₁ j₂ h => by
      rcases h with h | h | h | h <;>
      · have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
  · exact isDisjointLayer_layer4 N τ

/-- The first three layers of `bgkLayeredCircuit N τ` (preparing the two 1D path graph states) are
independent of the input tag assignment `τ`. -/
theorem bgkLayeredCircuit_init_indep (N : ℕ) (τ₁ τ₂ : Fin N → BGKSiteTag) :
    (bgkLayeredCircuit N τ₁).take 3 = (bgkLayeredCircuit N τ₂).take 3 := by
  simp [bgkLayeredCircuit]

/-- Layer 4 of `bgkLayeredCircuit N τ` decomposes as a concatenation of per-site gate lists
indexed by `s : Fin N`, where site `s`'s gates depend solely on `τ s` and act exclusively on
wires `(t, w)` belonging to site `s`'s block (`w / 2 = s`). -/
theorem bgkLayeredCircuit_layer4_site_local (N : ℕ) :
    ∃ siteGates : Fin N → BGKSiteTag → List (PlacedGate (bgkQubits N)),
      (∀ τ, (bgkLayeredCircuit N τ)[3]? =
        some ((List.finRange N).flatMap fun s => siteGates s (τ s))) ∧
      (∀ s tag g, g ∈ siteGates s tag → ∀ i : Fin g.arity,
        ∃ (t : Fin 2) (w : Fin (2 * N - 1)),
            g.wires i = bgkTrackQubit N t w ∧ w.val / 2 = s.val) :=
  ⟨fun s tag => bgkSiteLayer4 N (fun _ => tag) s,
    fun _ => rfl,
    fun s tag _ hg i => bgkSiteLayer4_wire_div N (fun _ => tag) s hg i⟩

private theorem nearestNeighbor_czTrack (N : ℕ) (t : Fin 2)
    (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
    {hne : ∀ k, bgkTrackQubit N t (w₀ k) ≠ bgkTrackQubit N t (w₁ k)}
    (hadj : ∀ k, (w₁ k).val = (w₀ k).val + 1)
    {g : PlacedGate (bgkQubits N)} (hg : g ∈ bgkCZTrack (t := t) N w₀ w₁ hne)
    (i j : Fin g.arity) :
    ∃ (t₁ t₂ : Fin 2) (w₁' w₂' : Fin (2 * N - 1)),
      g.wires i = bgkTrackQubit N t₁ w₁' ∧ g.wires j = bgkTrackQubit N t₂ w₂' ∧
      |(t₁.val : ℤ) - t₂.val| + |(w₁'.val : ℤ) - w₂'.val| ≤ 1 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
  have hk := hadj k
  fin_cases i <;> fin_cases j
  · exact ⟨t, t, w₀ k, w₀ k, rfl, rfl, by norm_num⟩
  · exact ⟨t, t, w₀ k, w₁ k, rfl, rfl, by
      rw [hk]
      simp⟩
  · exact ⟨t, t, w₁ k, w₀ k, rfl, rfl, by
      rw [hk]
      simp⟩
  · exact ⟨t, t, w₁ k, w₁ k, rfl, rfl, by norm_num⟩

/-- Every gate in every layer of `bgkLayeredCircuit N τ` acts on nearest-neighbor wires on the
`2 × (2 * N - 1)` 2-track 1D ladder (`|(t₁ : ℤ) - t₂| + |(w₁ : ℤ) - w₂| ≤ 1`). -/
theorem bgkLayeredCircuit_nearestNeighbor (N : ℕ) (τ : Fin N → BGKSiteTag) :
    ∀ L ∈ bgkLayeredCircuit N τ, ∀ g ∈ L, ∀ i j : Fin g.arity,
      ∃ (t₁ t₂ : Fin 2) (w₁ w₂ : Fin (2 * N - 1)),
        g.wires i = bgkTrackQubit N t₁ w₁ ∧ g.wires j = bgkTrackQubit N t₂ w₂ ∧
        |(t₁.val : ℤ) - t₂.val| + |(w₁.val : ℤ) - w₂.val| ≤ 1 := by
  intro L hL g hg i j
  simp only [bgkLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
    have hN : 0 < 2 * N - 1 := by
      have := q.isLt
      unfold bgkQubits at this
      omega
    obtain ⟨t, w, rfl⟩ := bgkTrackQubit_surj N hN q
    exact ⟨t, t, w, w, rfl, rfl, by norm_num⟩
  · rcases List.mem_append.1 hg with h | h
    · exact nearestNeighbor_czTrack N 0 _ _ (fun _ => rfl) h i j
    · exact nearestNeighbor_czTrack N 1 _ _ (fun _ => rfl) h i j
  · rcases List.mem_append.1 hg with h | h
    · exact nearestNeighbor_czTrack N 0 _ _ (fun _ => rfl) h i j
    · exact nearestNeighbor_czTrack N 1 _ _ (fun _ => rfl) h i j
  · obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hg
    rcases bgkSiteLayer4_mem_cases hs with ⟨t, w, rfl, _⟩ | ⟨U, rfl⟩
    · exact ⟨t, t, w, w, rfl, rfl, by norm_num⟩
    · fin_cases i <;> fin_cases j
      · exact ⟨0, 0, bgkSitePos N s, bgkSitePos N s, rfl, rfl, by norm_num⟩
      · exact ⟨0, 1, bgkSitePos N s, bgkSitePos N s, rfl, rfl, by norm_num⟩
      · exact ⟨1, 0, bgkSitePos N s, bgkSitePos N s, rfl, rfl, by norm_num⟩
      · exact ⟨1, 1, bgkSitePos N s, bgkSitePos N s, rfl, rfl, by norm_num⟩

/-! ### 2. Single input-independent depth-6 coherent `QNC⁰` circuit -/

private noncomputable def ctrlGateMatrix {k m : ℕ} (U : (Fin k → Bool) → Gate m) :
    Matrix (Fin (k + m) → Bool) (Fin (k + m) → Bool) ℂ :=
  Matrix.of fun y x =>
    if (fun i : Fin k => y ⟨i.val, by omega⟩) = (fun i : Fin k => x ⟨i.val, by omega⟩) then
      (U (fun i : Fin k => x ⟨i.val, by omega⟩) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
        (fun j : Fin m => y ⟨k + j.val, by omega⟩)
        (fun j : Fin m => x ⟨k + j.val, by omega⟩)
    else 0

private theorem ctrlGateMatrix_mem_unitaryGroup {k m : ℕ} (U : (Fin k → Bool) → Gate m) :
    ctrlGateMatrix U ∈ Matrix.unitaryGroup (Fin (k + m) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [ctrlGateMatrix, Matrix.star_apply, Matrix.of_apply]
  let eqv : (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin m) Bool)
  let term : (Fin k → Bool) × (Fin m → Bool) → ℂ := fun p =>
    (if (eqv y).1 = p.1 then (U p.1 : Matrix _ _ ℂ) (eqv y).2 p.2 else 0) *
      star (if (eqv x).1 = p.1 then (U p.1 : Matrix _ _ ℂ) (eqv x).2 p.2 else 0)
  have hsum : (∑ z : Fin (k + m) → Bool, term (eqv z)) =
      ∑ c : Fin k → Bool, ∑ w : Fin m → Bool, term (c, w) :=
    (Fintype.sum_equiv eqv _ term fun _ => rfl).trans (Fintype.sum_prod_type term)
  change (∑ z : Fin (k + m) → Bool, term (eqv z)) = _
  rw [hsum, if_congr (eqv.injective.eq_iff.symm.trans Prod.ext_iff) rfl rfl]
  by_cases hcx : (eqv y).1 = (eqv x).1
  · rw [Finset.sum_eq_single (eqv x).1]
    · simp only [term, hcx, ↓reduceIte, true_and]
      have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (U (eqv x).1).property)
        (eqv y).2) (eqv x).2
      rw [Matrix.mul_apply, Matrix.one_apply] at hU
      simpa [Matrix.star_apply] using hU
    · intro c _ hne
      simp [term, hcx, Ne.symm hne]
    · exact fun h => absurd (mem_univ _) h
  · rw [ite_eq_right (fun h => hcx h.1)]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hy : (eqv y).1 = c
    · simp [term, hy, show (eqv x).1 ≠ c from fun h => hcx (hy.trans h.symm)]
    · simp [term, hy]

private noncomputable def ctrlGate {k m : ℕ} (U : (Fin k → Bool) → Gate m) : Gate (k + m) :=
  ⟨ctrlGateMatrix U, ctrlGateMatrix_mem_unitaryGroup U⟩

private def bgkCoherentLayer4Wires (N : ℕ) (s : Fin N) :
    Fin (3 + 2) ↪ Fin (3 * N + bgkQubits N) :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => bgkInEmb N ⟨3 * s.val, by omega⟩
    | ⟨1, _⟩ => bgkInEmb N ⟨3 * s.val + 1, by omega⟩
    | ⟨2, _⟩ => bgkInEmb N ⟨3 * s.val + 2, by omega⟩
    | ⟨3, _⟩ => bgkWorkEmb N (bgkTrackQubit N 0 (bgkSitePos N s))
    | ⟨4, _⟩ => bgkWorkEmb N (bgkTrackQubit N 1 (bgkSitePos N s)), by
    intro a b hab
    have hval := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> first | rfl | grind⟩

private theorem bgkCoherentLayer4Wires_lt_three (N : ℕ) (s : Fin N) (k : Fin (3 + 2)) :
    (k.val < 3 → (bgkCoherentLayer4Wires N s k).val < 3 * N ∧
      (bgkCoherentLayer4Wires N s k).val / 3 = s.val) ∧
    (3 ≤ k.val → 3 * N ≤ (bgkCoherentLayer4Wires N s k).val ∧
      ((bgkCoherentLayer4Wires N s k).val - 3 * N) % (2 * N - 1) / 2 = s.val) := by
  have hin (r : Fin 3) :
      (bgkInEmb N ⟨3 * s.val + r.val, by omega⟩).val < 3 * N ∧
      (bgkInEmb N ⟨3 * s.val + r.val, by omega⟩).val / 3 = s.val := by
    simp only [bgkInEmb_val]
    omega
  have hwk (t : Fin 2) :
      3 * N ≤ (bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s))).val ∧
      ((bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s))).val - 3 * N) % (2 * N - 1) / 2 =
        s.val := by
    have hlt : 2 * s.val < 2 * N - 1 := by omega
    fin_cases t
    · simp only [bgkWorkEmb_val, bgkTrackQubit_val, bgkSitePos_val, zero_mul, zero_add,
        Nat.add_sub_cancel, Nat.mod_eq_of_lt hlt]
      omega
    · simp only [bgkWorkEmb_val, bgkTrackQubit_val, bgkSitePos_val, one_mul,
        Nat.add_sub_cancel, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      omega
  fin_cases k
  · exact ⟨fun _ => hin 0, fun h => by simp at h⟩
  · exact ⟨fun _ => hin 1, fun h => by simp at h⟩
  · exact ⟨fun _ => hin 2, fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => hwk 0⟩
  · exact ⟨fun h => by simp at h, fun _ => hwk 1⟩

private noncomputable def bgkCoherentLayer4Gate (N : ℕ) (s : Fin N) :
    PlacedGate (3 * N + bgkQubits N) :=
  { arity := 3 + 2
    gate := ctrlGate fun b => bgkEvenSiteGate (bgkTagEquiv.symm b)
    wires := bgkCoherentLayer4Wires N s }

private noncomputable def bgkCoherentOddGate (N : ℕ) (t : Fin 2) (s : Fin (N - 1)) :
    PlacedGate (3 * N + bgkQubits N) :=
  ⟨2, Gate.controlled Gate.hadamard, wire2
    (bgkInEmb N ⟨3 * s.val, by omega⟩)
    (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩))
    (bgkInEmb_ne_workEmb N _ _)⟩

/-- **Single input-independent coherent `QNC⁰` layered circuit**: adapting the 1D Magic Square
protocol of [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`) to a fixed
`N`-indexed depth-6 circuit on `3 * N + bgkQubits N` qubits (completely independent of `τ`) whose
6 disjoint layers prepare the 2-track 1D graph state on `bgkWorkEmb N` (Layers 1–3), apply
site-local 3-controlled even-site gates (Layer 4), and apply 2-qubit controlled-Hadamards on
track-0 and track-1 odd qubits (Layers 5–6). -/
noncomputable def bgkCoherentLayeredCircuit (N : ℕ) :
    List (List (PlacedGate (3 * N + bgkQubits N))) :=
  [Circuit.mapWires (bgkWorkEmb N) (bgkLayer1 N),
   Circuit.mapWires (bgkWorkEmb N) (bgkLayer2 N),
   Circuit.mapWires (bgkWorkEmb N) (bgkLayer3 N),
   (List.finRange N).map (bgkCoherentLayer4Gate N),
   (List.finRange (N - 1)).map (bgkCoherentOddGate N 0),
   (List.finRange (N - 1)).map (bgkCoherentOddGate N 1)]

/-- Structural defining equation for Layers `0, 1, 2` of `bgkCoherentLayeredCircuit N`:
the three 1D path graph-state preparation layers mapped onto the work register `bgkWorkEmb N`. -/
theorem bgkCoherentLayeredCircuit_take_three (N : ℕ) :
    (bgkCoherentLayeredCircuit N).take 3 =
      ((bgkLayeredCircuit N (fun _ => .off)).take 3).map (Circuit.mapWires (bgkWorkEmb N)) := by
  simp [bgkCoherentLayeredCircuit, bgkLayeredCircuit]

/-- Structural characterization of Layer `3` (`bgkCoherentLayer4`) of
`bgkCoherentLayeredCircuit N`: `N` site-local 5-qubit gates acting on tag qubits `3*s, 3*s+1,
3*s+2` and even work qubits `(0, 2s), (1, 2s)`, applying the controlled site Clifford unitary. -/
theorem bgkCoherentLayeredCircuit_layer3 (N : ℕ) :
    ∃ (gs : Fin N → Gate (3 + 2))
      (ws : Fin N → Fin (3 + 2) ↪ Fin (3 * N + bgkQubits N)),
      (bgkCoherentLayeredCircuit N)[3]? =
        some ((List.finRange N).map fun s => ⟨3 + 2, gs s, ws s⟩) ∧
      (∀ s (k : Fin 3), ws s ⟨k.val, by omega⟩ =
        bgkInEmb N ⟨3 * s.val + k.val, by omega⟩) ∧
      (∀ s (t : Fin 2), ws s ⟨3 + t.val, by omega⟩ =
        bgkWorkEmb N (bgkTrackQubit N t (bgkSitePos N s))) ∧
      (∀ s y x, ((gs s : Gate (3 + 2)) :
          Matrix (Fin (3 + 2) → Bool) (Fin (3 + 2) → Bool) ℂ) y x =
        if (fun i : Fin 3 => y ⟨i.val, by omega⟩) =
            (fun i : Fin 3 => x ⟨i.val, by omega⟩) then
          (let hL : Gate 2 := place (wire1 0) Gate.hadamard
           let hR : Gate 2 := place (wire1 1) Gate.hadamard
           let siteGate : BGKSiteTag → Gate 2 := fun
             | .off => 1
             | .path => hL * hR
             | .alice 0 => hL * hR * Gate.swap
             | .alice 1 => 1
             | .alice 2 => Gate.swap * hL * Gate.cnot * hR
             | .bob 0 => Gate.swap * hR
             | .bob 1 => hL
             | .bob 2 => hL * Gate.cnot
           (siteGate (bgkTagEquiv.symm fun i => x ⟨i.val, by omega⟩) :
             Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (fun j => y ⟨3 + j.val, by omega⟩) (fun j => x ⟨3 + j.val, by omega⟩))
        else 0) := by
  refine ⟨fun _ => ctrlGate fun b => bgkEvenSiteGate (bgkTagEquiv.symm b),
    bgkCoherentLayer4Wires N, ?_, fun s k => by fin_cases k <;> rfl,
    fun s t => by fin_cases t <;> rfl, fun s y x => ?_⟩
  · simp [bgkCoherentLayeredCircuit, bgkCoherentLayer4Gate]
  · simp only [ctrlGate, ctrlGateMatrix, Matrix.of_apply]
    split_ifs with hctrl
    · cases bgkTagEquiv.symm fun i => x ⟨i.val, by omega⟩ with
      | off | path => rfl
      | alice r => fin_cases r <;> rfl
      | bob c => fin_cases c <;> rfl
    · rfl

/-- Defining equation for Layers `4` (`t = 0`) and `5` (`t = 1`) of `bgkCoherentLayeredCircuit N`:
controlled-Hadamard gates from site `s` tag bit `0` to odd work qubit `(t, 2*s + 1)`. -/
theorem bgkCoherentLayeredCircuit_oddLayer (N : ℕ) (t : Fin 2) :
    (bgkCoherentLayeredCircuit N)[4 + t.val]? =
      some ((List.finRange (N - 1)).map fun s =>
        ⟨2, Gate.controlled Gate.hadamard, wire2
          (bgkInEmb N ⟨3 * s.val, by omega⟩)
          (bgkWorkEmb N (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩))
          (fun h => by
            have hv := congrArg Fin.val h
            simp [bgkInEmb, bgkWorkEmb] at hv
            omega)⟩) := by
  fin_cases t <;> simp [bgkCoherentLayeredCircuit, bgkCoherentOddGate]

/-- The flattened `Cslib.Quantum.Circuit` corresponding to `bgkCoherentLayeredCircuit N`. -/
noncomputable abbrev bgkCoherentCircuit (N : ℕ) : Circuit (3 * N + bgkQubits N) :=
  (bgkCoherentLayeredCircuit N).flatten

/-- Constant depth `6` (completely independent of `N` and of the classical input). -/
theorem bgkCoherentLayeredCircuit_depth (N : ℕ) :
    (bgkCoherentLayeredCircuit N).length = 6 := by
  simp [bgkCoherentLayeredCircuit]

/-- Every gate in every layer of `bgkCoherentLayeredCircuit N` has constant bounded arity `≤ 5`
(at most `2` in Layers 1–3 and 5–6, and `5` in Layer 4). -/
theorem bgkCoherentLayeredCircuit_gate_arity (N : ℕ) :
    ∀ L ∈ bgkCoherentLayeredCircuit N, ∀ g ∈ L, g.arity ≤ 5 := by
  have hmap {L : List (PlacedGate (bgkQubits N))} (hL : L ∈ bgkLayeredCircuit N (fun _ => .off))
      {g : PlacedGate (3 * N + bgkQubits N)} (hg : g ∈ Circuit.mapWires (bgkWorkEmb N) L) :
      g.arity ≤ 5 := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    exact (bgkLayeredCircuit_gate_arity N (fun _ => .off) L hL g₀ hg₀).trans (by omega)
  intro L hL g hg
  simp only [bgkCoherentLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact hmap (by simp [bgkLayeredCircuit]) hg
    | (obtain ⟨_, -, rfl⟩ := List.mem_map.1 hg
       simp [bgkCoherentLayer4Gate, bgkCoherentOddGate])

private theorem isDisjointLayer_coherentOddLayer (N : ℕ) (t : Fin 2) :
    IsDisjointLayer ((List.finRange (N - 1)).map (bgkCoherentOddGate N t)) := by
  unfold IsDisjointLayer
  rw [List.pairwise_map]
  refine (List.nodup_finRange (N - 1)).imp fun {s₁ s₂} hne i j heq => ?_
  dsimp only [bgkCoherentOddGate] at heq
  fin_cases i <;> fin_cases j
  · have hv := congrArg Fin.val ((bgkInEmb N).injective heq)
    dsimp only at hv
    exact hne (Fin.ext (by omega))
  · exact absurd heq (bgkInEmb_ne_workEmb N _ _)
  · exact absurd heq.symm (bgkInEmb_ne_workEmb N _ _)
  · have hv := congrArg Fin.val ((bgkTrackQubit_eq_iff.1 ((bgkWorkEmb N).injective heq)).2)
    dsimp only at hv
    exact hne (Fin.ext (by omega))

/-- Every one of the 6 layers of `bgkCoherentLayeredCircuit N` consists of pairwise wire-disjoint
gates. -/
theorem bgkCoherentLayeredCircuit_disjoint (N : ℕ) :
    ∀ L ∈ bgkCoherentLayeredCircuit N, IsDisjointLayer L := by
  have hmap {L : List (PlacedGate (bgkQubits N))} (hL : L ∈ bgkLayeredCircuit N (fun _ => .off)) :
      IsDisjointLayer (Circuit.mapWires (bgkWorkEmb N) L) := by
    unfold IsDisjointLayer Circuit.mapWires
    rw [List.pairwise_map]
    exact (bgkLayeredCircuit_disjoint N (fun _ => .off) L hL).imp fun h i j heq =>
      h i j ((bgkWorkEmb N).injective heq)
  intro L hL
  simp only [bgkCoherentLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmap (by simp [bgkLayeredCircuit])
  · exact hmap (by simp [bgkLayeredCircuit])
  · exact hmap (by simp [bgkLayeredCircuit])
  · unfold IsDisjointLayer
    rw [List.pairwise_map]
    refine (List.nodup_finRange N).imp fun {s₁ s₂} hne i j heq => ?_
    have h₁ := bgkCoherentLayer4Wires_lt_three N s₁ i
    have h₂ := bgkCoherentLayer4Wires_lt_three N s₂ j
    have heq' : bgkCoherentLayer4Wires N s₁ i = bgkCoherentLayer4Wires N s₂ j := heq
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · have ha := h₁.1 hi
      have hb := h₂.1 hj
      rw [heq'] at ha
      exact hne (Fin.ext (by omega))
    · have ha := h₁.1 hi
      have hb := h₂.2 (by omega)
      rw [heq'] at ha
      omega
    · have ha := h₁.2 (by omega)
      have hb := h₂.1 hj
      rw [heq'] at ha
      omega
    · have ha := h₁.2 (by omega)
      have hb := h₂.2 (by omega)
      rw [heq'] at ha
      exact hne (Fin.ext (by omega))
  · exact isDisjointLayer_coherentOddLayer N 0
  · exact isDisjointLayer_coherentOddLayer N 1

end Cslib.Quantum
