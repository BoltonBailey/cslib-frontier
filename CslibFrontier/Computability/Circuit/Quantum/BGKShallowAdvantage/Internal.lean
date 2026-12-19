/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Defs
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Circuit.Quantum.SingleQubitLayer

/-!
# Shared internal helpers for the BGK 1D magic-square shallow quantum advantage

Internal qubit-index arithmetic, shared Clifford layer builders, disjoint-layer permutation
invariance, and single-qubit Hadamard layer evaluation consumed privately by `Circuit`,
`Amplitude`, `Coherent`, and `BGKShallowAdvantage`.

## Main definitions

* `Cslib.Quantum.Internal.hadamardLeftGate`, `Cslib.Quantum.Internal.hadamardRightGate`,
  `Cslib.Quantum.Internal.rowGate`, `Cslib.Quantum.Internal.colGate`,
  `Cslib.Quantum.Internal.bgkEvenSiteGate`: 2-qubit Clifford gates.
* `Cslib.Quantum.Internal.bgkEvenPairWires`, `Cslib.Quantum.Internal.bgkCZTrack`,
  `Cslib.Quantum.Internal.bgkCZLayer`, `Cslib.Quantum.Internal.bgkLayer1`,
  `Cslib.Quantum.Internal.bgkLayer2`, `Cslib.Quantum.Internal.bgkLayer3`,
  `Cslib.Quantum.Internal.bgkOddHadamards`, `Cslib.Quantum.Internal.bgkSiteLayer4`,
  `Cslib.Quantum.Internal.bgkLayer4`: shared layer builders.

## Main results

* `Cslib.Quantum.Internal.bgkTrackQubit_eq_iff`, `Cslib.Quantum.Internal.bgkTrackQubit_surj`,
  `Cslib.Quantum.Internal.bgkInEmb_ne_workEmb`: track/register index arithmetic.
* `Cslib.Quantum.Internal.matrix_eq_of_perm_disjoint`,
  `Cslib.Quantum.Internal.singleLayer_hadamard_list_matrix`: shared matrix helpers.
-/

public section

namespace Cslib.Quantum.Internal

open Finset Cslib.BitString

/-! ### 1. Track, site-position, and coherent-register index arithmetic -/

/-- Underlying natural-number value of `bgkTrackQubit`. -/
@[simp, scoped grind =]
theorem bgkTrackQubit_val (N : ℕ) (t : Fin 2) (w : Fin (2 * N - 1)) :
    (bgkTrackQubit N t w).val = t.val * (2 * N - 1) + w.val := rfl

/-- Underlying natural-number value of `bgkSitePos`. -/
@[simp, scoped grind =]
theorem bgkSitePos_val (N : ℕ) (s : Fin N) : (bgkSitePos N s).val = 2 * s.val := rfl

/-- Injectivity characterization of `bgkTrackQubit N` in both track and position. -/
@[simp, scoped grind =]
theorem bgkTrackQubit_eq_iff {N : ℕ} {t₁ t₂ : Fin 2} {w₁ w₂ : Fin (2 * N - 1)} :
    bgkTrackQubit N t₁ w₁ = bgkTrackQubit N t₂ w₂ ↔ t₁ = t₂ ∧ w₁ = w₂ := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have hv : t₁.val * (2 * N - 1) + w₁.val = t₂.val * (2 * N - 1) + w₂.val :=
    congrArg Fin.val h
  have ht : t₁ = t₂ := Fin.ext (by
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · omega
    · have h2' : t₂.val = 1 := by omega
      rw [h1, h2'] at hv
      omega
    · have h1' : t₁.val = 1 := by omega
      rw [h1', h2] at hv
      omega
    · omega)
  subst ht
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Distinctness of track `0` and track `1` at the same position `w`. -/
theorem bgkTrackQubit_ne_track (N : ℕ) (w : Fin (2 * N - 1)) :
    bgkTrackQubit N 0 w ≠ bgkTrackQubit N 1 w := by
  grind

/-- Surjectivity of `bgkTrackQubit N`: every qubit index decomposes as `(track, position)`. -/
theorem bgkTrackQubit_surj (N : ℕ) (hN : 0 < 2 * N - 1) (q : Fin (bgkQubits N)) :
    ∃ (t : Fin 2) (w : Fin (2 * N - 1)), q = bgkTrackQubit N t w := by
  let m := 2 * N - 1
  have hqlt : q.val < 2 * m := q.isLt
  refine ⟨⟨q.val / m, Nat.div_lt_of_lt_mul (by omega)⟩,
    ⟨q.val % m, Nat.mod_lt q.val hN⟩, Fin.ext ?_⟩
  simp only [bgkTrackQubit_val, m]
  linarith [Nat.div_add_mod q.val (2 * N - 1)]

/-- Underlying index of `bgkInEmb`. -/
@[simp, scoped grind =]
theorem bgkInEmb_val (N : ℕ) (i : Fin (3 * N)) : (bgkInEmb N i).val = i.val := by
  simp [bgkInEmb]

/-- Underlying index of `bgkWorkEmb`. -/
@[simp, scoped grind =]
theorem bgkWorkEmb_val (N : ℕ) (q : Fin (bgkQubits N)) :
    (bgkWorkEmb N q).val = q.val + 3 * N := by
  simp [bgkWorkEmb]

/-- The input register `bgkInEmb N` and work register `bgkWorkEmb N` are disjoint. -/
theorem bgkInEmb_ne_workEmb (N : ℕ) (i : Fin (3 * N)) (q : Fin (bgkQubits N)) :
    bgkInEmb N i ≠ bgkWorkEmb N q := fun h => by
  have hv := congrArg Fin.val h
  grind

/-! ### 2. Shared Clifford building blocks and Layer 1–4 builders -/

/-- Single-qubit Hadamard lifted to wire `0` of a 2-qubit gate (`H ⊗ I`). -/
@[expose] noncomputable def hadamardLeftGate : Gate 2 :=
  place (wire1 0) Gate.hadamard

/-- Single-qubit Hadamard lifted to wire `1` of a 2-qubit gate (`I ⊗ H`). -/
@[expose] noncomputable def hadamardRightGate : Gate 2 :=
  place (wire1 1) Gate.hadamard

/-- Two-qubit Clifford unitary `U_row[r]` diagonalizing row `r` of the Mermin–Peres magic square. -/
@[expose] noncomputable def rowGate : Fin 3 → Gate 2
  | 0 => hadamardLeftGate * hadamardRightGate * Gate.swap
  | 1 => 1
  | 2 => Gate.swap * hadamardLeftGate * Gate.cnot * hadamardRightGate

/-- Two-qubit Clifford unitary `U_col[c]` diagonalizing column `c` of the Mermin–Peres magic
square. -/
@[expose] noncomputable def colGate : Fin 3 → Gate 2
  | 0 => Gate.swap * hadamardRightGate
  | 1 => hadamardLeftGate
  | 2 => hadamardLeftGate * Gate.cnot

/-- The 2-qubit Clifford unitary applied to the even-position pair `(0, 2s), (1, 2s)` at a site
carrying tag `tag`. -/
@[expose] noncomputable def bgkEvenSiteGate : BGKSiteTag → Gate 2
  | .off => 1
  | .path => hadamardLeftGate * hadamardRightGate
  | .alice r => rowGate r
  | .bob c => colGate c

/-- Two-wire embedding selecting the even-position pair `(0, 2s), (1, 2s)` at site `s`. -/
@[expose] def bgkEvenPairWires (N : ℕ) (s : Fin N) : Fin 2 ↪ Fin (bgkQubits N) :=
  wire2 (bgkTrackQubit N 0 (bgkSitePos N s)) (bgkTrackQubit N 1 (bgkSitePos N s))
    (bgkTrackQubit_ne_track N (bgkSitePos N s))

/-- Layer 1: Hadamard on all `bgkQubits N` qubits. -/
@[expose] noncomputable def bgkLayer1 (N : ℕ) : List (PlacedGate (bgkQubits N)) :=
  (List.finRange (bgkQubits N)).map fun q => ⟨1, Gate.hadamard, wire1 q⟩

/-- Track-`t` `CZ` edges connecting `w₀ j` to `w₁ j` across `j : Fin (N - 1)`. -/
@[expose] noncomputable def bgkCZTrack (N : ℕ) {t : Fin 2}
    (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
    (hne : ∀ j, bgkTrackQubit N t (w₀ j) ≠ bgkTrackQubit N t (w₁ j)) :
    List (PlacedGate (bgkQubits N)) :=
  (List.finRange (N - 1)).map fun j =>
    ⟨2, Gate.cz, wire2 (bgkTrackQubit N t (w₀ j)) (bgkTrackQubit N t (w₁ j)) (hne j)⟩

/-- Both tracks of `CZ` edges connecting `w₀ j` to `w₁ j` across `j : Fin (N - 1)`. -/
@[expose] noncomputable def bgkCZLayer (N : ℕ) (w₀ w₁ : Fin (N - 1) → Fin (2 * N - 1))
    (hne : ∀ j, w₀ j ≠ w₁ j) : List (PlacedGate (bgkQubits N)) :=
  bgkCZTrack (t := 0) N w₀ w₁ (fun j h => hne j (by grind)) ++
    bgkCZTrack (t := 1) N w₀ w₁ (fun j h => hne j (by grind))

/-- Layer 2: `CZ` on all even edges `(2j, 2j+1)` of both tracks. -/
@[expose] noncomputable def bgkLayer2 (N : ℕ) : List (PlacedGate (bgkQubits N)) :=
  bgkCZLayer N (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
    (fun j h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega)

/-- Layer 3: `CZ` on all odd edges `(2j+1, 2j+2)` of both tracks. -/
@[expose] noncomputable def bgkLayer3 (N : ℕ) : List (PlacedGate (bgkQubits N)) :=
  bgkCZLayer N (fun j => ⟨2 * j.val + 1, by omega⟩) (fun j => ⟨2 * j.val + 2, by omega⟩)
    (fun j h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega)

/-- Optional odd-position Hadamard gates on `(0, 2s + 1)` and `(1, 2s + 1)` at site `s`. -/
@[expose] noncomputable def bgkOddHadamards (N : ℕ) (s : Fin N) :
    List (PlacedGate (bgkQubits N)) :=
  if hs : s.val + 1 < N then
    let oddPos : Fin (2 * N - 1) := ⟨2 * s.val + 1, by omega⟩
    [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 oddPos)⟩,
     ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 oddPos)⟩]
  else []

/-- Membership characterization for `bgkOddHadamards N s`. -/
theorem mem_bgkOddHadamards_iff {N : ℕ} {s : Fin N} {g : PlacedGate (bgkQubits N)} :
    g ∈ bgkOddHadamards N s ↔
      ∃ (hs : s.val + 1 < N) (t : Fin 2),
        g = ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t ⟨2 * s.val + 1, by omega⟩)⟩ := by
  unfold bgkOddHadamards
  split_ifs with hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun h => ?_, ?_⟩
    · rcases h with rfl | rfl
      · exact ⟨hs, 0, rfl⟩
      · exact ⟨hs, 1, rfl⟩
    · rintro ⟨_, t, rfl⟩
      fin_cases t <;> simp
  · simp [hs]

/-- Site-local measurement gates at site `s : Fin N`, determined solely by `τ s`. -/
@[expose] noncomputable def bgkSiteLayer4 (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    List (PlacedGate (bgkQubits N)) :=
  match τ s with
  | .off => []
  | .path =>
      [⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 0 (bgkSitePos N s))⟩,
       ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N 1 (bgkSitePos N s))⟩] ++ bgkOddHadamards N s
  | .alice r => [⟨2, rowGate r, bgkEvenPairWires N s⟩] ++ bgkOddHadamards N s
  | .bob c => [⟨2, colGate c, bgkEvenPairWires N s⟩]

/-- Layer 4: strictly site-local Clifford measurement layer controlled by `τ`. -/
@[expose] noncomputable def bgkLayer4 (N : ℕ) (τ : Fin N → BGKSiteTag) :
    List (PlacedGate (bgkQubits N)) :=
  (List.finRange N).flatMap (bgkSiteLayer4 N τ)

/-- Case characterization of every gate appearing in `bgkSiteLayer4 N τ s`. -/
theorem bgkSiteLayer4_mem_cases {N : ℕ} {τ : Fin N → BGKSiteTag} {s : Fin N}
    {g : PlacedGate (bgkQubits N)} (hg : g ∈ bgkSiteLayer4 N τ s) :
    (∃ (t : Fin 2) (w : Fin (2 * N - 1)),
        g = ⟨1, Gate.hadamard, wire1 (bgkTrackQubit N t w)⟩ ∧ w.val / 2 = s.val) ∨
    (∃ U : Gate 2, g = ⟨2, U, bgkEvenPairWires N s⟩) := by
  unfold bgkSiteLayer4 at hg
  cases hτ : τ s with
  | off => simp [hτ] at hg
  | path =>
    simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_bgkOddHadamards_iff] at hg
    rcases hg with (rfl | rfl) | ⟨hs, t, rfl⟩
    · exact Or.inl ⟨0, bgkSitePos N s, rfl, by simp⟩
    · exact Or.inl ⟨1, bgkSitePos N s, rfl, by simp⟩
    · exact Or.inl ⟨t, ⟨2 * s.val + 1, by omega⟩, rfl, by
        dsimp only
        omega⟩
  | alice r =>
    simp only [hτ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_bgkOddHadamards_iff] at hg
    rcases hg with rfl | ⟨hs, t, rfl⟩
    · exact Or.inr ⟨rowGate r, rfl⟩
    · exact Or.inl ⟨t, ⟨2 * s.val + 1, by omega⟩, rfl, by
        dsimp only
        omega⟩
  | bob c =>
    simp only [hτ, List.mem_cons, List.not_mem_nil, or_false] at hg
    exact Or.inr ⟨colGate c, hg⟩

/-- Every wire touched by a gate in `bgkSiteLayer4 N τ s` belongs to site `s`'s block
(`w.val / 2 = s.val`). -/
theorem bgkSiteLayer4_wire_div (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N)
    {g : PlacedGate (bgkQubits N)} (hg : g ∈ bgkSiteLayer4 N τ s) (i : Fin g.arity) :
    ∃ (t : Fin 2) (w : Fin (2 * N - 1)),
      g.wires i = bgkTrackQubit N t w ∧ w.val / 2 = s.val := by
  rcases bgkSiteLayer4_mem_cases hg with ⟨t, w, rfl, hd⟩ | ⟨U, rfl⟩
  · exact ⟨t, w, rfl, hd⟩
  · fin_cases i
    · exact ⟨0, bgkSitePos N s, rfl, by simp⟩
    · exact ⟨1, bgkSitePos N s, rfl, by simp⟩

private theorem isDisjointLayer_siteLayer4 (N : ℕ) (τ : Fin N → BGKSiteTag) (s : Fin N) :
    IsDisjointLayer (bgkSiteLayer4 N τ s) := by
  have hne_odd (hs : s.val + 1 < N) (t₁ t₂ : Fin 2) :
      bgkTrackQubit N t₁ (bgkSitePos N s) ≠ bgkTrackQubit N t₂ ⟨2 * s.val + 1, by omega⟩ :=
    fun h => by
      have hv := congrArg Fin.val (bgkTrackQubit_eq_iff.1 h).2
      grind
  have hpair {g₁ g₂ : PlacedGate (bgkQubits N)} (h : ∀ i j, g₁.wires i ≠ g₂.wires j) :
      IsDisjointLayer [g₁, g₂] :=
    List.pairwise_cons.2 ⟨fun g hg => (List.mem_singleton.1 hg) ▸ h, List.pairwise_singleton _ _⟩
  have hodd_disj : IsDisjointLayer (bgkOddHadamards N s) := by
    unfold bgkOddHadamards
    split_ifs with hs
    · exact hpair fun _ _ => bgkTrackQubit_ne_track N _
    · exact List.Pairwise.nil
  unfold bgkSiteLayer4
  cases τ s with
  | off => exact List.Pairwise.nil
  | path =>
    refine List.pairwise_append.2 ⟨hpair fun _ _ => bgkTrackQubit_ne_track N _, hodd_disj,
      fun g₁ hg₁ g₂ hg₂ _ _ => ?_⟩
    obtain ⟨hs, t₂, rfl⟩ := mem_bgkOddHadamards_iff.1 hg₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁
    rcases hg₁ with rfl | rfl
    · exact hne_odd hs 0 t₂
    · exact hne_odd hs 1 t₂
  | alice r =>
    refine List.pairwise_append.2 ⟨List.pairwise_singleton _ _, hodd_disj,
      fun g₁ hg₁ g₂ hg₂ i _ => ?_⟩
    obtain ⟨hs, t₂, rfl⟩ := mem_bgkOddHadamards_iff.1 hg₂
    have hg₁' := List.mem_singleton.1 hg₁
    subst hg₁'
    fin_cases i
    · exact hne_odd hs 0 t₂
    · exact hne_odd hs 1 t₂
  | bob c => exact List.pairwise_singleton _ _

/-- Layer 4 (`bgkLayer4 N τ`) consists of pairwise wire-disjoint gates. -/
theorem isDisjointLayer_layer4 (N : ℕ) (τ : Fin N → BGKSiteTag) :
    IsDisjointLayer (bgkLayer4 N τ) := by
  unfold IsDisjointLayer bgkLayer4
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ => isDisjointLayer_siteLayer4 N τ s, ?_⟩
  refine (List.nodup_finRange N).imp fun {s₁ s₂} hne g₁ hg₁ g₂ hg₂ i j heq => ?_
  obtain ⟨t₁, w₁, hw₁, hd₁⟩ := bgkSiteLayer4_wire_div N τ s₁ hg₁ i
  obtain ⟨t₂, w₂, hw₂, hd₂⟩ := bgkSiteLayer4_wire_div N τ s₂ hg₂ j
  rw [hw₁, hw₂] at heq
  have hw := congrArg Fin.val (bgkTrackQubit_eq_iff.1 heq).2
  exact hne (Fin.ext (by omega))

/-! ### 3. Shared matrix, sign, permutation, and Hadamard-layer helpers -/

/-- Multiplicativity of `signVal` lifted to `ℂ`. -/
theorem ofReal_signVal_xor (a b : Bool) :
    (signVal (a ^^ b) : ℂ) = (signVal a : ℂ) * (signVal b : ℂ) := by
  rw [signVal_xor, Complex.ofReal_mul]

/-- Normalization identity `(1 / √2) * (1 / √2) = 1 / 2` in `ℂ`. -/
theorem inv_sqrt_two_mul_self :
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul]
  simp only [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem hadamard_apply_signVal (a b : Bool) :
    (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
      ((1 / √2 : ℝ) : ℂ) * (signVal (a && b) : ℂ) := by
  rw [Gate.hadamard_apply]
  cases a <;> cases b <;> simp [signVal, one_div]

/-- Matrix entry of a placed 2-qubit gate on distinct wires `(q₀, q₁)`. -/
theorem placed_wire2_matrix_apply {m : ℕ} (q₀ q₁ : Fin m) (h : q₀ ≠ q₁) (U : Gate 2)
    (y x : Fin m → Bool) :
    ((⟨2, U, wire2 q₀ q₁ h⟩ : PlacedGate m).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      if ∀ j, j ≠ q₀ → j ≠ q₁ → y j = x j then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ![y q₀, y q₁] ![x q₀, x q₁] else 0 := by
  simp only [PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 2, wire2 q₀ q₁ h i = j) → y j = x j) ↔
      (∀ j, j ≠ q₀ → j ≠ q₁ → y j = x j) :=
    ⟨fun H j h0 h1 => H j fun ⟨i, hi⟩ => by fin_cases i <;> simp_all,
     fun H j hj => H j (fun h0 => hj ⟨0, h0.symm⟩) (fun h1 => hj ⟨1, h1.symm⟩)⟩
  refine if_congr hiff ?_ rfl
  exact congrArg₂ (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (funext fun i : Fin 2 => by fin_cases i <;> rfl)
    (funext fun i : Fin 2 => by fin_cases i <;> rfl)

private theorem place_hadamard_fin2_apply (q r : Fin 2) (hne : q ≠ r) (y x : Fin 2 → Bool) :
    (place (wire1 q) Gate.hadamard : Matrix _ _ ℂ) y x =
      if y r = x r then ((1 / √2 : ℝ) : ℂ) * (signVal (y q && x q) : ℂ) else 0 := by
  simp only [place_apply]
  change (if ∀ j : Fin 2, (¬∃ _ : Fin 1, q = j) → y j = x j then
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => y q) (fun _ => x q) else 0) = _
  have hiff : (∀ j : Fin 2, (¬∃ _ : Fin 1, q = j) → y j = x j) ↔ y r = x r := by
    refine ⟨fun h => h r (fun ⟨_, h0⟩ => hne h0), fun h j hj => ?_⟩
    have hjr : j = r := by fin_cases q <;> fin_cases r <;> fin_cases j <;> simp_all
    exact hjr ▸ h
  rw [if_congr hiff (hadamard_apply_signVal (y q) (x q)) rfl]

/-- Matrix entry of `hadamardLeftGate`. -/
theorem hadamardLeftGate_apply (y x : Fin 2 → Bool) :
    (hadamardLeftGate : Matrix _ _ ℂ) y x =
      if y 1 = x 1 then ((1 / √2 : ℝ) : ℂ) * (signVal (y 0 && x 0) : ℂ) else 0 :=
  place_hadamard_fin2_apply 0 1 (by decide) y x

/-- Matrix entry of `hadamardRightGate`. -/
theorem hadamardRightGate_apply (y x : Fin 2 → Bool) :
    (hadamardRightGate : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then ((1 / √2 : ℝ) : ℂ) * (signVal (y 1 && x 1) : ℂ) else 0 :=
  place_hadamard_fin2_apply 1 0 (by decide) y x

/-- Product matrix entry of `hadamardLeftGate * hadamardRightGate`. -/
theorem hadamardLeft_mul_hadamardRight (z₀ z₁ x₀ x₁ : Bool) :
    ((hadamardLeftGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
        (hadamardRightGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) ![z₀, z₁] ![x₀, x₁] =
      (1 / 2 : ℂ) * (signVal ((z₀ && x₀) ^^ (z₁ && x₁)) : ℂ) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (![x₀, z₁] : Fin 2 → Bool)]
  · simp only [hadamardLeftGate_apply, hadamardRightGate_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte]
    rw [mul_mul_mul_comm, inv_sqrt_two_mul_self, ← ofReal_signVal_xor]
  · intro u hu
    rw [hadamardLeftGate_apply, hadamardRightGate_apply]
    by_cases h1 : z₁ = u 1
    · by_cases h0 : u 0 = x₀
      · exact absurd (funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1.symm) hu
      · simp [h0]
    · simp [h1]

/-- Permuting a pairwise wire-disjoint layer preserves its circuit unitary matrix. -/
theorem matrix_eq_of_perm_disjoint {m : ℕ} {L₁ L₂ : Circuit m} (hp : L₁.Perm L₂)
    (hd : IsDisjointLayer L₁) : Circuit.matrix L₁ = Circuit.matrix L₂ := by
  induction hp with
  | nil => rfl
  | cons g _ ih =>
    rw [Circuit.matrix_cons, Circuit.matrix_cons, ih (List.pairwise_cons.1 hd).2]
  | swap g₁ g₂ l =>
    have hdisj := (List.pairwise_cons.1 hd).1 g₁ List.mem_cons_self
    rw [Circuit.matrix_cons, Circuit.matrix_cons, Circuit.matrix_cons, Circuit.matrix_cons,
      mul_assoc, PlacedGate.matrix_comm_of_disjoint (fun i j => (hdisj j i).symm), ← mul_assoc]
  | trans hp1 _ ih1 ih2 =>
    have hd2 : IsDisjointLayer _ :=
      (hp1.pairwise_iff (fun {_ _} h i j => (h j i).symm)).1 hd
    exact (ih1 hd).trans (ih2 hd2)

/-- Matrix entry of a duplicate-free list of single-qubit Hadamard gates, via
`SingleQubitLayer.singleLayer_map_eq`. -/
theorem singleLayer_hadamard_list_matrix {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup)
    (y x : Fin m → Bool) :
    (Circuit.matrix (L.map fun q => (⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate m)) :
        Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      if ∀ q ∉ L.toFinset, y q = x q then
        (((1 / √2 : ℝ) : ℂ) ^ L.length) *
          ∏ q ∈ L.toFinset, (signVal (y q && x q) : ℂ)
      else 0 := by
  classical
  have hwire : (L.map fun q => (⟨1, Gate.hadamard, wire1 q⟩ : PlacedGate m)) =
      L.map fun q => (⟨1, Gate.hadamard, singleWireEmb q⟩ : PlacedGate m) :=
    List.map_congr_left fun q _ => by
      rw [show wire1 q = singleWireEmb q from
        Function.Embedding.ext fun _ => by simp [wire1_apply, singleWireEmb_apply]]
  rw [hwire, congrArg Subtype.val (singleLayer_map_eq (fun _ : Fin m => Gate.hadamard) L hnd),
    singleLayer_apply]
  have h1 (a b : Bool) :
      ((1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
        if a = b then 1 else 0 := by
    rw [OneMemClass.coe_one, Matrix.one_apply]
    exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
  by_cases hall : ∀ q ∉ L.toFinset, y q = x q
  · rw [ite_eq_left hall, ← Finset.prod_mul_prod_compl L.toFinset]
    have hon : (∏ q ∈ L.toFinset,
        ((if q ∈ L then Gate.hadamard else 1 : Gate 1) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)) =
        (((1 / √2 : ℝ) : ℂ) ^ L.length) * ∏ q ∈ L.toFinset, (signVal (y q && x q) : ℂ) := by
      rw [Finset.prod_congr rfl fun q hq => by
            rw [ite_eq_left (List.mem_toFinset.1 hq), hadamard_apply_signVal],
        Finset.prod_mul_distrib, Finset.prod_const, List.toFinset_card_of_nodup hnd]
    have hoff : (∏ q ∈ L.toFinsetᶜ,
        ((if q ∈ L then Gate.hadamard else 1 : Gate 1) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)) = 1 :=
      Finset.prod_eq_one fun q hq => by
        have hql : q ∉ L.toFinset := by simpa using hq
        rw [ite_eq_right (by simpa using hql), h1, ite_eq_left (hall q hql)]
    rw [hon, hoff, mul_one]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨q, hq, hne⟩ := hall
    exact Finset.prod_eq_zero (mem_univ q)
      (by rw [ite_eq_right (by simpa using hq), h1, ite_eq_right hne])

end Cslib.Quantum.Internal
