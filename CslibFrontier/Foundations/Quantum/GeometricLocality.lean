/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bravyi–Terhal (2009) and Bravyi–Poulin–Terhal (2010) geometric locality tradeoffs

This module formalizes the geometric locality tradeoffs for `D`-dimensional local Pauli stabilizer
codes embedded on a `D`-dimensional lattice `(ℤ/Lℤ)^D` (periodic boundary conditions, subsuming
open boundary conditions `[0, L)^D`) with at most `ρ` physical qubits per lattice site and
stabilizer generators of `ℓ_∞`-diameter at most `r`:

1. **Lattice metrics and local stabilizer codes (`openCoordDist`, `toricCoordDist`, `openLinfDist`,
   `toricLinfDist`, `LocalStabilizerCode`, `LocalStabilizerCode.ofOpenBoundary`):**
   Periodic and open `ℓ_∞` metrics on `Fin D → Fin L`, translation invariance on the torus, and
   qubit-to-site capacity bounds (`|qubitsIn S| ≤ ρ * |S|`).
2. **Bravyi–Terhal distance bound (`bravyi_terhal_distance_bound`,
   `bravyi_terhal_distance_bound_1d`, `bravyi_terhal_distance_bound_2d`):**
   Partitioning the torus along one axis into an even number of alternating slabs of width in
   `[r + 1, 2 (r + 1)]` and applying the Union Lemma + Correctable-Pair Dimension Bound yields
   `d ≤ 2 * ρ * (r + 1) * L ^ (D - 1)` whenever `0 < k` ([BravyiTerhal2009, Theorem 1]),
   including the 1D constant-distance bound `d ≤ 2 * ρ * (r + 1)` and 2D linear bound
   `d ≤ 2 * ρ * (r + 1) * L`.
3. **Hypercube correctability (`isCorrectable_toricBox`):**
   Iterating the abstract local-cleaning Expansion Lemma across `(D - 1)`-dimensional slices shows
   that every `D`-dimensional hypercube of side `ℓ` is correctable whenever
   `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d` (the stabilizer-code hypercube-correctability
   step for [BravyiPoulinTerhal2010]).
4. **Bravyi–Poulin–Terhal rate–distance tradeoff (`bpt_rate_distance_tradeoff_nat`,
   `bpt_rate_distance_tradeoff_2d`, `bpt_rate_distance_tradeoff`):**
   Decomposing the torus into decoupled hypercube cores `A`, decoupled face-wall segments `B`, and
   a codimension-2 skeleton `C` of density `O(D (D - 1) (r + 1)² / P²)`, then averaging over all
   `L^D` lattice translations and choosing the maximal correctable cell scale `P`, proves
   the 2D tradeoff `k * d ^ 2 ≤ bptConst 2 r ρ * n` ([BravyiPoulinTerhal2010], main theorem)
   together with its unconditional `D`-dimensional generalization (`D ≥ 2`) noted in
   [BravyiPoulinTerhal2010], in both polynomial `ℕ` form
   `k ^ (D - 1) * d ^ 2 ≤ bptConst D r ρ * n ^ (D - 1)` and real-exponent form
   `k * d ^ (2 / (D - 1)) ≤ C(D, r, ρ) * n`.

## Main definitions

* `Cslib.Quantum.openCoordDist`, `Cslib.Quantum.toricCoordDist`, `Cslib.Quantum.openLinfDist`,
  `Cslib.Quantum.toricLinfDist`: open and periodic `ℓ_∞` distances on `(Fin L)^D`
  (with `toricLinfDist_le_openLinfDist`).
* `Cslib.Quantum.LocalStabilizerCode`, `Cslib.Quantum.LocalStabilizerCode.ofOpenBoundary`,
  `Cslib.Quantum.LocalStabilizerCode.qubitsIn`: geometrically local Pauli stabilizer codes on
  `(ℤ/Lℤ)^D` (and `[0, L)^D`).
* `Cslib.Quantum.bptConst`: explicit polynomial constant for the Bravyi–Poulin–Terhal tradeoff.

## Main results

* `Cslib.Quantum.bravyi_terhal_distance_bound`, `Cslib.Quantum.bravyi_terhal_distance_bound_1d`,
  `Cslib.Quantum.bravyi_terhal_distance_bound_2d`: Bravyi–Terhal `d = O(L^{D-1})` distance bounds
  ([BravyiTerhal2009, Theorem 1]).
* `Cslib.Quantum.isCorrectable_toricBox`: stabilizer-code hypercube correctability
  (supporting [BravyiPoulinTerhal2010]).
* `Cslib.Quantum.bpt_rate_distance_tradeoff_nat`, `Cslib.Quantum.bpt_rate_distance_tradeoff_2d`,
  `Cslib.Quantum.bpt_rate_distance_tradeoff`: Bravyi–Poulin–Terhal 2D `k d² = O(n)` tradeoff and
  its `D`-dimensional generalization `k d^{2/(D-1)} = O(n)` (`D ≥ 2`) ([BravyiPoulinTerhal2010]).

## References

* [S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory
  based on stabilizer codes*][BravyiTerhal2009]
* [S. Bravyi, D. Poulin, and B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*][BravyiPoulinTerhal2010]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### 1. Open and periodic lattice metrics on `(Fin L)^D` -/

/-- Open-boundary 1D coordinate distance `|a - b|` on `Fin L`. -/
@[expose] def openCoordDist {L : ℕ} (a b : Fin L) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else a.val - b.val

/-- Periodic (toric) 1D coordinate distance `min(|a - b|, L - |a - b|)` on `Fin L`. -/
@[expose] def toricCoordDist (L : ℕ) (a b : Fin L) : ℕ :=
  min (openCoordDist a b) (L - openCoordDist a b)

private lemma toricCoordDist_le_openCoordDist {L : ℕ} (a b : Fin L) :
    toricCoordDist L a b ≤ openCoordDist a b :=
  min_le_left _ _

/-- `toricCoordDist` is symmetric. -/
theorem toricCoordDist_comm (L : ℕ) (a b : Fin L) :
    toricCoordDist L a b = toricCoordDist L b a := by
  simp only [toricCoordDist, openCoordDist]
  split_ifs <;> omega

/-- `toricCoordDist` vanishes on equal coordinates. -/
theorem toricCoordDist_self (L : ℕ) (a : Fin L) : toricCoordDist L a a = 0 := by
  simp only [toricCoordDist, openCoordDist, le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_min]

/-- Open-boundary `ℓ_∞` distance on `(Fin L)^D`. -/
@[expose] def openLinfDist {D L : ℕ} (x y : Fin D → Fin L) : ℕ :=
  Finset.univ.sup fun i => openCoordDist (x i) (y i)

/-- Periodic (toric) `ℓ_∞` distance on `(Fin L)^D`. -/
@[expose] def toricLinfDist {D L : ℕ} (x y : Fin D → Fin L) : ℕ :=
  Finset.univ.sup fun i => toricCoordDist L (x i) (y i)

/-- Characterization of `toricLinfDist x y ≤ r` coordinatewise. -/
theorem toricLinfDist_le_iff {D L : ℕ} (x y : Fin D → Fin L) (r : ℕ) :
    toricLinfDist x y ≤ r ↔ ∀ i : Fin D, toricCoordDist L (x i) (y i) ≤ r := by
  simp only [toricLinfDist, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Periodic `ℓ_∞` distance is bounded by open `ℓ_∞` distance. -/
theorem toricLinfDist_le_openLinfDist {D L : ℕ} (x y : Fin D → Fin L) :
    toricLinfDist x y ≤ openLinfDist x y :=
  Finset.sup_mono_fun fun i _ => toricCoordDist_le_openCoordDist (x i) (y i)

/-- Cyclic translation of a 1D torus coordinate `x` by `o` modulo `L`. -/
@[expose] def toricShift {L : ℕ} (o x : Fin L) : Fin L :=
  ⟨(x.val + o.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- Inverse cyclic translation of a 1D torus coordinate `x` by `-o` modulo `L`. -/
@[expose] def toricUnshift {L : ℕ} (o x : Fin L) : Fin L :=
  ⟨(x.val + L - o.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- Explicit value formula for `toricShift`. -/
theorem toricShift_val {L : ℕ} (o x : Fin L) :
    (toricShift o x).val = if x.val + o.val < L then x.val + o.val else x.val + o.val - L := by
  dsimp only [toricShift]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Explicit value formula for `toricUnshift`. -/
theorem toricUnshift_val {L : ℕ} (o x : Fin L) :
    (toricUnshift o x).val = if o.val ≤ x.val then x.val - o.val else x.val + L - o.val := by
  dsimp only [toricUnshift]
  split_ifs with h
  · rw [show x.val + L - o.val = x.val - o.val + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- `toricUnshift o` is a left inverse to `toricShift o`. -/
theorem toricUnshift_toricShift {L : ℕ} (o x : Fin L) :
    toricUnshift o (toricShift o x) = x := by
  apply Fin.ext
  rw [toricUnshift_val, toricShift_val]
  split_ifs <;> omega

/-- `toricUnshift o` is a right inverse to `toricShift o`. -/
theorem toricShift_toricUnshift {L : ℕ} (o x : Fin L) :
    toricShift o (toricUnshift o x) = x := by
  apply Fin.ext
  rw [toricShift_val, toricUnshift_val]
  split_ifs <;> omega

/-- `toricCoordDist` is invariant under cyclic translation. -/
theorem toricCoordDist_toricShift {L : ℕ} (o a b : Fin L) :
    toricCoordDist L (toricShift o a) (toricShift o b) = toricCoordDist L a b := by
  simp only [toricCoordDist, openCoordDist, toricShift_val]
  split_ifs <;> omega

/-- `toricLinfDist` is invariant under coordinatewise cyclic translation. -/
theorem toricLinfDist_shift {D L : ℕ} (o x y : Fin D → Fin L) :
    toricLinfDist (fun i => toricShift (o i) (x i)) (fun i => toricShift (o i) (y i)) =
      toricLinfDist x y :=
  Finset.sup_congr rfl fun i _ => toricCoordDist_toricShift (o i) (x i) (y i)

private lemma lt_toricCoordDist_of_le {L r : ℕ} {a b : Fin L}
    (hle : a.val ≤ b.val) (h1 : r < b.val - a.val) (h2 : r < L - (b.val - a.val)) :
    r < toricCoordDist L a b := by
  simp only [toricCoordDist, openCoordDist, ite_eq_left hle]
  omega

private lemma lt_toricLinfDist_of_coord {D L r : ℕ} {x y : Fin D → Fin L} (i : Fin D)
    (h : r < toricCoordDist L (x i) (y i)) : r < toricLinfDist x y :=
  lt_of_lt_of_le h (Finset.le_sup (f := fun j => toricCoordDist L (x j) (y j)) (Finset.mem_univ i))

/-- Site-capacity cardinality bound for any placement `pos : Fin n → (Fin D → Fin L)`. -/
theorem card_filter_pos_mem_le {D L ρ n : ℕ} (pos : Fin n → (Fin D → Fin L))
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (S : Finset (Fin D → Fin L)) :
    (Finset.univ.filter fun q : Fin n => pos q ∈ S).card ≤ ρ * S.card :=
  calc (Finset.univ.filter fun q : Fin n => pos q ∈ S).card
      = ∑ x ∈ S, ((Finset.univ.filter fun q : Fin n => pos q ∈ S).filter fun q => pos q = x).card :=
          Finset.card_eq_sum_card_fiberwise fun _ h => (Finset.mem_filter.mp h).2
    _ ≤ ∑ _x ∈ S, ρ := Finset.sum_le_sum fun x _ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
            (hcap x)
    _ = ρ * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Total qubit count bound `n ≤ ρ * L ^ D` from site capacity `ρ`. -/
theorem n_le_mul_pow_of_site_cap {D L ρ n : ℕ} (pos : Fin n → (Fin D → Fin L))
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ) :
    n ≤ ρ * L ^ D := by
  simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun] using card_filter_pos_mem_le pos hcap Finset.univ

/-- Two site regions separated by `toricLinfDist > r` induce decoupled qubit sets for any
`r`-local generator set `gens`. -/
private theorem isDecoupled_filter_pos_of_dist_gt {D L r n : ℕ} {gens : Finset (PauliVec n)}
    {pos : Fin n → (Fin D → Fin L)}
    (hloc : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g, toricLinfDist (pos u) (pos v) ≤ r)
    {S₁ S₂ : Finset (Fin D → Fin L)}
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, r < toricLinfDist x y) :
    IsDecoupled gens (Finset.univ.filter fun q => pos q ∈ S₁)
      (Finset.univ.filter fun q => pos q ∈ S₂) := by
  refine ⟨Finset.disjoint_left.mpr fun q hq1 hq2 => ?_, fun g hg => ?_⟩
  · have hlt := hsep (pos q) (Finset.mem_filter.mp hq1).2 (pos q) (Finset.mem_filter.mp hq2).2
    have h0 : toricLinfDist (pos q) (pos q) ≤ 0 :=
      (toricLinfDist_le_iff _ _ _).mpr fun _ => by rw [toricCoordDist_self]
    omega
  · by_cases h1 : Disjoint (pauliSupp g) (Finset.univ.filter fun q => pos q ∈ S₁)
    · exact Or.inl h1
    · refine Or.inr (Finset.disjoint_left.mpr fun v hvg hv2 => ?_)
      obtain ⟨u, hug, hu1⟩ := Finset.not_disjoint_iff.mp h1
      have hle := hloc g hg u hug v hvg
      have hgt := hsep (pos u) (Finset.mem_filter.mp hu1).2 (pos v) (Finset.mem_filter.mp hv2).2
      omega

/-- Cyclic translation preserves the site-capacity bound `ρ`. -/
theorem site_cap_toricShift {D L ρ n : ℕ} {pos : Fin n → (Fin D → Fin L)}
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (o : Fin D → Fin L) (x : Fin D → Fin L) :
    (Finset.univ.filter fun q : Fin n => (fun i => toricShift (o i) (pos q i)) = x).card ≤ ρ := by
  refine (Finset.card_le_card
    (t := Finset.univ.filter fun q => pos q = fun i => toricUnshift (o i) (x i)) ?_).trans (hcap _)
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  funext i
  rw [← toricUnshift_toricShift (o i) (pos q i), congrFun hq i]

/-- Exact torus shift-averaging identity: summing the number of shifted qubits landing in `R`
over all `L ^ D` lattice translations `o` equals `n * R.card`. -/
private theorem sum_card_filter_toricShift_eq {D L n : ℕ} (pos : Fin n → (Fin D → Fin L))
    (R : Finset (Fin D → Fin L)) :
    ∑ o : Fin D → Fin L,
        (Finset.univ.filter fun q : Fin n => (fun i => toricShift (o i) (pos q i)) ∈ R).card =
      n * R.card := by
  have hcomm (a b : Fin L) : toricShift a b = toricShift b a :=
    Fin.ext (by simp only [toricShift, add_comm])
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner (q : Fin n) :
      (∑ o : Fin D → Fin L,
        if (fun i => toricShift (o i) (pos q i)) ∈ R then 1 else 0) = R.card := by
    let e : (Fin D → Fin L) ≃ (Fin D → Fin L) :=
      Equiv.piCongrRight fun i =>
        ⟨fun o => toricShift o (pos q i), toricUnshift (pos q i),
          fun o => by simp only [hcomm o (pos q i), toricUnshift_toricShift],
          fun y => by simp only [hcomm (toricUnshift (pos q i) y) (pos q i),
            toricShift_toricUnshift]⟩
    rw [Fintype.sum_equiv e
        (fun o => if (fun i => toricShift (o i) (pos q i)) ∈ R then 1 else 0)
        (fun y => if y ∈ R then 1 else 0) fun _ => rfl,
      ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [hinner]

/-! ### 2. Geometrically local Pauli stabilizer codes -/

/-- A `D`-dimensional geometrically local Pauli stabilizer code on `n` physical qubits embedded on
the periodic lattice `(ℤ/Lℤ)^D` with at most `ρ` qubits per site and stabilizer generators of
periodic `ℓ_∞`-diameter at most `r`. -/
structure LocalStabilizerCode (D L r ρ n : ℕ) where
  /-- The underlying Pauli stabilizer code on `n` qubits. -/
  code : StabilizerCode n
  /-- Finite generating set of `code.stab`. -/
  gens : Finset (PauliVec n)
  /-- `gens` spans the stabilizer subspace `code.stab`. -/
  span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.stab
  /-- Lattice site assigned to each physical qubit. -/
  pos : Fin n → (Fin D → Fin L)
  /-- At most `ρ` qubits occupy any single lattice site. -/
  site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ
  /-- Every generator in `gens` has periodic `ℓ_∞`-diameter at most `r`. -/
  local_gens : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
    toricLinfDist (pos u) (pos v) ≤ r

namespace LocalStabilizerCode

variable {D L r ρ n : ℕ}

/-- Every open-boundary `r`-local stabilizer code on `[0, L)^D` is automatically a periodic
`LocalStabilizerCode` with the same parameters. -/
@[expose] def ofOpenBoundary (code : StabilizerCode n) (gens : Finset (PauliVec n))
    (span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.stab)
    (pos : Fin n → (Fin D → Fin L))
    (site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (local_gens_open : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
      openLinfDist (pos u) (pos v) ≤ r) :
    LocalStabilizerCode D L r ρ n where
  code := code
  gens := gens
  span_gens := span_gens
  pos := pos
  site_cap := site_cap
  local_gens g hg u hu v hv :=
    (toricLinfDist_le_openLinfDist _ _).trans (local_gens_open g hg u hu v hv)

/-- The set of physical qubits whose lattice sites lie in `S ⊆ (Fin L)^D`. -/
@[expose] def qubitsIn (C : LocalStabilizerCode D L r ρ n) (S : Finset (Fin D → Fin L)) :
    Finset (Fin n) :=
  Finset.univ.filter fun q => C.pos q ∈ S

/-- Membership in `C.qubitsIn S`. -/
@[simp] theorem mem_qubitsIn (C : LocalStabilizerCode D L r ρ n) (S : Finset (Fin D → Fin L))
    (q : Fin n) : q ∈ C.qubitsIn S ↔ C.pos q ∈ S := by
  simp only [qubitsIn, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_qubitsIn_le (C : LocalStabilizerCode D L r ρ n) (S : Finset (Fin D → Fin L)) :
    (C.qubitsIn S).card ≤ ρ * S.card :=
  card_filter_pos_mem_le C.pos C.site_cap S

private lemma n_le_site_cap (C : LocalStabilizerCode D L r ρ n) : n ≤ ρ * L ^ D :=
  n_le_mul_pow_of_site_cap C.pos C.site_cap

private lemma isDecoupled_qubitsIn_of_dist_gt (C : LocalStabilizerCode D L r ρ n)
    {S₁ S₂ : Finset (Fin D → Fin L)}
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, r < toricLinfDist x y) :
    IsDecoupled C.gens (C.qubitsIn S₁) (C.qubitsIn S₂) :=
  isDecoupled_filter_pos_of_dist_gt C.local_gens hsep

/-- Shifting all qubit coordinates on the torus by `o : Fin D → Fin L` yields an isomorphic
`LocalStabilizerCode` with the same underlying stabilizer code and generators. -/
private def translate (C : LocalStabilizerCode D L r ρ n) (o : Fin D → Fin L) :
    LocalStabilizerCode D L r ρ n where
  code := C.code
  gens := C.gens
  span_gens := C.span_gens
  pos q i := toricShift (o i) (C.pos q i)
  site_cap x := site_cap_toricShift C.site_cap o x
  local_gens g hg u hu v hv := by
    rw [toricLinfDist_shift]
    exact C.local_gens g hg u hu v hv

end LocalStabilizerCode

/-! ### 3. Coordinate counting helpers on `(Fin L)^D` -/

/-- Cardinality of a product filter on `(Fin L)^D`. -/
private theorem card_filter_coords_le {D L : ℕ} (S : Fin D → Finset (Fin L)) :
    (Finset.univ.filter fun x : Fin D → Fin L => ∀ i : Fin D, x i ∈ S i).card ≤
      ∏ i : Fin D, (S i).card := by
  rw [← Fintype.card_piFinset]
  exact Finset.card_le_card fun _ hx => Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hx).2

private lemma card_filter_coords_one_special_le {D L a b : ℕ} (j : Fin D)
    (A B : Finset (Fin L)) (hA : A.card ≤ a) (hB : B.card ≤ b) :
    (Finset.univ.filter fun x : Fin D → Fin L =>
      x j ∈ A ∧ ∀ i : Fin D, i ≠ j → x i ∈ B).card ≤ a * b ^ (D - 1) := by
  let F : Fin D → Finset (Fin L) := fun i => if i = j then A else B
  have hsub : (Finset.univ.filter fun x : Fin D → Fin L =>
      x j ∈ A ∧ ∀ i : Fin D, i ≠ j → x i ∈ B) ⊆
      Finset.univ.filter fun x => ∀ i : Fin D, x i ∈ F i := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      by_cases hi : i = j
      · simpa only [F, hi, ↓reduceIte] using (Finset.mem_filter.mp hx).2.1
      · simpa only [F, ite_eq_right hi] using (Finset.mem_filter.mp hx).2.2 i hi⟩
  calc _ ≤ ∏ i : Fin D, (F i).card := (Finset.card_le_card hsub).trans (card_filter_coords_le F)
    _ = (F j).card * ∏ i ∈ Finset.univ.erase j, (F i).card :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ ≤ a * ∏ _i ∈ Finset.univ.erase j, b :=
        Nat.mul_le_mul (by simpa only [F, ↓reduceIte] using hA)
          (Finset.prod_le_prod fun i hi => by
            simpa only [F, ite_eq_right (Finset.ne_of_mem_erase hi)] using hB)
    _ = a * b ^ (D - 1) := by simp [Finset.card_erase_of_mem]

/-- Cardinality of a single-coordinate slab filter on `(Fin L)^D`. -/
theorem card_filter_one_coord_le {D L : ℕ} (i0 : Fin D) (A : Finset (Fin L)) :
    (Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ A).card ≤ A.card * L ^ (D - 1) := by
  simpa only [Finset.mem_univ, implies_true, and_true] using
    card_filter_coords_one_special_le i0 A Finset.univ le_rfl (by simp)

/-- Cardinality of a two-coordinate intersection filter on `(Fin L)^D`. -/
private theorem card_filter_two_coords_le {D L : ℕ} {i0 j0 : Fin D} (hne : i0 ≠ j0)
    (A B : Finset (Fin L)) :
    (Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ A ∧ x j0 ∈ B).card ≤
      A.card * B.card * L ^ (D - 2) := by
  let S : Fin D → Finset (Fin L) := fun i =>
    if i = i0 then A else if i = j0 then B else Finset.univ
  have hjmem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j0⟩
  have hsub : (Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ A ∧ x j0 ∈ B) ⊆
      Finset.univ.filter fun x => ∀ i : Fin D, x i ∈ S i := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      dsimp only [S]
      split_ifs with h1 h2
      · exact h1 ▸ (Finset.mem_filter.mp hx).2.1
      · exact h2 ▸ (Finset.mem_filter.mp hx).2.2
      · exact Finset.mem_univ _⟩
  calc _ ≤ ∏ i : Fin D, (S i).card := (Finset.card_le_card hsub).trans (card_filter_coords_le S)
    _ = (S i0).card * ((S j0).card * ∏ i ∈ (Finset.univ.erase i0).erase j0, (S i).card) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase _ _ hjmem]
    _ = A.card * B.card * L ^ (D - 2) := by
        have hrest : ∏ i ∈ (Finset.univ.erase i0).erase j0, (S i).card =
            ∏ _i ∈ (Finset.univ.erase i0).erase j0, L :=
          Finset.prod_congr rfl fun i hi => by
            simp [S, Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
        simp [S, hne.symm, hrest, hjmem, Nat.sub_sub, mul_assoc]

/-- Cardinality bound for a half-open integer interval inside `Fin L`. -/
theorem card_interval_fin_le {L : ℕ} (a b : ℕ) :
    (Finset.univ.filter fun x : Fin L => a ≤ x.val ∧ x.val < b).card ≤ b - a := by
  simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn Fin.val
    (fun x hx => Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h => Fin.ext h)

private lemma card_interval_fin_le_of {L a b k : ℕ} (h : b - a ≤ k) :
    (Finset.univ.filter fun x : Fin L => a ≤ x.val ∧ x.val < b).card ≤ k :=
  (card_interval_fin_le a b).trans h

/-! ### 4. Bravyi–Terhal (2009) distance bound `d ≤ 2 * ρ * (r + 1) * L ^ (D - 1)` -/

private def btSlabStart (L w k j : ℕ) : ℕ :=
  if j < 2 * k - 1 then j * w
  else if j = 2 * k - 1 then (2 * k - 2) * w + (L - (2 * k - 2) * w) / 2
  else L

private lemma btSlabStart_zero (L w k : ℕ) (hk : 1 ≤ k) : btSlabStart L w k 0 = 0 := by
  simp only [btSlabStart, ite_eq_left (by omega : 0 < 2 * k - 1), zero_mul]

private lemma btSlabStart_end (L w k : ℕ) (hk : 1 ≤ k) : btSlabStart L w k (2 * k) = L := by
  simp only [btSlabStart, ite_eq_right (by omega : ¬ 2 * k < 2 * k - 1),
    ite_eq_right (by omega : 2 * k ≠ 2 * k - 1)]

private lemma btSlabStart_mono (L w k : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (hL1 : 2 * k * w ≤ L) (hL2 : L < 2 * (k + 1) * w) {j : ℕ} (hj : j < 2 * k) :
    btSlabStart L w k j + w ≤ btSlabStart L w k (j + 1) ∧
    btSlabStart L w k (j + 1) - btSlabStart L w k j ≤ 2 * w := by
  have h1 : (2 * k - 2) * w + 2 * w = 2 * k * w := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have h2 : (2 * k - 2) * w + 4 * w = 2 * (k + 1) * w := by
    rw [← add_mul, show 2 * k - 2 + 4 = 2 * (k + 1) by omega]
  simp only [btSlabStart]
  split_ifs <;> try omega
  · rw [add_mul, one_mul]
    omega
  · rw [show j = 2 * k - 2 by omega]
    omega

private lemma btSlabStart_le_of_le (L w k : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (hL1 : 2 * k * w ≤ L) (hL2 : L < 2 * (k + 1) * w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * k) :
    btSlabStart L w k a ≤ btSlabStart L w k b := by
  refine Nat.le_induction (fun _ => le_rfl) (fun m _ ih hmb => ?_) b hab hb
  exact (ih (by omega)).trans
    (le_trans (Nat.le_add_right _ _) (btSlabStart_mono L w k hw hk hL1 hL2 (by omega)).1)

private lemma btSlabStart_sep {L r k : ℕ} (hk : 1 ≤ k)
    (hL1 : 2 * k * (r + 1) ≤ L) (hL2 : L < 2 * (k + 1) * (r + 1))
    {j₁ j₂ : Fin (2 * k)} (hpar : j₁.val % 2 = j₂.val % 2) (hne : j₁ ≠ j₂)
    {a b : Fin L}
    (ha : btSlabStart L (r + 1) k j₁.val ≤ a.val ∧ a.val < btSlabStart L (r + 1) k (j₁.val + 1))
    (hb : btSlabStart L (r + 1) k j₂.val ≤ b.val ∧ b.val < btSlabStart L (r + 1) k (j₂.val + 1)) :
    r < toricCoordDist L a b := by
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂ a b
  · rw [toricCoordDist_comm]
    exact this hpar.symm hne.symm hb ha (by omega)
  have hstep (j : ℕ) (hj : j < 2 * k) :=
    (btSlabStart_mono L (r + 1) k (Nat.succ_pos r) hk hL1 hL2 hj).1
  have hle (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ 2 * k) :=
    btSlabStart_le_of_le L (r + 1) k (Nat.succ_pos r) hk hL1 hL2 hxy hy
  have hmid1 := hstep (j₁.val + 1) (by omega)
  rw [show j₁.val + 1 + 1 = j₁.val + 2 by omega] at hmid1
  have hmid2 := hle (j₁.val + 2) j₂.val (by omega) j₂.isLt.le
  refine lt_toricCoordDist_of_le
    (by have := hle (j₁.val + 1) j₂.val (by omega) j₂.isLt.le; omega) (by omega) ?_
  by_cases hlast : j₂.val + 1 < 2 * k
  · have htail1 := hstep (j₂.val + 1) hlast
    rw [show j₂.val + 1 + 1 = j₂.val + 2 by omega] at htail1
    have htail := hle (j₂.val + 2) (2 * k) (by omega) le_rfl
    rw [btSlabStart_end L (r + 1) k hk] at htail
    omega
  · have hhead := hstep 0 (by omega)
    rw [btSlabStart_zero L (r + 1) k hk, show (0 : ℕ) + 1 = 1 by rfl] at hhead
    have := hle 1 j₁.val (by omega) j₁.isLt.le
    omega

private lemma btSlabStart_cover {L w k : ℕ} (hk : 1 ≤ k) (a : Fin L) :
    ∃ j : Fin (2 * k), btSlabStart L w k j.val ≤ a.val ∧ a.val < btSlabStart L w k (j.val + 1) := by
  have hex : ∃ m, a.val < btSlabStart L w k m :=
    ⟨2 * k, by rw [btSlabStart_end L w k hk]; exact a.isLt⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ 2 * k :=
    Nat.find_min' hex (by rw [btSlabStart_end L w k hk]; exact a.isLt)
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, btSlabStart_zero L w k hk] at hspec
    omega
  have hprev := Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
  exact ⟨⟨Nat.find hex - 1, by omega⟩, Nat.le_of_not_lt hprev,
    by simpa only [Nat.sub_add_cancel hpos] using hspec⟩

/-- **Bravyi–Terhal (2009) Distance Bound** ([BravyiTerhal2009, Theorem 1]):
every `D`-dimensional `r`-local Pauli stabilizer code on `(ℤ/Lℤ)^D` (or `[0, L)^D`) with at most
`ρ` qubits per site, `k = logicalDim > 0`, and distance `d` satisfies
`d ≤ 2 * ρ * (r + 1) * L ^ (D - 1)`. -/
theorem bravyi_terhal_distance_bound {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ 2 * ρ * (r + 1) * L ^ (D - 1) := by
  have hdn : d ≤ n := C.code.distance_le_n hk hD
  have hn : n ≤ ρ * L ^ D := C.n_le_site_cap
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · simp only [Nat.zero_sub, pow_zero, mul_one] at hn ⊢
    exact (hdn.trans hn).trans (by nlinarith)
  set w : ℕ := r + 1
  by_cases hLsmall : L < 2 * w
  · have hLD : L ^ D = L * L ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hDpos]
    rw [hLD] at hn
    calc d ≤ ρ * (L * L ^ (D - 1)) := hdn.trans hn
      _ ≤ ρ * (2 * w * L ^ (D - 1)) := Nat.mul_le_mul_left ρ (Nat.mul_le_mul_right _ hLsmall.le)
      _ = 2 * ρ * w * L ^ (D - 1) := by ring
  set k : ℕ := L / (2 * w)
  have hk_pos : 1 ≤ k := Nat.div_pos (by omega) (by omega)
  have hL1 : 2 * k * w ≤ L :=
    (show k * (2 * w) = 2 * k * w by ring) ▸ Nat.div_mul_le_self L (2 * w)
  have hL2 : L < 2 * (k + 1) * w :=
    (show k * (2 * w) + 2 * w = 2 * (k + 1) * w by ring) ▸ Nat.lt_div_mul_add (by omega)
  by_contra hgt
  push Not at hgt
  let i0 : Fin D := ⟨0, hDpos⟩
  let I (j : Fin (2 * k)) : Finset (Fin L) := Finset.univ.filter fun a =>
    btSlabStart L w k j.val ≤ a.val ∧ a.val < btSlabStart L w k (j.val + 1)
  let slab (j : Fin (2 * k)) : Finset (Fin D → Fin L) := Finset.univ.filter fun x => x i0 ∈ I j
  have hslab_corr (j : Fin (2 * k)) : C.code.IsCorrectable (C.qubitsIn (slab j)) :=
    C.code.isCorrectable_of_card_lt hD <|
      calc (C.qubitsIn (slab j)).card ≤ ρ * (slab j).card := C.card_qubitsIn_le _
        _ ≤ ρ * ((I j).card * L ^ (D - 1)) := Nat.mul_le_mul_left ρ (card_filter_one_coord_le i0 _)
        _ ≤ ρ * (2 * w * L ^ (D - 1)) := Nat.mul_le_mul_left ρ <| Nat.mul_le_mul_right _ <|
            card_interval_fin_le_of (btSlabStart_mono L w k (by omega) hk_pos hL1 hL2 j.isLt).2
        _ = 2 * ρ * w * L ^ (D - 1) := by ring
        _ < d := hgt
  let part (p : ℕ) : Finset (Fin n) :=
    (Finset.univ.filter fun j : Fin (2 * k) => j.val % 2 = p).biUnion fun j => C.qubitsIn (slab j)
  have hpart_corr (p : ℕ) : C.code.IsCorrectable (part p) :=
    C.code.isCorrectable_biUnion_of_pairwise_decoupled C.span_gens _ _ (fun j _ => hslab_corr j)
      fun j₁ hj₁ j₂ hj₂ hne => C.isDecoupled_qubitsIn_of_dist_gt fun x hx y hy =>
        lt_toricLinfDist_of_coord i0 <| btSlabStart_sep hk_pos hL1 hL2
          ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm) hne
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
  have hcov (q : Fin n) : q ∈ part 0 ∨ q ∈ part 1 ∨ q ∈ (∅ : Finset (Fin n)) := by
    obtain ⟨j, hj1, hj2⟩ := btSlabStart_cover (w := w) hk_pos (C.pos q i0)
    have hq : q ∈ C.qubitsIn (slab j) := by simp [slab, I, hj1, hj2]
    rcases Nat.mod_two_eq_zero_or_one j.val with hp | hp
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨j, by simp [hp], hq⟩)
    · exact Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨j, by simp [hp], hq⟩))
  have hk0 := C.code.logicalDim_le_card_of_correctable_pair (hpart_corr 0) (hpart_corr 1) hcov
  rw [Finset.card_empty] at hk0
  omega

/-- **Bravyi–Terhal 1D constant-distance bound** ([BravyiTerhal2009, §1]):
no 1D `r`-local stabilizer code can have distance growing with `L`: `d ≤ 2 * ρ * (r + 1)`. -/
theorem bravyi_terhal_distance_bound_1d {L r ρ n d : ℕ}
    (C : LocalStabilizerCode 1 L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ 2 * ρ * (r + 1) := by
  simpa only [Nat.sub_self, pow_zero, mul_one] using bravyi_terhal_distance_bound C hk hD

/-- **Bravyi–Terhal 2D linear distance bound** ([BravyiTerhal2009, Theorem 1]):
every 2D `r`-local stabilizer code with `k > 0` satisfies `d ≤ 2 * ρ * (r + 1) * L`. -/
theorem bravyi_terhal_distance_bound_2d {L r ρ n d : ℕ}
    (C : LocalStabilizerCode 2 L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ 2 * ρ * (r + 1) * L := by
  simpa only [Nat.reduceSub, pow_one] using bravyi_terhal_distance_bound C hk hD

/-! ### 5. Hypercube correctability (stabilizer-code expansion for Bravyi–Poulin–Terhal 2010) -/

/-- The `D`-dimensional shifted hypercube of side length `ℓ` starting at `o` on `(Fin L)^D`. -/
@[expose] def toricBox {D L : ℕ} (o : Fin D → Fin L) (ℓ : ℕ) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun x => ∀ i : Fin D, ((x i).val + L - (o i).val) % L < ℓ

/-- Exterior 1D periodic `r`-boundary of `[0, m)` has cardinality at most `2 * r`. -/
theorem card_toric_extBd_1d_le {L : ℕ} (m r : ℕ) :
    (Finset.univ.filter fun b : Fin L =>
      ¬ b.val < m ∧ ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r).card ≤ 2 * r := by
  let R1 : Finset (Fin L) := Finset.univ.filter fun b => m ≤ b.val ∧ b.val < m + r
  let R2 : Finset (Fin L) := Finset.univ.filter fun b => L - r ≤ b.val ∧ b.val < L
  have hsub : (Finset.univ.filter fun b : Fin L =>
      ¬ b.val < m ∧ ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r) ⊆ R1 ∪ R2 := fun b hb => by
    obtain ⟨hnb, a, ham, hdist⟩ := (Finset.mem_filter.mp hb).2
    simp only [toricCoordDist, openCoordDist, ite_eq_left (by omega : a.val ≤ b.val),
      min_le_iff] at hdist
    simp only [R1, R2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h1 : R1.card ≤ r := card_interval_fin_le_of (by omega)
  have h2 : R2.card ≤ r := card_interval_fin_le_of (by omega)
  finset_card

/-- Closed 1D periodic `r`-neighborhood of `[0, m)` has cardinality at most `m + 2 * r`. -/
private theorem card_toric_nbhd_1d_le {L : ℕ} (m r : ℕ) :
    (Finset.univ.filter fun b : Fin L =>
      ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r).card ≤ m + 2 * r := by
  let I : Finset (Fin L) := Finset.univ.filter fun b => 0 ≤ b.val ∧ b.val < m
  let E : Finset (Fin L) := Finset.univ.filter fun b =>
    ¬ b.val < m ∧ ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r
  have hsub : (Finset.univ.filter fun b : Fin L =>
      ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r) ⊆ I ∪ E := fun b hb => by
    simp only [I, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le] at hb ⊢
    exact (Decidable.em (b.val < m)).imp_right (⟨·, hb⟩)
  have hI : I.card ≤ m := card_interval_fin_le_of (by omega)
  have hE : E.card ≤ 2 * r := card_toric_extBd_1d_le m r
  finset_card

private lemma card_sliceBox_step_sites_le {D L r ℓ t : ℕ} (i0 : Fin D) (ht : t ≤ ℓ) :
    let sliceBox : Finset (Fin D → Fin L) :=
      Finset.univ.filter fun x => (x i0).val < t ∧ ∀ i : Fin D, i ≠ i0 → (x i).val < ℓ
    let St : Finset (Fin D → Fin L) :=
      Finset.univ.filter fun x => (x i0).val = t ∧ ∀ i : Fin D, i ≠ i0 → (x i).val < ℓ
    let extBdSites : Finset (Fin D → Fin L) :=
      Finset.univ.filter fun y => y ∉ sliceBox ∧ ∃ x ∈ sliceBox, toricLinfDist x y ≤ r
    (St ∪ extBdSites).card ≤ (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) := by
  intro sliceBox St extBdSites
  have hSt_card : St.card ≤ (ℓ + 2 * r) ^ (D - 1) := by
    let A : Finset (Fin L) := Finset.univ.filter fun a => t ≤ a.val ∧ a.val < t + 1
    let B : Finset (Fin L) := Finset.univ.filter fun a => 0 ≤ a.val ∧ a.val < ℓ
    have hsub : St ⊆ Finset.univ.filter fun x => x i0 ∈ A ∧ ∀ i, i ≠ i0 → x i ∈ B := fun x hx => by
      simp only [St, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le] at hx ⊢
      exact ⟨by omega, hx.2⟩
    simpa only [one_mul] using (Finset.card_le_card hsub).trans <|
      card_filter_coords_one_special_le (a := 1) (b := ℓ + 2 * r) i0 A B
        (card_interval_fin_le_of (by omega)) (card_interval_fin_le_of (by omega))
  have hExt_card : extBdSites.card ≤ 2 * D * r * (ℓ + 2 * r) ^ (D - 1) := by
    let failAt (j : Fin D) : Finset (Fin D → Fin L) :=
      let mj := if j = i0 then t else ℓ
      Finset.univ.filter fun y =>
        y j ∈ (Finset.univ.filter fun b =>
          ¬ b.val < mj ∧ ∃ a : Fin L, a.val < mj ∧ toricCoordDist L a b ≤ r) ∧
        ∀ i, i ≠ j → y i ∈ (Finset.univ.filter fun b =>
          ∃ a : Fin L, a.val < ℓ ∧ toricCoordDist L a b ≤ r)
    have hsub : extBdSites ⊆ Finset.univ.biUnion failAt := fun y hy => by
      simp only [extBdSites, sliceBox, Finset.mem_filter, Finset.mem_univ, true_and,
        toricLinfDist_le_iff] at hy
      obtain ⟨hnotM, x, ⟨hx0, hxr⟩, hdist⟩ := hy
      obtain ⟨j, hnj⟩ : ∃ j : Fin D, ¬ (y j).val < (if j = i0 then t else ℓ) := by
        by_contra hall
        push Not at hall
        exact hnotM ⟨by simpa only [↓reduceIte] using hall i0,
          fun i hi => by simpa only [ite_eq_right hi] using hall i⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      simp only [failAt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hnj, x j, ?_, hdist j⟩, fun i _ => ⟨x i, ?_, hdist i⟩⟩
      · split_ifs with hj
        · exact hj ▸ hx0
        · exact hxr j hj
      · by_cases hi : i = i0
        · subst hi
          omega
        · exact hxr i hi
    have h := (Finset.card_le_card hsub).trans <|
      Finset.card_biUnion_le_card_mul _ _ _ fun j _ =>
        card_filter_coords_one_special_le j _ _
          (card_toric_extBd_1d_le _ r) (card_toric_nbhd_1d_le ℓ r)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  calc (St ∪ extBdSites).card ≤ St.card + extBdSites.card := Finset.card_union_le _ _
    _ ≤ (ℓ + 2 * r) ^ (D - 1) + 2 * D * r * (ℓ + 2 * r) ^ (D - 1) :=
        Nat.add_le_add hSt_card hExt_card
    _ = (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) := by ring

private lemma pred_toricBox_of_local_expansion_zero {L r ρ n d : ℕ}
    {gens : Finset (PauliVec n)} {pos : Fin n → (Fin 0 → Fin L)}
    (hcap : ∀ x : Fin 0 → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    {P : Finset (Fin n) → Prop} (hEmpty : P ∅)
    (hExpand : ∀ M S : Finset (Fin n), P M →
      ((S ∪ (gens.filter fun g => ¬ Disjoint (pauliSupp g) M).biUnion pauliSupp) \ M).card < d →
      P (M ∪ S))
    (o : Fin 0 → Fin L) (ℓ : ℕ)
    (hsize : ρ * (2 * 0 * r + 1) * (ℓ + 2 * r) ^ (0 - 1) < d) :
    P (Finset.univ.filter fun q => pos q ∈ toricBox o ℓ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun q => pos q ∈ toricBox o ℓ
  have hScard : S.card < d :=
    calc S.card ≤ ρ * (toricBox o ℓ).card := card_filter_pos_mem_le pos hcap _
      _ ≤ ρ * (Finset.univ : Finset (Fin 0 → Fin L)).card :=
          Nat.mul_le_mul_left ρ (Finset.card_le_univ _)
      _ < d := by simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Nat.mul_zero, zero_mul, zero_add, Nat.zero_sub, pow_zero, mul_one] using hsize
  simpa only [Finset.empty_union] using hExpand ∅ S hEmpty (by simpa using hScard)

/-- Generic slice-by-slice hypercube expansion on `(ℤ/Lℤ)^D`: any region predicate `P` holding on
`∅` and preserved under adding `S` whenever `(S \ M) ∪ extBoundary(gens, M)` has cardinality `< d`
holds on the qubits inside every shifted hypercube `toricBox o ℓ` satisfying
`ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d`. -/
theorem pred_toricBox_of_local_expansion {D L r ρ n d : ℕ}
    {gens : Finset (PauliVec n)} {pos : Fin n → (Fin D → Fin L)}
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (hloc : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g, toricLinfDist (pos u) (pos v) ≤ r)
    {P : Finset (Fin n) → Prop} (hEmpty : P ∅)
    (hExpand : ∀ M S : Finset (Fin n), P M →
      ((S ∪ (gens.filter fun g => ¬ Disjoint (pauliSupp g) M).biUnion pauliSupp) \ M).card < d →
      P (M ∪ S))
    (o : Fin D → Fin L) (ℓ : ℕ)
    (hsize : ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d) :
    P (Finset.univ.filter fun q => pos q ∈ toricBox o ℓ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · exact pred_toricBox_of_local_expansion_zero hcap hEmpty hExpand o ℓ hsize
  let pos' : Fin n → (Fin D → Fin L) := fun q i => toricUnshift (o i) (pos q i)
  have hsh (q : Fin n) : (fun i => toricShift (o i) (pos' q i)) = pos q :=
    funext fun i => toricShift_toricUnshift (o i) (pos q i)
  have hcap' (x : Fin D → Fin L) : (Finset.univ.filter fun q => pos' q = x).card ≤ ρ :=
    (Finset.card_le_card (t := Finset.univ.filter fun q => pos q = fun i => toricShift (o i) (x i))
      fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hsh q, (Finset.mem_filter.mp hq).2]⟩).trans (hcap _)
  have hloc' : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
      toricLinfDist (pos' u) (pos' v) ≤ r := fun g hg u hu v hv => by
    rw [← toricLinfDist_shift o (pos' u) (pos' v), hsh u, hsh v]
    exact hloc g hg u hu v hv
  let qIn (S : Finset (Fin D → Fin L)) : Finset (Fin n) := Finset.univ.filter fun q => pos' q ∈ S
  let i0 : Fin D := ⟨0, hDpos⟩
  let sliceBox (t : ℕ) : Finset (Fin D → Fin L) :=
    Finset.univ.filter fun x => (x i0).val < t ∧ ∀ i : Fin D, i ≠ i0 → (x i).val < ℓ
  have hind : ∀ t ≤ ℓ, P (qIn (sliceBox t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      rwa [show qIn (sliceBox 0) = ∅ by ext q; simp [qIn, sliceBox]]
    | succ t ih =>
      intro ht
      let St : Finset (Fin D → Fin L) :=
        Finset.univ.filter fun x => (x i0).val = t ∧ ∀ i : Fin D, i ≠ i0 → (x i).val < ℓ
      rw [show qIn (sliceBox (t + 1)) = qIn (sliceBox t) ∪ qIn St by
        ext q
        simp only [qIn, sliceBox, St, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.lt_succ_iff_lt_or_eq, or_and_right]]
      refine hExpand (qIn (sliceBox t)) (qIn St) (ih (by omega)) ?_
      let extBdSites : Finset (Fin D → Fin L) :=
        Finset.univ.filter fun y => y ∉ sliceBox t ∧ ∃ x ∈ sliceBox t, toricLinfDist x y ≤ r
      have hsub_q :
          (qIn St ∪ (gens.filter fun g => ¬ Disjoint (pauliSupp g) (qIn (sliceBox t))).biUnion
            pauliSupp) \ qIn (sliceBox t) ⊆ qIn (St ∪ extBdSites) := fun q hq => by
        simp only [qIn, extBdSites, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hq ⊢
        rcases hq with ⟨hSt | ⟨g, ⟨hgG, u, hug, huM⟩, hqg⟩, hnotM⟩
        · exact Or.inl hSt
        · exact Or.inr ⟨hnotM, pos' u, huM, hloc' g hgG u hug q hqg⟩
      calc _ ≤ (qIn (St ∪ extBdSites)).card := Finset.card_le_card hsub_q
        _ ≤ ρ * (St ∪ extBdSites).card := card_filter_pos_mem_le pos' hcap' _
        _ ≤ ρ * ((2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1)) :=
            Nat.mul_le_mul_left ρ (card_sliceBox_step_sites_le (r := r) i0 (by omega))
        _ < d := by rwa [← mul_assoc]
  convert hind ℓ le_rfl using 1
  ext q
  simp only [qIn, sliceBox, toricBox, pos', toricUnshift, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun hall => ⟨hall i0, fun i _ => hall i⟩,
    fun ⟨h0, hr⟩ i => if hi : i = i0 then hi ▸ h0 else hr i hi⟩

/-- **Hypercube Correctability Lemma** (stabilizer-code hypercube-correctability step derived by
iterating `isCorrectable_union_of_boundary_lt`, supporting [BravyiPoulinTerhal2010]):
any shifted hypercube `toricBox o ℓ` of side length `ℓ` on `(ℤ/Lℤ)^D` is correctable whenever
`ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d`. -/
theorem isCorrectable_toricBox {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n) (hD : C.code.HasDistance d)
    (o : Fin D → Fin L) (ℓ : ℕ)
    (hsize : ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d) :
    C.code.IsCorrectable (C.qubitsIn (toricBox o ℓ)) :=
  pred_toricBox_of_local_expansion C.site_cap C.local_gens C.code.isCorrectable_empty
    (fun _ _ hM hbd => C.code.isCorrectable_union_of_boundary_lt C.span_gens hD hM hbd)
    o ℓ hsize

/-! ### 6. Bravyi–Poulin–Terhal (2010) rate–distance tradeoff -/

/-- Explicit polynomial constant for the Bravyi–Poulin–Terhal (2010) rate–distance tradeoff:
`bptConst D r ρ = (ρ * (2 * D * r + 1)) ^ 2 * (192 * D * (D - 1) * (r + 1) ^ 2) ^ (D - 1)`. -/
@[expose] def bptConst (D r ρ : ℕ) : ℕ :=
  (ρ * (2 * D * r + 1)) ^ 2 * (192 * D * (D - 1) * (r + 1) ^ 2) ^ (D - 1)

/-- Start coordinate of 1D cell `u` in a `P`-scale torus partition. -/
@[expose] def toricCellStart (P u : ℕ) : ℕ := u * P

/-- Exclusive end coordinate of 1D cell `u` in an `m`-cell `P`-scale partition of `Fin L`. -/
@[expose] def toricCellEnd (L P m u : ℕ) : ℕ :=
  if u + 1 < m then (u + 1) * P else L

private lemma toricCell_bounds {L P m u : ℕ} (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P)
    (hu : u < m) :
    toricCellStart P u + P ≤ toricCellEnd L P m u ∧
    toricCellEnd L P m u ≤ toricCellStart P u + 2 * P - 1 ∧
    toricCellEnd L P m u ≤ L := by
  subst hm
  have hL1 : L / P * P ≤ L := Nat.div_mul_le_self L P
  have hL2 : L < L / P * P + P := Nat.lt_div_mul_add (by omega)
  simp only [toricCellStart, toricCellEnd]
  split_ifs with h
  · have h1 : (u + 1) * P ≤ L / P * P := Nat.mul_le_mul_right P (by omega)
    rw [add_mul, one_mul] at h1 ⊢
    omega
  · rw [show u = L / P - 1 by omega]
    have hsub : (L / P - 1) * P = L / P * P - P := by rw [Nat.sub_mul, one_mul]
    have : P ≤ L / P * P := Nat.le_mul_of_pos_left P (Nat.div_pos hPL hPpos)
    omega

private lemma toricCellEnd_le_start {L P m u₁ u₂ : ℕ} (hlt : u₁ < u₂) (hu₂ : u₂ < m) :
    toricCellEnd L P m u₁ ≤ toricCellStart P u₂ := by
  simp only [toricCellEnd, toricCellStart, ite_eq_left (by omega : u₁ + 1 < m)]
  exact Nat.mul_le_mul_right P (by omega)

private lemma toricCell_cover {L P m : ℕ} (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P)
    (a : Fin L) :
    ∃ u : Fin m, toricCellStart P u.val ≤ a.val ∧ a.val < toricCellEnd L P m u.val := by
  have hm_pos : 1 ≤ m := hm ▸ Nat.div_pos hPL hPpos
  by_cases hlt : a.val / P < m
  · refine ⟨⟨a.val / P, hlt⟩, Nat.div_mul_le_self a.val P, ?_⟩
    simp only [toricCellEnd]
    split_ifs
    · rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add (by omega)
    · exact a.isLt
  · refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · exact (Nat.mul_le_mul_right P (by omega : m - 1 ≤ a.val / P)).trans
        (Nat.div_mul_le_self a.val P)
    · simp only [toricCellEnd, ite_eq_right (by omega : ¬ (m - 1) + 1 < m), a.isLt]

private lemma toricCore1D_sep {L P m r : ℕ} (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P)
    {u₁ u₂ : Fin m} (hne : u₁ ≠ u₂) {a b : Fin L}
    (ha : toricCellStart P u₁.val ≤ a.val ∧ a.val < toricCellEnd L P m u₁.val - (r + 1))
    (hb : toricCellStart P u₂.val ≤ b.val ∧ b.val < toricCellEnd L P m u₂.val - (r + 1)) :
    r < toricCoordDist L a b := by
  wlog hlt : u₁.val < u₂.val generalizing u₁ u₂ a b
  · rw [toricCoordDist_comm]
    exact this hne.symm hb ha (by omega)
  have h12 := toricCellEnd_le_start (L := L) (P := P) hlt u₂.isLt
  have hc2 := toricCell_bounds hm hPL hPpos u₂.isLt
  exact lt_toricCoordDist_of_le (by omega) (by omega) (by omega)

private lemma exists_max_scale_of_pow_lt {M d P0 e : ℕ} (hM : 0 < M) (he : 1 ≤ e)
    (h0 : M * (4 * P0) ^ e < d) :
    ∃ P : ℕ, P0 ≤ P ∧ M * (4 * P) ^ e < d ∧ d ≤ M * (4 * (P + 1)) ^ e := by
  have hex : ∃ j, d ≤ M * (4 * (P0 + j)) ^ e := ⟨d,
    le_trans (by omega : d ≤ 4 * (P0 + d))
      ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hM))⟩
  have hspec := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h => by
    rw [h, add_zero] at hspec
    omega
  have hprev := Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
  exact ⟨P0 + (Nat.find hex - 1), by omega, by omega,
    by rwa [show P0 + (Nat.find hex - 1) + 1 = P0 + Nat.find hex by omega]⟩

/-- Taking `m`-th roots converts a polynomial `ℕ` tradeoff `k ^ m * d ^ e ≤ M ^ e * C ^ m * n ^ m`
into the real-exponent bound `k * d ^ (e / m) ≤ M ^ (e / m) * C * n`. -/
theorem real_tradeoff_of_nat_pow {k d M C n m e : ℕ} (hm : 0 < m)
    (h : k ^ m * d ^ e ≤ M ^ e * C ^ m * n ^ m) :
    (k : ℝ) * (d : ℝ) ^ ((e : ℝ) / (m : ℝ)) ≤
      (M : ℝ) ^ ((e : ℝ) / (m : ℝ)) * (C : ℝ) * (n : ℝ) := by
  have hreal : ((k : ℝ) ^ m) * ((d : ℝ) ^ e) ≤ ((M : ℝ) ^ e) * ((C : ℝ) ^ m) * ((n : ℝ) ^ m) := by
    exact_mod_cast h
  have hpow (x a : ℕ) : ((x : ℝ) ^ a) ^ (1 / (m : ℝ)) = (x : ℝ) ^ ((a : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
  have hrpow := Real.rpow_le_rpow (by positivity) hreal (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at hrpow
  simpa only [hpow, div_self (Nat.cast_ne_zero (R := ℝ).mpr hm.ne'), Real.rpow_one] using hrpow

/-- 1D wall of width `w` at the right edge of cell `u` in an `m`-cell `P`-scale torus partition. -/
@[expose] def toricWall1D (L P m w : ℕ) (u : Fin m) : Finset (Fin L) :=
  Finset.univ.filter fun a =>
    toricCellEnd L P m u.val - w ≤ a.val ∧ a.val < toricCellEnd L P m u.val

/-- Membership in `toricWall1D`. -/
@[simp]
theorem mem_toricWall1D {L P m w : ℕ} {u : Fin m} {a : Fin L} :
    a ∈ toricWall1D L P m w u ↔
      toricCellEnd L P m u.val - w ≤ a.val ∧ a.val < toricCellEnd L P m u.val := by
  simp [toricWall1D]

/-- 1D core domain of width `P - w` in cell `u`. -/
@[expose] def toricCore1D (L P m w : ℕ) (u : Fin m) : Finset (Fin L) :=
  Finset.univ.filter fun a =>
    toricCellStart P u.val ≤ a.val ∧ a.val < toricCellEnd L P m u.val - w

/-- Membership in `toricCore1D`. -/
@[simp]
theorem mem_toricCore1D {L P m w : ℕ} {u : Fin m} {a : Fin L} :
    a ∈ toricCore1D L P m w u ↔
      toricCellStart P u.val ≤ a.val ∧ a.val < toricCellEnd L P m u.val - w := by
  simp [toricCore1D]

/-- `D`-dimensional core hypercube indexed by cell tuple `u : Fin D → Fin m`. -/
@[expose] def toricCellA (D L P m w : ℕ) (u : Fin D → Fin m) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun x => ∀ i : Fin D, x i ∈ toricCore1D L P m w (u i)

/-- Membership in `toricCellA`. -/
@[simp]
theorem mem_toricCellA {D L P m w : ℕ} {u : Fin D → Fin m} {x : Fin D → Fin L} :
    x ∈ toricCellA D L P m w u ↔ ∀ i : Fin D, x i ∈ toricCore1D L P m w (u i) := by
  simp [toricCellA]

private lemma subset_toricBox_two_mul_of_cell {D L P m : ℕ} (hm : m = L / P) (hPL : P ≤ L)
    (hPpos : 1 ≤ P) (u : Fin D → Fin m) {S : Finset (Fin D → Fin L)}
    (hS : ∀ x ∈ S, ∀ i : Fin D,
      toricCellStart P (u i).val ≤ (x i).val ∧ (x i).val < toricCellEnd L P m (u i).val) :
    ∃ o : Fin D → Fin L, S ⊆ toricBox o (2 * P) := by
  refine ⟨fun i => ⟨toricCellStart P (u i).val,
    by have := toricCell_bounds hm hPL hPpos (u i).isLt; omega⟩,
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩⟩
  have hxi := hS x hx i
  have hc := toricCell_bounds hm hPL hPpos (u i).isLt
  rw [show (x i).val + L - toricCellStart P (u i).val =
      ((x i).val - toricCellStart P (u i).val) + L by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma toricCellA_sub_toricBox {D L P m w : ℕ} (hm : m = L / P) (hPL : P ≤ L)
    (hPpos : 1 ≤ P) (u : Fin D → Fin m) :
    ∃ o : Fin D → Fin L, toricCellA D L P m w u ⊆ toricBox o (2 * P) :=
  subset_toricBox_two_mul_of_cell hm hPL hPpos u fun x hx i => by
    have := mem_toricCore1D.mp (mem_toricCellA.mp hx i)
    omega

private lemma toricCellA_sep {D L P m r : ℕ} (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P)
    {u₁ u₂ : Fin D → Fin m} (hne : u₁ ≠ u₂)
    {x y : Fin D → Fin L} (hx : x ∈ toricCellA D L P m (r + 1) u₁)
    (hy : y ∈ toricCellA D L P m (r + 1) u₂) : r < toricLinfDist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact lt_toricLinfDist_of_coord i <| toricCore1D_sep hm hPL hPpos hi
    (mem_toricCore1D.mp (mem_toricCellA.mp hx i)) (mem_toricCore1D.mp (mem_toricCellA.mp hy i))

/-- Total cardinality of all `m` 1D cell walls is at most `m * w`. -/
theorem card_toricWallAll_le {L P m w : ℕ} :
    (Finset.univ.biUnion (toricWall1D L P m w)).card ≤ m * w := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul Finset.univ (toricWall1D L P m w) w fun u _ =>
      card_interval_fin_le_of (by omega)

/-- Any site outside the union of core cells `toricCellA` lies in some coordinate's 1D wall. -/
theorem exists_toricWall1D_of_notMem_cellA {D L P m w : ℕ} (hm : m = L / P) (hPL : P ≤ L)
    (hPpos : 1 ≤ P) {x : Fin D → Fin L}
    (hx : x ∉ Finset.univ.biUnion (toricCellA D L P m w)) :
    ∃ (i : Fin D) (u : Fin m), x i ∈ toricWall1D L P m w u := by
  choose u hu1 hu2 using fun i => toricCell_cover hm hPL hPpos (x i)
  by_contra hall
  push Not at hall
  refine hx (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, mem_toricCellA.mpr fun i => ?_⟩)
  have hnw := mem_toricWall1D.not.mp (hall i (u i))
  exact mem_toricCore1D.mpr ⟨hu1 i, by have := hu2 i; omega⟩

/-- Torus shift-averaging inequality: if every cyclic translation of `pos` places at least `k`
qubits inside `R`, then `L ^ D * k ≤ n * R.card`. -/
theorem toric_shift_average_le {D L n k : ℕ} (pos : Fin n → (Fin D → Fin L))
    (R : Finset (Fin D → Fin L))
    (hshift : ∀ o : Fin D → Fin L,
      k ≤ (Finset.univ.filter fun q : Fin n =>
        (fun i => toricShift (o i) (pos q i)) ∈ R).card) :
    L ^ D * k ≤ n * R.card := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, sum_card_filter_toricShift_eq] using
    Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hshift o

private lemma pred_biUnion_qubitsIn_of_sub_toricBox {D L r n ℓ : ℕ} {ι : Type*} [Fintype ι]
    {gens : Finset (PauliVec n)} {pos : Fin n → (Fin D → Fin L)}
    (hloc : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g, toricLinfDist (pos u) (pos v) ≤ r)
    {P : Finset (Fin n) → Prop}
    (hMono : ∀ {A B}, A ⊆ B → P B → P A)
    (hBiUnion : ∀ (s : Finset ι) (f : ι → Finset (Fin n)),
      (∀ i ∈ s, P (f i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsDecoupled gens (f i) (f j)) → P (s.biUnion f))
    (hBox : ∀ o : Fin D → Fin L, P (Finset.univ.filter fun q => pos q ∈ toricBox o ℓ))
    (cell : ι → Finset (Fin D → Fin L))
    (hSubBox : ∀ i : ι, ∃ o : Fin D → Fin L, cell i ⊆ toricBox o ℓ)
    (hSep : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ∀ x ∈ cell i₁, ∀ y ∈ cell i₂, r < toricLinfDist x y) :
    P (Finset.univ.filter fun q => pos q ∈ Finset.univ.biUnion cell) := by
  rw [show (Finset.univ.filter fun q : Fin n => pos q ∈ Finset.univ.biUnion cell) =
      Finset.univ.biUnion fun i => Finset.univ.filter fun q => pos q ∈ cell i by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]]
  refine hBiUnion Finset.univ _ (fun i _ => ?_)
    (fun i₁ _ i₂ _ hne => isDecoupled_filter_pos_of_dist_gt hloc (hSep i₁ i₂ hne))
  obtain ⟨o', hsub⟩ := hSubBox i
  exact hMono (fun q hq => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hq).2⟩) (hBox o')

/-- Specialization of `pred_biUnion_qubitsIn_of_sub_toricBox` to the union of core hypercubes
`toricCellA D L P m (r + 1)`. -/
theorem pred_biUnion_toricCellA_of_toricBox {D L P m r n : ℕ} (hm : m = L / P) (hPL : P ≤ L)
    (hPpos : 1 ≤ P) {gens : Finset (PauliVec n)} {pos : Fin n → (Fin D → Fin L)}
    (hloc : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g, toricLinfDist (pos u) (pos v) ≤ r)
    {P_pred : Finset (Fin n) → Prop}
    (hMono : ∀ {A B}, A ⊆ B → P_pred B → P_pred A)
    (hBiUnion : ∀ (s : Finset (Fin D → Fin m)) (f : (Fin D → Fin m) → Finset (Fin n)),
      (∀ i ∈ s, P_pred (f i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsDecoupled gens (f i) (f j)) → P_pred (s.biUnion f))
    (hBox : ∀ o : Fin D → Fin L, P_pred (Finset.univ.filter fun q => pos q ∈ toricBox o (2 * P))) :
    P_pred (Finset.univ.filter fun q => pos q ∈ Finset.univ.biUnion (toricCellA D L P m (r + 1))) :=
  pred_biUnion_qubitsIn_of_sub_toricBox hloc hMono hBiUnion hBox
    (toricCellA D L P m (r + 1)) (toricCellA_sub_toricBox hm hPL hPpos)
    (fun _ _ hne _ hx _ hy => toricCellA_sep hm hPL hPpos hne hx hy)

private def toricInner1D (L P m w : ℕ) (u : Fin m) : Finset (Fin L) :=
  Finset.univ.filter fun a =>
    toricCellStart P u.val + w ≤ a.val ∧ a.val < toricCellEnd L P m u.val - 2 * w

private def toricCellB (D L P m w : ℕ) (p : Fin D × (Fin D → Fin m)) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun x =>
    x p.1 ∈ toricWall1D L P m w (p.2 p.1) ∧ ∀ i, i ≠ p.1 → x i ∈ toricInner1D L P m w (p.2 i)

private lemma bpt_wall_inner_sep {L P m r : ℕ} (hm : m = L / P) (hPL : P ≤ L)
    (hP_lo : 3 * (r + 1) ≤ P) :
    (∀ {u₁ u₂ : Fin m}, u₁ ≠ u₂ →
      ∀ a ∈ toricWall1D L P m (r + 1) u₁, ∀ b ∈ toricWall1D L P m (r + 1) u₂,
        r < toricCoordDist L a b) ∧
    (∀ {u₁ u₂ : Fin m}, u₁ ≠ u₂ →
      ∀ a ∈ toricInner1D L P m (r + 1) u₁, ∀ b ∈ toricInner1D L P m (r + 1) u₂,
        r < toricCoordDist L a b) ∧
    (∀ (u₁ u₂ : Fin m),
      ∀ a ∈ toricWall1D L P m (r + 1) u₁, ∀ b ∈ toricInner1D L P m (r + 1) u₂,
        r < toricCoordDist L a b) := by
  have hPpos : 1 ≤ P := by omega
  have hcell (u : Fin m) := toricCell_bounds hm hPL hPpos u.isLt
  refine ⟨?_, ?_, ?_⟩
  · intro u₁ u₂ hne a ha b hb
    wlog hlt : u₁.val < u₂.val generalizing u₁ u₂ a b
    · rw [toricCoordDist_comm]
      exact this hne.symm b hb a ha (by omega)
    obtain ⟨_, _⟩ := mem_toricWall1D.mp ha
    obtain ⟨_, _⟩ := mem_toricWall1D.mp hb
    have := toricCellEnd_le_start (L := L) (P := P) hlt u₂.isLt
    have := hcell u₁
    have := hcell u₂
    exact lt_toricCoordDist_of_le (by omega) (by omega) (by omega)
  · intro u₁ u₂ hne a ha b hb
    obtain ⟨_, _⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨_, _⟩ := (Finset.mem_filter.mp hb).2
    exact toricCore1D_sep hm hPL hPpos hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · intro u₁ u₂ a ha b hb
    obtain ⟨_, _⟩ := mem_toricWall1D.mp ha
    obtain ⟨_, _⟩ := (Finset.mem_filter.mp hb).2
    have := hcell u₁
    have := hcell u₂
    rcases lt_trichotomy u₁.val u₂.val with hlt | heq | hgt
    · have := toricCellEnd_le_start (L := L) (P := P) hlt u₂.isLt
      exact lt_toricCoordDist_of_le (by omega) (by omega) (by omega)
    · have : u₁ = u₂ := Fin.ext heq
      subst this
      rw [toricCoordDist_comm]
      exact lt_toricCoordDist_of_le (by omega) (by omega) (by omega)
    · have := toricCellEnd_le_start (L := L) (P := P) hgt u₁.isLt
      rw [toricCoordDist_comm]
      exact lt_toricCoordDist_of_le (by omega) (by omega) (by omega)

private lemma card_bpt_skeleton_le {D L P m w : ℕ} (hm : m = L / P) (hPL : P ≤ L)
    (hP_lo : 3 * w ≤ P) (hw : 1 ≤ w) :
    (Finset.univ.biUnion (toricCellA D L P m w) ∪
      Finset.univ.biUnion (toricCellB D L P m w))ᶜ.card ≤
      3 * D * (D - 1) * (m * w) ^ 2 * L ^ (D - 2) := by
  have hPpos : 1 ≤ P := by omega
  let wallAll : Finset (Fin L) := Finset.univ.biUnion (toricWall1D L P m w)
  let notInnerAll : Finset (Fin L) := (Finset.univ.biUnion (toricInner1D L P m w))ᶜ
  have hnotInner_card : notInnerAll.card ≤ 3 * m * w := by
    let L1 (u : Fin m) : Finset (Fin L) := Finset.univ.filter fun a =>
      toricCellStart P u.val ≤ a.val ∧ a.val < toricCellStart P u.val + w
    let L2 (u : Fin m) : Finset (Fin L) := Finset.univ.filter fun a =>
      toricCellEnd L P m u.val - 2 * w ≤ a.val ∧ a.val < toricCellEnd L P m u.val
    have hsub : notInnerAll ⊆ Finset.univ.biUnion fun u => L1 u ∪ L2 u := fun a ha => by
      obtain ⟨u, hu1, hu2⟩ := toricCell_cover hm hPL hPpos a
      simp only [notInnerAll, toricInner1D, Finset.mem_compl, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_filter, not_exists] at ha
      have := ha u
      simp only [L1, L2, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter]
      exact ⟨u, by omega⟩
    have h := (Finset.card_le_card hsub).trans <|
      Finset.card_biUnion_le_card_mul _ _ (3 * w) fun u _ =>
        (Finset.card_union_le (L1 u) (L2 u)).trans <|
          (Nat.add_le_add (card_interval_fin_le_of (k := w) (by omega))
            (card_interval_fin_le_of (k := 2 * w) (by omega))).trans (by omega)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  have hC_sub : (Finset.univ.biUnion (toricCellA D L P m w) ∪
      Finset.univ.biUnion (toricCellB D L P m w))ᶜ ⊆
      (Finset.univ : Finset (Fin D)).offDiag.biUnion fun p =>
        Finset.univ.filter fun x : Fin D → Fin L =>
          x p.1 ∈ wallAll ∧ x p.2 ∈ notInnerAll := fun x hx => by
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx
    obtain ⟨i, ui, hiw⟩ := exists_toricWall1D_of_notMem_cellA hm hPL hPpos hx.1
    obtain ⟨j, hji, hjn⟩ : ∃ j : Fin D, j ≠ i ∧ x j ∈ notInnerAll := by
      by_contra hall
      push Not at hall
      simp only [notInnerAll, Finset.mem_compl, not_not, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hall
      choose v hv using hall
      refine hx.2 (Finset.mem_biUnion.mpr ⟨(i, fun j => if hj : j = i then ui else v j hj),
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j hj => ?_⟩⟩)
      · simpa only [↓reduceDIte] using hiw
      · simpa only [dite_eq_right hj] using hv j hj
    exact Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hji.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨ui, Finset.mem_univ _, hiw⟩, hjn⟩⟩
  have h := (Finset.card_le_card hC_sub).trans <|
    Finset.card_biUnion_le_card_mul _ _ _ fun p hp =>
      (card_filter_two_coords_le (Finset.mem_offDiag.mp hp).2.2 wallAll notInnerAll).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul card_toricWallAll_le hnotInner_card))
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    show D * D - D = D * (D - 1) by rw [Nat.mul_sub_left_distrib, mul_one]] at h
  exact h.trans_eq (by ring)

private lemma LocalStabilizerCode.isCorrectable_toricCellA_biUnion {D L r ρ n d P m : ℕ}
    (C : LocalStabilizerCode D L r ρ n) (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P)
    (hD : C.code.HasDistance d)
    (hbox : ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d) :
    C.code.IsCorrectable (C.qubitsIn (Finset.univ.biUnion (toricCellA D L P m (r + 1)))) :=
  pred_biUnion_toricCellA_of_toricBox hm hPL hPpos C.local_gens C.code.isCorrectable_mono
    (C.code.isCorrectable_biUnion_of_pairwise_decoupled C.span_gens)
    (fun o' => isCorrectable_toricBox C hD o' (2 * P) hbox)

private lemma bpt_fixed_scale_bound {D L r ρ n d P : ℕ}
    (C : LocalStabilizerCode D L r ρ n)
    (hD2 : 2 ≤ D) (hD : C.code.HasDistance d)
    (hP_lo : 3 * (r + 1) ≤ P) (hP_hi : P ≤ L)
    (hbox : ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d) :
    C.code.logicalDim * P ^ 2 ≤ 3 * D * (D - 1) * (r + 1) ^ 2 * n := by
  set w : ℕ := r + 1
  have hPpos : 1 ≤ P := by omega
  set m : ℕ := L / P
  let A_sites := Finset.univ.biUnion (toricCellA D L P m w)
  let B_sites := Finset.univ.biUnion (toricCellB D L P m w)
  rcases bpt_wall_inner_sep (m := m) rfl hP_hi hP_lo with ⟨hwall_sep, hinner_sep, hwall_inner_sep⟩
  have hcellB_sub_box (p : Fin D × (Fin D → Fin m)) :
      ∃ o, toricCellB D L P m w p ⊆ toricBox o (2 * P) :=
    subset_toricBox_two_mul_of_cell (m := m) rfl hP_hi hPpos p.2 fun x hx i => by
      obtain ⟨hw, hin⟩ := (Finset.mem_filter.mp hx).2
      have := toricCell_bounds (m := m) rfl hP_hi hPpos (p.2 i).isLt
      by_cases hi : i = p.1
      · subst hi
        obtain ⟨_, _⟩ := mem_toricWall1D.mp hw
        omega
      · obtain ⟨_, _⟩ := (Finset.mem_filter.mp (hin i hi)).2
        omega
  have hcellB_sep (p₁ p₂ : Fin D × (Fin D → Fin m)) (hne : p₁ ≠ p₂)
      (x : Fin D → Fin L) (hx : x ∈ toricCellB D L P m w p₁)
      (y : Fin D → Fin L) (hy : y ∈ toricCellB D L P m w p₂) :
      r < toricLinfDist x y := by
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
    by_cases hk : p₁.1 = p₂.1
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h => hne (Prod.ext hk h)
      refine lt_toricLinfDist_of_coord i ?_
      by_cases hik : i = p₁.1
      · subst hik
        exact hwall_sep hi _ hx1 _ (hk ▸ hy1)
      · exact hinner_sep hi _ (hx2 i hik) _ (hy2 i (hk ▸ hik))
    · exact lt_toricLinfDist_of_coord p₁.1 (hwall_inner_sep _ _ _ hx1 _ (hy2 p₁.1 hk))
  have havg : L ^ D * C.code.logicalDim ≤ n * (A_sites ∪ B_sites)ᶜ.card :=
    toric_shift_average_le C.pos _ fun o => by
      let Co := C.translate o
      refine Co.code.logicalDim_le_card_of_correctable_pair
        (Co.isCorrectable_toricCellA_biUnion rfl hP_hi hPpos hD hbox)
        (pred_biUnion_qubitsIn_of_sub_toricBox Co.local_gens Co.code.isCorrectable_mono
          (Co.code.isCorrectable_biUnion_of_pairwise_decoupled Co.span_gens)
          (fun o' => isCorrectable_toricBox Co hD o' (2 * P) hbox)
          (toricCellB D L P m w) hcellB_sub_box hcellB_sep) fun q => ?_
      simp only [LocalStabilizerCode.mem_qubitsIn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, Finset.mem_union, A_sites, B_sites, m, w]
      dsimp only [Co, LocalStabilizerCode.translate]
      tauto
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < L) D)
  calc L ^ D * (C.code.logicalDim * P ^ 2)
      = L ^ D * C.code.logicalDim * P ^ 2 := by ring
    _ ≤ n * (A_sites ∪ B_sites)ᶜ.card * P ^ 2 := Nat.mul_le_mul_right _ havg
    _ ≤ n * (3 * D * (D - 1) * (m * w) ^ 2 * L ^ (D - 2)) * P ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n
          (card_bpt_skeleton_le rfl hP_hi hP_lo (by omega)))
    _ = n * (3 * D * (D - 1) * w ^ 2 * ((m * P) ^ 2 * L ^ (D - 2))) := by ring
    _ ≤ n * (3 * D * (D - 1) * w ^ 2 * (L ^ 2 * L ^ (D - 2))) := by
        have := Nat.div_mul_le_self L P
        gcongr
    _ = L ^ D * (3 * D * (D - 1) * w ^ 2 * n) := by
        rw [← pow_add, show 2 + (D - 2) = D by omega]
        ring

/-- Generic scale-optimization engine converting a Bravyi–Terhal bound and a fixed-scale tradeoff
`k * P ^ e ≤ cFix * n` into the polynomial `ℕ` rate–distance tradeoff
`k ^ (D - 1) * d ^ e ≤ M ^ e * (8 ^ e * cFix) ^ (D - 1) * n ^ (D - 1)` (shared by stabilizer and
subsystem tradeoffs). -/
theorem tradeoff_nat_of_fixed_scale {D L r ρ n k d e c0 cFix : ℕ}
    (hD2 : 2 ≤ D) (hc0 : 1 ≤ c0) (hkn : k ≤ n)
    (hBT : 0 < k → d ≤ ρ * (2 * D * r + 1) * (4 * L) ^ (D - 1))
    (hsmall_c : (4 * c0 * (r + 1)) ^ e ≤ 8 ^ e * cFix)
    (hfix : ∀ P : ℕ, c0 * (r + 1) ≤ P → P ≤ L →
      ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d → k * P ^ e ≤ cFix * n) :
    k ^ (D - 1) * d ^ e ≤
      (ρ * (2 * D * r + 1)) ^ e * (8 ^ e * cFix) ^ (D - 1) * n ^ (D - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.sub_ne_zero_of_lt hD2]
  set w : ℕ := r + 1
  set M : ℕ := ρ * (2 * D * r + 1)
  have hpow_e {a : ℕ} (h : d ≤ M * a ^ (D - 1)) : d ^ e ≤ M ^ e * (a ^ e) ^ (D - 1) := by
    calc d ^ e ≤ (M * a ^ (D - 1)) ^ e := Nat.pow_le_pow_left h e
      _ = M ^ e * (a ^ e) ^ (D - 1) := by rw [mul_pow, ← pow_mul, mul_comm (D - 1) e, pow_mul]
  by_cases hsmall : d ≤ M * (4 * c0 * w) ^ (D - 1)
  · calc k ^ (D - 1) * d ^ e
        ≤ n ^ (D - 1) * (M ^ e * (8 ^ e * cFix) ^ (D - 1)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hkn _)
              ((hpow_e hsmall).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall_c _)))
      _ = M ^ e * (8 ^ e * cFix) ^ (D - 1) * n ^ (D - 1) := by ring
  push Not at hsmall
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    have := hBT hk
    rw [h0, zero_mul] at this
    omega
  obtain ⟨P, hP_lo, hP_lt, hP_ge⟩ := exists_max_scale_of_pow_lt (P0 := c0 * w) hM_pos
    (by omega : 1 ≤ D - 1) (by simpa only [mul_assoc] using hsmall)
  have hP_le_L : P ≤ L := le_of_not_gt fun hgt => by
    have := (hBT hk).trans (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_left (by omega : 4 * L ≤ 4 * P) _))
    omega
  have hbox : M * (2 * P + 2 * r) ^ (D - 1) < d :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.pow_le_pow_left
      (by have := (Nat.le_mul_of_pos_left w hc0).trans hP_lo; omega) _)) hP_lt
  have hd_le : d ≤ M * (8 * P) ^ (D - 1) := hP_ge.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left
    (by have := (Nat.mul_pos hc0 (by omega : 0 < w)).trans_le hP_lo; omega) _))
  calc k ^ (D - 1) * d ^ e
      ≤ k ^ (D - 1) * (M ^ e * (8 ^ e) ^ (D - 1) * (P ^ e) ^ (D - 1)) :=
          Nat.mul_le_mul_left _ (by
            simpa only [mul_pow 8 P, mul_pow (8 ^ e) (P ^ e), mul_assoc] using hpow_e hd_le)
    _ = M ^ e * (8 ^ e) ^ (D - 1) * (k * P ^ e) ^ (D - 1) := by rw [mul_pow]; ring
    _ ≤ M ^ e * (8 ^ e) ^ (D - 1) * (cFix * n) ^ (D - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hfix P hP_lo hP_le_L hbox) _)
    _ = M ^ e * (8 ^ e * cFix) ^ (D - 1) * n ^ (D - 1) := by
        rw [mul_pow cFix n, ← mul_assoc, mul_assoc (M ^ e), ← mul_pow (8 ^ e) cFix]

/-- **Bravyi–Poulin–Terhal (2010) Rate–Distance Tradeoff (polynomial `ℕ` form)**
([BravyiPoulinTerhal2010], `D`-dimensional generalization of the main 2D theorem):
for every `D ≥ 2`, every `D`-dimensional `r`-local Pauli stabilizer code on `(ℤ/Lℤ)^D` (or
`[0, L)^D`) with at most `ρ` qubits per site and distance `d` satisfies
`k ^ (D - 1) * d ^ 2 ≤ bptConst D r ρ * n ^ (D - 1)`. -/
theorem bpt_rate_distance_tradeoff_nat {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    C.code.logicalDim ^ (D - 1) * d ^ 2 ≤ bptConst D r ρ * n ^ (D - 1) := by
  have h := tradeoff_nat_of_fixed_scale (e := 2) (c0 := 3) (cFix := 3 * D * (D - 1) * (r + 1) ^ 2)
    hD2 (by omega) C.code.logicalDim_le
    (fun hk =>
      calc d ≤ 2 * ρ * (r + 1) * L ^ (D - 1) := bravyi_terhal_distance_bound C hk hD
        _ ≤ ρ * ((2 * D * r + 1) * 4 ^ (D - 1)) * L ^ (D - 1) := by
            have h4 : 4 ≤ 4 ^ (D - 1) :=
              (pow_one 4).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
            have hDr : 2 * r ≤ D * r := Nat.mul_le_mul_right r hD2
            have h1 : 2 * (r + 1) ≤ (2 * D * r + 1) * 4 := by
              rw [mul_assoc 2 D r]
              omega
            rw [show 2 * ρ * (r + 1) = ρ * (2 * (r + 1)) by ring]
            exact Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left ρ (h1.trans (Nat.mul_le_mul_left _ h4)))
        _ = ρ * (2 * D * r + 1) * (4 * L) ^ (D - 1) := by rw [mul_pow]; ring)
    (by
      have hDprod : 2 ≤ D * (D - 1) :=
        (mul_one 2).symm.trans_le (Nat.mul_le_mul hD2 (by omega))
      rw [show (4 * 3 * (r + 1)) ^ 2 = 144 * (r + 1) ^ 2 by ring,
        show 8 ^ 2 * (3 * D * (D - 1) * (r + 1) ^ 2) = 192 * (D * (D - 1)) * (r + 1) ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (by omega))
    (fun P hlo hhi hbox => bpt_fixed_scale_bound C hD2 hD hlo hhi hbox)
  simpa only [bptConst, show 8 ^ 2 * (3 * D * (D - 1) * (r + 1) ^ 2) =
    192 * D * (D - 1) * (r + 1) ^ 2 by ring] using h

/-- **Bravyi–Poulin–Terhal 2D tradeoff** ([BravyiPoulinTerhal2010], main theorem):
every 2D `r`-local Pauli stabilizer code on `n` qubits with at most `ρ` qubits per site satisfies
`k * d ^ 2 ≤ bptConst 2 r ρ * n`. -/
theorem bpt_rate_distance_tradeoff_2d {L r ρ n d : ℕ}
    (C : LocalStabilizerCode 2 L r ρ n) (hD : C.code.HasDistance d) :
    C.code.logicalDim * d ^ 2 ≤ bptConst 2 r ρ * n := by
  simpa only [Nat.reduceSub, pow_one] using bpt_rate_distance_tradeoff_nat C le_rfl hD

/-- **Bravyi–Poulin–Terhal (2010) Rate–Distance Tradeoff (real-exponent form)**
([BravyiPoulinTerhal2010], `D`-dimensional generalization of the main 2D theorem):
for every `D ≥ 2`, `k * d ^ (2 / (D - 1)) ≤ C(D, r, ρ) * n` with explicit constant
`(ρ * (2 * D * r + 1)) ^ (2 / (D - 1)) * (192 * D * (D - 1) * (r + 1) ^ 2)`. -/
theorem bpt_rate_distance_tradeoff {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    (C.code.logicalDim : ℝ) * (d : ℝ) ^ ((2 : ℝ) / ((D - 1 : ℕ) : ℝ)) ≤
      ((ρ * (2 * D * r + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / ((D - 1 : ℕ) : ℝ)) *
        ((192 * D * (D - 1) * (r + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ) := by
  simpa only [Nat.cast_ofNat] using
    real_tradeoff_of_nat_pow (e := 2) (by omega : 0 < D - 1)
      (by simpa only [bptConst] using bpt_rate_distance_tradeoff_nat C hD2 hD)

end Cslib.Quantum
