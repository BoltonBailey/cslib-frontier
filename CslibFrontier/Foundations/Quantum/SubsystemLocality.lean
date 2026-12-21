/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.SubsystemCode
public import CslibFrontier.Foundations.Quantum.GeometricLocality

/-!
# Geometric locality tradeoffs for Pauli subsystem codes

This module generalizes `CslibFrontier.Foundations.Quantum.GeometricLocality` from Pauli
stabilizer codes to arbitrary geometrically local Pauli **subsystem codes** embedded on the
`D`-dimensional periodic lattice `(ℤ/Lℤ)^D` (subsuming open boundary conditions `[0, L)^D`) with
at most `ρ` physical qubits per site and gauge generators of `ℓ_∞`-diameter at most `r`:

1. **Local subsystem codes (`LocalSubsystemCode`, `LocalSubsystemCode.ofOpenBoundary`,
   `LocalSubsystemCode.qubitsIn`, `LocalStabilizerCode.toLocalSubsystemCode`):**
   A `LocalSubsystemCode D L r ρ n` equips a `SubsystemCode n` with a finite `r`-local generating
   set of `code.gauge` and a lattice placement `pos : Fin n → (Fin D → Fin L)` of site capacity at
   most `ρ`. Every `LocalStabilizerCode` embeds canonically via `toLocalSubsystemCode`.
2. **Subsystem Bravyi–Terhal distance bound (`subsystem_bravyi_terhal_distance_bound`):**
   Iterating the subsystem local-cleaning Expansion Lemma slice-by-slice across one lattice axis
   proves `d ≤ ρ * (2 * r + 1) * L ^ (D - 1)` whenever `0 < k` (subsystem generalization of
   [BravyiTerhal2009, Theorem 1]; [Bravyi2011, Sections VI–VIII]). The constant `ρ * (2 * r + 1)`
   is smaller by `ρ` than the `2 * ρ * (r + 1)` of `bravyi_terhal_distance_bound` for stabilizer
   codes.
3. **Subsystem hypercube bare-correctability (`isBareCorrectable_toricBox`):**
   Instantiating `pred_toricBox_of_local_expansion` with `isBareCorrectable_union_of_boundary_lt`
   shows that every shifted hypercube `toricBox o ℓ` is bare-correctable whenever
   `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d` ([Bravyi2011, Sections VI–VIII]).
4. **Bravyi (2011) 2D subsystem tradeoff and `D`-dimensional generalization
   (`bravyiSubsystemConst`, `bravyi_subsystem_tradeoff_nat`, `bravyi_subsystem_tradeoff_2d`,
   `bravyi_subsystem_tradeoff`):**
   Taking a single region `A` of pairwise-decoupled bare-correctable hypercube cores whose
   complement `R = Aᶜ` consists of `D` coordinate walls of density `O(D (r + 1) / P)`, applying the
   bare-complement bound `k ≤ |R|` averaged over all `L^D` lattice shifts, and choosing the maximal
   bare-correctable scale `P` proves Bravyi's 2D main bound
   `k * d ≤ bravyiSubsystemConst 2 r ρ * n` ([Bravyi2011, Sections VI–VIII]) together with its
   `D`-dimensional generalization (`D ≥ 2`) in polynomial `ℕ` form
   `k ^ (D - 1) * d ≤ bravyiSubsystemConst D r ρ * n ^ (D - 1)` and real-exponent form
   `k * d ^ (1 / (D - 1)) ≤ C(D, r, ρ) * n`.

## Main definitions

* `Cslib.Quantum.LocalSubsystemCode`, `Cslib.Quantum.LocalSubsystemCode.ofOpenBoundary`,
  `Cslib.Quantum.LocalSubsystemCode.qubitsIn`: geometrically local Pauli subsystem codes on
  `(ℤ/Lℤ)^D` (and `[0, L)^D`).
* `Cslib.Quantum.LocalStabilizerCode.toLocalSubsystemCode`: canonical embedding of local stabilizer
  codes into local subsystem codes.
* `Cslib.Quantum.bravyiSubsystemConst`: explicit polynomial constant for the Bravyi (2011)
  subsystem rate–distance tradeoff.

## Main results

* `Cslib.Quantum.subsystem_bravyi_terhal_distance_bound`: subsystem Bravyi–Terhal
  `d ≤ ρ * (2 * r + 1) * L ^ (D - 1)` distance bound (subsystem generalization of
  [BravyiTerhal2009, Theorem 1]; [Bravyi2011, Sections VI–VIII]).
* `Cslib.Quantum.isBareCorrectable_toricBox`: subsystem hypercube bare-correctability
  ([Bravyi2011, Sections VI–VIII]).
* `Cslib.Quantum.bravyi_subsystem_tradeoff_2d`: Bravyi's 2D `k * d = O(n)` subsystem rate–distance
  tradeoff ([Bravyi2011, Sections VI–VIII]).
* `Cslib.Quantum.bravyi_subsystem_tradeoff_nat`, `Cslib.Quantum.bravyi_subsystem_tradeoff`:
  `D`-dimensional generalization (`D ≥ 2`) `k ^ (D - 1) * d = O(n ^ (D - 1))` /
  `k * d ^ (1 / (D - 1)) = O(n)` of [Bravyi2011, Sections VI–VIII].

## References

* [S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory
  based on stabilizer codes*][BravyiTerhal2009]
* [S. Bravyi, D. Poulin, and B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*][BravyiPoulinTerhal2010]
* [S. Bravyi, *Subsystem codes with spatially local generators*][Bravyi2011]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### 1. Geometrically local Pauli subsystem codes -/

/-- A `D`-dimensional geometrically local Pauli subsystem code on `n` physical qubits embedded on
the periodic lattice `(ℤ/Lℤ)^D` with at most `ρ` qubits per site and gauge generators of periodic
`ℓ_∞`-diameter at most `r` ([Bravyi2011, Section II]). -/
structure LocalSubsystemCode (D L r ρ n : ℕ) where
  /-- The underlying Pauli subsystem code on `n` qubits. -/
  code : SubsystemCode n
  /-- Finite generating set of `code.gauge`. -/
  gens : Finset (PauliVec n)
  /-- `gens` spans the gauge subspace `code.gauge`. -/
  span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.gauge
  /-- Lattice site assigned to each physical qubit. -/
  pos : Fin n → (Fin D → Fin L)
  /-- At most `ρ` qubits occupy any single lattice site. -/
  site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ
  /-- Every gauge generator in `gens` has periodic `ℓ_∞`-diameter at most `r`. -/
  local_gens : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
    toricLinfDist (pos u) (pos v) ≤ r

namespace LocalSubsystemCode

variable {D L r ρ n : ℕ}

/-- Every open-boundary `r`-local subsystem code on `[0, L)^D` is automatically a periodic
`LocalSubsystemCode` with the same parameters. -/
@[expose] def ofOpenBoundary (code : SubsystemCode n) (gens : Finset (PauliVec n))
    (span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.gauge)
    (pos : Fin n → (Fin D → Fin L))
    (site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (local_gens_open : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
      openLinfDist (pos u) (pos v) ≤ r) :
    LocalSubsystemCode D L r ρ n where
  code := code
  gens := gens
  span_gens := span_gens
  pos := pos
  site_cap := site_cap
  local_gens g hg u hu v hv :=
    (toricLinfDist_le_openLinfDist _ _).trans (local_gens_open g hg u hu v hv)

/-- The set of physical qubits whose lattice sites lie in `S ⊆ (Fin L)^D`. -/
@[expose] def qubitsIn (C : LocalSubsystemCode D L r ρ n) (S : Finset (Fin D → Fin L)) :
    Finset (Fin n) :=
  Finset.univ.filter fun q => C.pos q ∈ S

/-- Membership in `C.qubitsIn S`. -/
@[simp] theorem mem_qubitsIn (C : LocalSubsystemCode D L r ρ n) (S : Finset (Fin D → Fin L))
    (q : Fin n) : q ∈ C.qubitsIn S ↔ C.pos q ∈ S := by
  simp only [qubitsIn, Finset.mem_filter, Finset.mem_univ, true_and]

private def translate (C : LocalSubsystemCode D L r ρ n) (o : Fin D → Fin L) :
    LocalSubsystemCode D L r ρ n where
  code := C.code
  gens := C.gens
  span_gens := C.span_gens
  pos q i := toricShift (o i) (C.pos q i)
  site_cap x := site_cap_toricShift C.site_cap o x
  local_gens g hg u hu v hv := by
    rw [toricLinfDist_shift]
    exact C.local_gens g hg u hu v hv

end LocalSubsystemCode

/-- Every geometrically local Pauli stabilizer code embeds canonically into `LocalSubsystemCode`
with the same lattice placement, site capacity, and generator locality. -/
@[expose] def LocalStabilizerCode.toLocalSubsystemCode {D L r ρ n : ℕ}
    (C : LocalStabilizerCode D L r ρ n) : LocalSubsystemCode D L r ρ n where
  code := C.code.toSubsystemCode
  gens := C.gens
  span_gens := C.span_gens
  pos := C.pos
  site_cap := C.site_cap
  local_gens := C.local_gens

/-! ### 2. Subsystem Bravyi–Terhal `D`-dimensional distance bound -/

/-- **Subsystem Bravyi–Terhal Distance Bound** (subsystem generalization of
[BravyiTerhal2009, Theorem 1]; [Bravyi2011, Sections VI–VIII]):
every `D`-dimensional `r`-local Pauli subsystem code on `(ℤ/Lℤ)^D` (or `[0, L)^D`) with at most
`ρ` qubits per site, `k = logicalDim > 0`, and dressed distance `d` satisfies
`d ≤ ρ * (2 * r + 1) * L ^ (D - 1)`. -/
theorem subsystem_bravyi_terhal_distance_bound {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ ρ * (2 * r + 1) * L ^ (D - 1) := by
  by_cases hD0 : D = 0
  · subst hD0
    have h1 := (C.code.distance_le_n hk hD).trans (n_le_mul_pow_of_site_cap C.pos C.site_cap)
    simp only [Nat.zero_sub, pow_zero, mul_one] at h1 ⊢
    exact h1.trans (Nat.le_mul_of_pos_right ρ (Nat.succ_pos _))
  · by_contra hgt
    push Not at hgt
    let i0 : Fin D := ⟨0, by omega⟩
    let slabPrefix (t : ℕ) : Finset (Fin D → Fin L) := univ.filter fun x => (x i0).val < t
    have hind : ∀ t : ℕ, C.code.IsBareCorrectable (C.qubitsIn (slabPrefix t)) := fun t => by
      induction t with
      | zero =>
        rw [show C.qubitsIn (slabPrefix 0) = ∅ from
          Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by simp [slabPrefix] at hq]
        exact C.code.isBareCorrectable_empty
      | succ t ih =>
        let St : Finset (Fin D → Fin L) := univ.filter fun x => (x i0).val = t
        have hunion :
            C.qubitsIn (slabPrefix (t + 1)) = C.qubitsIn (slabPrefix t) ∪ C.qubitsIn St := by
          ext q
          simp only [LocalSubsystemCode.mem_qubitsIn, mem_union, slabPrefix, St, mem_filter,
            mem_univ, true_and]
          omega
        rw [hunion]
        refine C.code.isBareCorrectable_union_of_boundary_lt C.span_gens hD ih ?_
        let M := C.qubitsIn (slabPrefix t)
        let Gin := C.gens.filter fun g => ¬ Disjoint (pauliSupp g) M
        let A1 : Finset (Fin L) := univ.filter fun b => b.val = t
        let A2 : Finset (Fin L) := univ.filter fun b =>
          ¬ b.val < t ∧ ∃ a : Fin L, a.val < t ∧ toricCoordDist L a b ≤ r
        let bandSites : Finset (Fin D → Fin L) := univ.filter fun y => y i0 ∈ A1 ∪ A2
        have hsub_q : (C.qubitsIn St ∪ Gin.biUnion pauliSupp) \ M ⊆ C.qubitsIn bandSites := by
          intro q hq
          simp only [LocalSubsystemCode.mem_qubitsIn, mem_sdiff, mem_union, mem_biUnion,
            mem_filter, mem_univ, true_and, not_disjoint_iff, M, Gin, St, bandSites, slabPrefix,
            A1, A2] at hq ⊢
          rcases hq with ⟨hSt | ⟨g, ⟨hgG, u, hug, huM⟩, hqg⟩, hnotM⟩
          · exact Or.inl hSt
          · exact Or.inr ⟨hnotM, C.pos u i0, huM,
              (toricLinfDist_le_iff _ _ r).mp (C.local_gens g hgG u hug q hqg) i0⟩
        have hA1 : A1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
        have hA2 : A2.card ≤ 2 * r := card_toric_extBd_1d_le t r
        have hA : (A1 ∪ A2).card ≤ 2 * r + 1 := by linarith [Finset.card_union_le A1 A2]
        calc ((C.qubitsIn St ∪ Gin.biUnion pauliSupp) \ M).card
            ≤ (C.qubitsIn bandSites).card := Finset.card_le_card hsub_q
          _ ≤ ρ * bandSites.card := card_filter_pos_mem_le C.pos C.site_cap bandSites
          _ ≤ ρ * ((2 * r + 1) * L ^ (D - 1)) := Nat.mul_le_mul_left ρ
              ((card_filter_one_coord_le i0 (A1 ∪ A2)).trans (Nat.mul_le_mul_right _ hA))
          _ = ρ * (2 * r + 1) * L ^ (D - 1) := by ring
          _ < d := hgt
    have huniv : C.qubitsIn (slabPrefix L) = univ :=
      Finset.eq_univ_iff_forall.mpr fun q => by simp [slabPrefix]
    have hk0 := C.code.logicalDim_le_card_compl_of_isBareCorrectable (huniv ▸ hind L)
    rw [Finset.compl_univ, Finset.card_empty] at hk0
    omega

/-! ### 3. Subsystem hypercube bare-correctability -/

/-- **Subsystem Hypercube Bare-Correctability Lemma** ([Bravyi2011, Sections VI–VIII]; subsystem
analogue of the hypercube-correctability step in [BravyiPoulinTerhal2010]):
any shifted hypercube `toricBox o ℓ` of side length `ℓ` on `(ℤ/Lℤ)^D` is bare-correctable whenever
`ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d`. -/
theorem isBareCorrectable_toricBox {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n) (hD : C.code.HasDistance d)
    (o : Fin D → Fin L) (ℓ : ℕ)
    (hsize : ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d) :
    C.code.IsBareCorrectable (C.qubitsIn (toricBox o ℓ)) :=
  pred_toricBox_of_local_expansion C.site_cap C.local_gens C.code.isBareCorrectable_empty
    (fun _ _ hM hbd => C.code.isBareCorrectable_union_of_boundary_lt C.span_gens hD hM hbd)
    o ℓ hsize

/-! ### 4. Bravyi (2011) 2D subsystem tradeoff and `D`-dimensional generalization -/

/-- Explicit polynomial constant for the Bravyi (2011) 2D subsystem rate–distance tradeoff and its
`D`-dimensional generalization:
`bravyiSubsystemConst D r ρ = ρ * (2 * D * r + 1) * (8 * D * (r + 1)) ^ (D - 1)`. -/
@[expose] def bravyiSubsystemConst (D r ρ : ℕ) : ℕ :=
  ρ * (2 * D * r + 1) * (8 * D * (r + 1)) ^ (D - 1)

private lemma bravyi_subsystem_fixed_scale_bound {D L r ρ n d P : ℕ}
    (C : LocalSubsystemCode D L r ρ n)
    (hD2 : 2 ≤ D) (hD : C.code.HasDistance d)
    (hP_lo : 2 * (r + 1) ≤ P) (hP_hi : P ≤ L)
    (hbox : ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d) :
    C.code.logicalDim * P ≤ D * (r + 1) * n := by
  set w : ℕ := r + 1
  have hPpos : 1 ≤ P := by omega
  set m : ℕ := L / P
  let A_sites : Finset (Fin D → Fin L) := univ.biUnion (toricCellA D L P m w)
  let R_sites : Finset (Fin D → Fin L) := A_sitesᶜ
  have havg : L ^ D * C.code.logicalDim ≤ n * R_sites.card :=
    toric_shift_average_le C.pos R_sites fun o => by
      let Co := C.translate o
      change C.code.logicalDim ≤ (Co.qubitsIn R_sites).card
      have hA_corr : Co.code.IsBareCorrectable (Co.qubitsIn A_sites) :=
        pred_biUnion_toricCellA_of_toricBox rfl hP_hi hPpos Co.local_gens
          Co.code.isBareCorrectable_mono
          (Co.code.isBareCorrectable_biUnion_of_pairwise_decoupled Co.span_gens)
          (fun o' => isBareCorrectable_toricBox Co hD o' (2 * P) hbox)
      have hcompl : (Co.qubitsIn A_sites)ᶜ = Co.qubitsIn R_sites := by
        ext q; simp [R_sites]
      have hle := Co.code.logicalDim_le_card_compl_of_isBareCorrectable hA_corr
      rwa [hcompl] at hle
  let wallAll : Finset (Fin L) := univ.biUnion (toricWall1D L P m w)
  have hR_sub : R_sites ⊆ univ.biUnion fun i : Fin D => univ.filter fun x => x i ∈ wallAll :=
    fun x hx => by
      rcases exists_toricWall1D_of_notMem_cellA rfl hP_hi hPpos (mem_compl.mp hx) with ⟨i, u, hiw⟩
      exact mem_biUnion.mpr
        ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨u, mem_univ _, hiw⟩⟩⟩
  have hR_card : R_sites.card ≤ D * (m * w) * L ^ (D - 1) := by
    calc R_sites.card
        ≤ ∑ i : Fin D, (univ.filter fun x : Fin D → Fin L => x i ∈ wallAll).card :=
          (card_le_card hR_sub).trans card_biUnion_le
      _ ≤ ∑ _i : Fin D, (m * w * L ^ (D - 1)) :=
          sum_le_sum fun i _ => (card_filter_one_coord_le i wallAll).trans
            (Nat.mul_le_mul_right _ card_toricWallAll_le)
      _ = D * (m * w) * L ^ (D - 1) := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hLD : L * L ^ (D - 1) = L ^ D := by
    conv_rhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
  have hmul : L ^ D * (C.code.logicalDim * P) ≤ L ^ D * (D * w * n) := by
    calc L ^ D * (C.code.logicalDim * P)
        = L ^ D * C.code.logicalDim * P := by ring
      _ ≤ n * R_sites.card * P := Nat.mul_le_mul_right P havg
      _ ≤ n * (D * (m * w) * L ^ (D - 1)) * P :=
          Nat.mul_le_mul_right P (Nat.mul_le_mul_left n hR_card)
      _ = n * (D * w * (m * P * L ^ (D - 1))) := by ring
      _ ≤ n * (D * w * (L * L ^ (D - 1))) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self L P)))
      _ = L ^ D * (D * w * n) := by rw [hLD]; ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) D)

/-- **`D`-Dimensional Subsystem Rate–Distance Tradeoff (polynomial `ℕ` form)** (`D`-dimensional
generalization (`D ≥ 2`) of [Bravyi2011, Sections VI–VIII]):
every `D`-dimensional `r`-local Pauli subsystem code on `(ℤ/Lℤ)^D` (or `[0, L)^D`) with at most
`ρ` qubits per site and dressed distance `d` satisfies
`k ^ (D - 1) * d ≤ bravyiSubsystemConst D r ρ * n ^ (D - 1)`. -/
theorem bravyi_subsystem_tradeoff_nat {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    C.code.logicalDim ^ (D - 1) * d ≤ bravyiSubsystemConst D r ρ * n ^ (D - 1) := by
  have h := tradeoff_nat_of_fixed_scale (e := 1) (c0 := 2) (cFix := D * (r + 1))
    hD2 (by omega) C.code.logicalDim_le
    (fun hk =>
      (subsystem_bravyi_terhal_distance_bound C hk hD).trans
        ((Nat.mul_le_mul_right (L ^ (D - 1)) (Nat.mul_le_mul_left ρ (by
          have : r ≤ D * r := Nat.le_mul_of_pos_left r (by omega)
          have : 2 * D * r = 2 * (D * r) := mul_assoc 2 D r
          omega : 2 * r + 1 ≤ 2 * D * r + 1))).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : L ≤ 4 * L) _))))
    (by
      calc (4 * 2 * (r + 1)) ^ 1 = 8 * 1 * (r + 1) := by ring
        _ ≤ 8 * D * (r + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega))
        _ = 8 ^ 1 * (D * (r + 1)) := by ring)
    (fun P hlo hhi hbox => by
      simpa only [pow_one] using bravyi_subsystem_fixed_scale_bound C hD2 hD hlo hhi hbox)
  simpa only [bravyiSubsystemConst, pow_one,
    show 8 * (D * (r + 1)) = 8 * D * (r + 1) by ring] using h

/-- **Bravyi (2011) 2D Subsystem Rate–Distance Tradeoff** ([Bravyi2011, Sections VI–VIII], main 2D
bound): every 2D `r`-local Pauli subsystem code on `n` qubits with at most `ρ` qubits per site
satisfies `k * d ≤ bravyiSubsystemConst 2 r ρ * n`. -/
theorem bravyi_subsystem_tradeoff_2d {L r ρ n d : ℕ}
    (C : LocalSubsystemCode 2 L r ρ n) (hD : C.code.HasDistance d) :
    C.code.logicalDim * d ≤ bravyiSubsystemConst 2 r ρ * n := by
  simpa only [Nat.reduceSub, pow_one] using bravyi_subsystem_tradeoff_nat C le_rfl hD

/-- **`D`-Dimensional Subsystem Rate–Distance Tradeoff (real-exponent form)** (`D`-dimensional
generalization (`D ≥ 2`) of [Bravyi2011, Sections VI–VIII]):
`k * d ^ (1 / (D - 1)) ≤ (ρ * (2 * D * r + 1)) ^ (1 / (D - 1)) * (8 * D * (r + 1)) * n`. -/
theorem bravyi_subsystem_tradeoff {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    (C.code.logicalDim : ℝ) * (d : ℝ) ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) ≤
      ((ρ * (2 * D * r + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) *
        ((8 * D * (r + 1) : ℕ) : ℝ) * (n : ℝ) := by
  simpa only [Nat.cast_one] using
    real_tradeoff_of_nat_pow (e := 1) (by omega : 0 < D - 1)
      (by simpa only [pow_one, bravyiSubsystemConst] using bravyi_subsystem_tradeoff_nat C hD2 hD)

end Cslib.Quantum
