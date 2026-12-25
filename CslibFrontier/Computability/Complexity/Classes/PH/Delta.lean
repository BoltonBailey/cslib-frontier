/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Oracle

/-!
# Deterministic and logarithmic-query levels of the polynomial hierarchy

This module defines the deterministic levels `Δₖᴾ` (`Cslib.Complexity.DeltaP`) and
logarithmic-query levels `Θₖᴾ` (`Cslib.Complexity.ThetaP`) of the polynomial hierarchy:

* `DeltaP 0 enc = P enc` and `DeltaP (k + 1) enc = ⋃ A ∈ SigmaP k encBits, PWithOracle A enc`
  (`Δₖ₊₁ᴾ = P^{Σₖᴾ}`);
* `ThetaP 0 enc = P enc` and `ThetaP (k + 1) enc` is
  `⋃ A ∈ SigmaP k encBits, ⋃ c, P^{A[c log₂ n + c]}` (`Θₖ₊₁ᴾ = P^{Σₖᴾ[O(log n)]}`).

By `Cslib.Complexity.SigmaP_succ_eq_iUnion_NPWithOracle`, `DeltaP 2 = P^{NP}`,
`ThetaP 2 = PNPLog = P^{NP[O(log n)]}`, `DeltaP 3 = P^{NP^{NP}}`, and
`ThetaP 3 = P^{NP^{NP}[O(log n)]}` [Wagner][Wagner1990]
[Hemaspaandra, Hemaspaandra and Hempel][HemaspaandraHemaspaandraHempel1999]. Unconditionally,
`Θₖᴾ ⊆ Δₖᴾ ⊆ Σₖᴾ ∩ Πₖᴾ ⊆ PH`, both `Δₖᴾ` and `Θₖᴾ` are closed under complement, and any
`m`-level nested difference over `Σₖᴾ` is decided with `m` queries to a `Σₖᴾ`-complete oracle
(`Cslib.Complexity.SigmaPComplete.differenceHierarchy_SigmaP_subset_PWithOracleQueries`), placing
the full Boolean closure of `Σₖᴾ` inside `Θₖ₊₁ᴾ` for every `k : ℕ`.

## Main definitions

* `Cslib.Complexity.DeltaP`: the deterministic levels `Δ₀ᴾ = P` and `Δ_{k+1}ᴾ = P^{Σₖᴾ}`.
* `Cslib.Complexity.ThetaP`: the logarithmic-query levels `Θ₀ᴾ = P` and
  `Θ_{k+1}ᴾ = P^{Σₖᴾ[O(log n)]}`.

## Main results

* `Cslib.Complexity.DeltaP_two`, `Cslib.Complexity.DeltaP_three_eq_iUnion_NPWithOracle`,
  `Cslib.Complexity.ThetaP_two`, `Cslib.Complexity.ThetaP_three_eq_iUnion_NPWithOracle`:
  identifications `Δ₂ᴾ = P^{NP}`, `Δ₃ᴾ = P^{NP^{NP}}`, `Θ₂ᴾ = P^{NP[O(log n)]}`, and
  `Θ₃ᴾ = P^{NP^{NP}[O(log n)]}`.
* `Cslib.Complexity.ThetaP_subset_DeltaP`, `Cslib.Complexity.DeltaP_succ_subset_SigmaP_inter_PiP`,
  `Cslib.Complexity.ThetaP_succ_subset_SigmaP_inter_PiP`, `Cslib.Complexity.DeltaP_subset_PH`,
  `Cslib.Complexity.ThetaP_subset_PH`: inclusions `Θₖᴾ ⊆ Δₖᴾ ⊆ Σₖᴾ ∩ Πₖᴾ ⊆ PH`.
* `Cslib.Complexity.compl_mem_DeltaP`, `Cslib.Complexity.compl_mem_ThetaP`: closure under
  complement.
* `Cslib.Complexity.SigmaPComplete.SigmaP_subset_PWithOracleQueries`,
  `Cslib.Complexity.SigmaPComplete.differenceHierarchy_SigmaP_subset_PWithOracleQueries`,
  `Cslib.Complexity.differenceHierarchy_SigmaP_subset_ThetaP_succ`,
  `Cslib.Complexity.iUnion_differenceHierarchy_SigmaP_subset_ThetaP_succ`,
  `Cslib.Complexity.SigmaP_union_PiP_subset_ThetaP_succ`: bounded-query and difference-hierarchy
  inclusions into `Θₖ₊₁ᴾ`.

## References

* [E. Hemaspaandra, L. A. Hemaspaandra and H. Hempel, *What's Up with Downward Collapse: Using
  the Easy-Hard Technique to Link Boolean and Polynomial Hierarchy
  Collapses*][HemaspaandraHemaspaandraHempel1999]
* [K. W. Wagner, *Bounded Query Classes*][Wagner1990]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- Level `k` of the deterministic polynomial hierarchy: `Δ₀ᴾ = P` and
`Δ_{k+1}ᴾ = P^{Σₖᴾ} = ⋃ A ∈ Σₖᴾ, P^A`. In particular, `DeltaP 2 = P^{NP}` and
`DeltaP 3 = P^{Σ₂ᴾ} = P^{NP^{NP}}`. -/
def DeltaP : ℕ → (α ↪ List Bool) → Set (Set α)
  | 0, enc => P enc
  | k + 1, enc => ⋃ A ∈ SigmaP k encBits, PWithOracle A enc

/-- Level `k` of the logarithmic-query polynomial hierarchy: `Θ₀ᴾ = P` and
`Θ_{k+1}ᴾ = P^{Σₖᴾ[O(log n)]} = ⋃ A ∈ Σₖᴾ, ⋃ c, P^{A[c log₂ n + c]}`. In particular,
`ThetaP 2 = PNPLog = P^{NP[O(log n)]}` and
`ThetaP 3 = P^{Σ₂ᴾ[O(log n)]} = P^{NP^{NP}[O(log n)]}`. -/
def ThetaP : ℕ → (α ↪ List Bool) → Set (Set α)
  | 0, enc => P enc
  | k + 1, enc =>
    ⋃ A ∈ SigmaP k encBits, ⋃ c : ℕ, PWithOracleQueries A (fun n => c * Nat.log 2 n + c) enc

@[simp]
theorem DeltaP_zero (enc : α ↪ List Bool) : DeltaP 0 enc = P enc := rfl

@[simp]
theorem ThetaP_zero (enc : α ↪ List Bool) : ThetaP 0 enc = P enc := rfl

/-- **`Δ₂ᴾ = P^{NP}`.** -/
theorem DeltaP_two (enc : α ↪ List Bool) :
    DeltaP 2 enc = ⋃ A ∈ NP encBits, PWithOracle A enc := by
  simp only [DeltaP, SigmaP_one]

/-- **`Δ₃ᴾ = P^{NP^{NP}}`** (union over all `NP` oracles). -/
theorem DeltaP_three_eq_iUnion_NPWithOracle (enc : α ↪ List Bool) :
    DeltaP 3 enc = ⋃ A ∈ (⋃ B ∈ NP encBits, NPWithOracle B encBits), PWithOracle A enc := by
  rw [DeltaP, SigmaP_succ_eq_iUnion_NPWithOracle 1 encBits]
  simp only [SigmaP_one]

/-- **`Θ₂ᴾ = P^{NP[O(log n)]}` (`PNPLog`).** -/
theorem ThetaP_two (enc : α ↪ List Bool) : ThetaP 2 enc = PNPLog enc := by
  simp only [ThetaP, PNPLog, SigmaP_one]

/-- **`Θ₃ᴾ = P^{NP^{NP}[O(log n)]}`** (union over all `NP` oracles). -/
theorem ThetaP_three_eq_iUnion_NPWithOracle (enc : α ↪ List Bool) :
    ThetaP 3 enc =
      ⋃ A ∈ (⋃ B ∈ NP encBits, NPWithOracle B encBits),
        ⋃ c : ℕ, PWithOracleQueries A (fun n => c * Nat.log 2 n + c) enc := by
  rw [ThetaP, SigmaP_succ_eq_iUnion_NPWithOracle 1 encBits]
  simp only [SigmaP_one]

/-- **`Θₖᴾ ⊆ Δₖᴾ`** at every level `k`. -/
theorem ThetaP_subset_DeltaP : ∀ (k : ℕ) (enc : α ↪ List Bool), ThetaP k enc ⊆ DeltaP k enc
  | 0, _ => subset_rfl
  | _ + 1, _ => fun _ hL => by
    obtain ⟨A, hA, hLA⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨_, hLc⟩ := Set.mem_iUnion.mp hLA
    exact Set.mem_iUnion₂.mpr ⟨A, hA, PWithOracleQueries_subset_PWithOracle hLc⟩

/-- **`Δₖ₊₁ᴾ ⊆ Σₖ₊₁ᴾ ∩ Πₖ₊₁ᴾ`.** -/
theorem DeltaP_succ_subset_SigmaP_inter_PiP (k : ℕ) (enc : α ↪ List Bool) :
    DeltaP (k + 1) enc ⊆ SigmaP (k + 1) enc ∩ PiP (k + 1) enc :=
  iUnion_PWithOracle_subset_SigmaP_succ_inter_PiP_succ k enc

/-- **`Θₖ₊₁ᴾ ⊆ Σₖ₊₁ᴾ ∩ Πₖ₊₁ᴾ`.** -/
theorem ThetaP_succ_subset_SigmaP_inter_PiP (k : ℕ) (enc : α ↪ List Bool) :
    ThetaP (k + 1) enc ⊆ SigmaP (k + 1) enc ∩ PiP (k + 1) enc :=
  (ThetaP_subset_DeltaP (k + 1) enc).trans (DeltaP_succ_subset_SigmaP_inter_PiP k enc)

/-- **`Δₖᴾ ⊆ PH`.** -/
theorem DeltaP_subset_PH : ∀ (k : ℕ) (enc : α ↪ List Bool), DeltaP k enc ⊆ PH enc
  | 0, _ => P_subset_PH
  | k + 1, enc =>
    (DeltaP_succ_subset_SigmaP_inter_PiP k enc).trans
      (Set.inter_subset_left.trans (SigmaP_subset_PH (k + 1)))

/-- **`Θₖᴾ ⊆ PH`.** -/
theorem ThetaP_subset_PH (k : ℕ) (enc : α ↪ List Bool) : ThetaP k enc ⊆ PH enc :=
  (ThetaP_subset_DeltaP k enc).trans (DeltaP_subset_PH k enc)

/-- **`Δₖᴾ` is closed under complement.** -/
theorem compl_mem_DeltaP : ∀ {k : ℕ} {L : Set α}, L ∈ DeltaP k enc → Lᶜ ∈ DeltaP k enc
  | 0, _, hL => compl_mem_P hL
  | _ + 1, _, hL => by
    obtain ⟨A, hA, hLA⟩ := Set.mem_iUnion₂.mp hL
    exact Set.mem_iUnion₂.mpr ⟨A, hA, compl_mem_PWithOracle hLA⟩

/-- **`Θₖᴾ` is closed under complement.** -/
theorem compl_mem_ThetaP : ∀ {k : ℕ} {L : Set α}, L ∈ ThetaP k enc → Lᶜ ∈ ThetaP k enc
  | 0, _, hL => compl_mem_P hL
  | _ + 1, _, hL => by
    obtain ⟨A, hA, hLA⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨c, hLc⟩ := Set.mem_iUnion.mp hLA
    exact Set.mem_iUnion₂.mpr ⟨A, hA, Set.mem_iUnion.mpr ⟨c, compl_mem_PWithOracleQueries hLc⟩⟩

/-- One query to a `Σₖ`-complete bit-string oracle decides every language in `Σₖ`. -/
theorem SigmaPComplete.SigmaP_subset_PWithOracleQueries {k : ℕ} {O : Set (List Bool)}
    (hO : SigmaPComplete k encBits O) (enc : α ↪ List Bool) :
    SigmaP k enc ⊆ PWithOracleQueries O (fun _ => 1) enc := by
  intro L hL
  obtain ⟨f, hf, hfL⟩ := hO.2 enc L hL
  exact mem_PWithOracleQueries_of_reduction hf hfL

/-- **`m` queries to a `Σₖ`-complete oracle decide level `m` of the difference hierarchy over
`Σₖ`.** -/
theorem SigmaPComplete.differenceHierarchy_SigmaP_subset_PWithOracleQueries {k : ℕ}
    {O : Set (List Bool)} (hO : SigmaPComplete k encBits O) (enc : α ↪ List Bool) (m : ℕ) :
    differenceHierarchy (SigmaP k enc) m ⊆ PWithOracleQueries O (fun _ => m) enc := by
  induction m with
  | zero =>
    rintro L rfl
    exact P_subset_PWithOracleQueries O _ enc empty_mem_P
  | succ m ih =>
    rintro _ ⟨B, hB, D, hD, rfl⟩
    exact PWithOracleQueries_mono (fun _ => by omega)
      (inter_mem_PWithOracleQueries (hO.SigmaP_subset_PWithOracleQueries enc hB)
        (compl_mem_PWithOracleQueries (ih hD)))

/-- Level `m` of the difference hierarchy over `Σₖ` lies in `Θₖ₊₁ᴾ = P^{Σₖᴾ[O(log n)]}` for
every `k : ℕ`. -/
theorem differenceHierarchy_SigmaP_subset_ThetaP_succ (k : ℕ) (enc : α ↪ List Bool) (m : ℕ) :
    differenceHierarchy (SigmaP k enc) m ⊆ ThetaP (k + 1) enc := by
  cases k with
  | zero =>
    have h0 : differenceHierarchy (SigmaP 0 enc) m ⊆ PWithOracleQueries ∅ (fun _ => 0) enc := by
      induction m with
      | zero =>
        rintro L rfl
        exact P_subset_PWithOracleQueries ∅ _ enc empty_mem_P
      | succ m ih =>
        rintro _ ⟨B, hB, D, hD, rfl⟩
        exact PWithOracleQueries_mono (fun _ => by omega)
          (inter_mem_PWithOracleQueries
            (P_subset_PWithOracleQueries ∅ (fun _ => 0) enc (SigmaP_zero ▸ hB))
            (compl_mem_PWithOracleQueries (ih hD)))
    intro L hL
    have hempty : (∅ : Set (List Bool)) ∈ SigmaP 0 encBits := SigmaP_zero ▸ empty_mem_P
    exact Set.mem_iUnion₂.mpr ⟨∅, hempty,
      Set.mem_iUnion.mpr ⟨0, PWithOracleQueries_mono (fun _ => by omega) (h0 hL)⟩⟩
  | succ k' =>
    have hO := image_SigmaSAT_sigmaPComplete (k := k' + 1) (Nat.succ_pos k')
    intro L hL
    exact Set.mem_iUnion₂.mpr ⟨encQBF '' SigmaSAT (k' + 1), hO.1,
      Set.mem_iUnion.mpr ⟨m, PWithOracleQueries_mono (fun _ => by omega)
        (hO.differenceHierarchy_SigmaP_subset_PWithOracleQueries enc m hL)⟩⟩

/-- The full Boolean hierarchy (Boolean closure) over `Σₖ` lies in `Θₖ₊₁ᴾ = P^{Σₖᴾ[O(log n)]}`
for every `k : ℕ`. -/
theorem iUnion_differenceHierarchy_SigmaP_subset_ThetaP_succ (k : ℕ) (enc : α ↪ List Bool) :
    (⋃ m, differenceHierarchy (SigmaP k enc) m) ⊆ ThetaP (k + 1) enc :=
  Set.iUnion_subset fun m => differenceHierarchy_SigmaP_subset_ThetaP_succ k enc m

/-- **`Σₖ ∪ Πₖ ⊆ Θₖ₊₁ᴾ`** for every `k : ℕ`. -/
theorem SigmaP_union_PiP_subset_ThetaP_succ (k : ℕ) (enc : α ↪ List Bool) :
    SigmaP k enc ∪ PiP k enc ⊆ ThetaP (k + 1) enc := by
  rintro L (hL | hL)
  · exact differenceHierarchy_SigmaP_subset_ThetaP_succ k enc 1
      (by rwa [differenceHierarchy_one])
  · have hLc : Lᶜ ∈ ThetaP (k + 1) enc :=
      differenceHierarchy_SigmaP_subset_ThetaP_succ k enc 1
        (by rw [differenceHierarchy_one]; exact compl_mem_SigmaP_of_mem_PiP hL)
    simpa only [compl_compl] using compl_mem_ThetaP hLc

end Cslib.Complexity
