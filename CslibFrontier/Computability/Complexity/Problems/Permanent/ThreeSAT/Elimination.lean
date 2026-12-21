/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Permanent.ThreeSAT.Gadget
public import CslibFrontier.Computability.Complexity.Problems.Permanent.ThreeSAT.Tracks
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Tactic.FinIndex

/-!
# The permanent of the 3CNF matrix

For a well-formed formula `φ` with `m` clauses, the clause gadgets of the matrix of `φ` are
eliminated one at a time (`PermanentGadget.permOn_gadget_add`), each contributing a factor `12`
and a choice of a nonempty set of its literals. After all `m` gadgets, what remains is the track
matrix between the auxiliary vertices with the exits and with the entries of the chosen
occurrences, which counts the assignments whose true occurrences are exactly the chosen ones
(`permOn_trackMatrix`). Summing over the choices in which every clause has a chosen literal
gives the satisfying assignments: `permanent_fullMatrix` proves
`(fullMatrix φ).permanent = 12 ^ m * φ.modelCount`. This is Goldreich's argument for
Proposition 6.21 [Goldreich, Section 6.2.1][Goldreich2007Draft], carried out on matrices.

## Main results

* `Cslib.Complexity.PermanentThreeSAT.permanent_fullMatrix`: the permanent of the matrix of a
  well-formed formula is `12 ^ m` times its number of satisfying assignments.
-/

@[expose] public section

open Finset Matrix
open Cslib.ForMathlib.Matrix (permOn permanent_eq_permOn)

namespace Cslib.Complexity.PermanentThreeSAT

open Cslib.Logic.PL PermanentGadget

variable {φ : CNF ℕ}

/-- The matrix of `φ` on its vertices. -/
def fullMatrix (φ : CNF ℕ) : Matrix (Fin (size φ)) (Fin (size φ)) ℤ :=
  fun k l => matrixEntry φ k l

/-- The gadget entries of the clauses from `k` on. -/
def gadgetFrom (φ : CNF ℕ) (k u v : ℕ) : ℤ :=
  if numAux φ ≤ u ∧ numAux φ ≤ v ∧ (u - numAux φ) / 8 = (v - numAux φ) / 8 ∧
      k ≤ (u - numAux φ) / 8 then
    gadgetEntry ((u - numAux φ) % 8) ((v - numAux φ) % 8)
  else 0

/-- The gadget entries of clause `k`. -/
def gadgetAt (φ : CNF ℕ) (k u v : ℕ) : ℤ :=
  if numAux φ ≤ u ∧ numAux φ ≤ v ∧ (u - numAux φ) / 8 = k ∧ (v - numAux φ) / 8 = k then
    gadgetEntry ((u - numAux φ) % 8) ((v - numAux φ) % 8)
  else 0

/-- The gadget of clause `k`, as a matrix. -/
def gadgetMat (φ : CNF ℕ) (k : ℕ) : Matrix (Fin (size φ)) (Fin (size φ)) ℤ :=
  fun u v => gadgetAt φ k u v

/-- The matrix after the gadgets of the clauses before `k` are eliminated. -/
def stageMatrix (φ : CNF ℕ) (k : ℕ) : Matrix (Fin (size φ)) (Fin (size φ)) ℤ :=
  fun u v => gadgetFrom φ k u v + trackEntry φ u v

/-- The vertices of the gadget of clause `k`. -/
def gadgetEmb (φ : CNF ℕ) (k : ℕ) (hk : k < φ.length) : Fin 8 ↪ Fin (size φ) :=
  ⟨fun a => ⟨numAux φ + 8 * k + a, by unfold size; omega⟩, fun a b h => by fin_index⟩

/-- The rows after eliminating the gadgets before `k`, keeping the exits of `P`. -/
def stageRows (φ : CNF ℕ) (k : ℕ) (P : Finset ℕ) : Finset (Fin (size φ)) :=
  univ.filter fun u => u.val < numAux φ ∨ k ≤ (u.val - numAux φ) / 8 ∨ ∃ o ∈ P, u.val = exitIdx φ o

/-- The columns after eliminating the gadgets before `k`, keeping the entries of `P`. -/
def stageCols (φ : CNF ℕ) (k : ℕ) (P : Finset ℕ) : Finset (Fin (size φ)) :=
  univ.filter fun u =>
    u.val < numAux φ ∨ k ≤ (u.val - numAux φ) / 8 ∨ ∃ o ∈ P, u.val = entryIdx φ o

/-- The occurrences `P` meet every clause before `k`. -/
def Covers (k : ℕ) (P : Finset ℕ) : Prop := ∀ j < k, ∃ p < 3, 3 * j + p ∈ P

instance (k : ℕ) : DecidablePred (Covers k) := fun _ => by unfold Covers; infer_instance

/-- The choices of literal sets for the clauses before `k`: occurrences below `3 k` meeting every
clause before `k`. -/
def stageChoices (k : ℕ) : Finset (Finset ℕ) :=
  (range (3 * k)).powerset.filter (Covers k)

theorem fullMatrix_eq_stageMatrix_zero : fullMatrix φ = stageMatrix φ 0 := by
  funext u v
  simp only [fullMatrix, stageMatrix, matrixEntry, gadgetPart, gadgetFrom, Nat.zero_le, and_true]

theorem gadgetFrom_succ (k u v : ℕ) :
    gadgetFrom φ k u v = gadgetAt φ k u v + gadgetFrom φ (k + 1) u v := by
  unfold gadgetFrom gadgetAt
  split_ifs <;> first | (exfalso; omega) | simp

theorem stageMatrix_succ {k : ℕ} :
    stageMatrix φ k = gadgetMat φ k + stageMatrix φ (k + 1) := by
  funext u v
  simp only [stageMatrix, gadgetMat, Matrix.add_apply]
  rw [gadgetFrom_succ, add_assoc]

theorem stageMatrix_length : stageMatrix φ φ.length = trackMatrix φ := by
  funext u v
  have := u.isLt
  grind [stageMatrix, gadgetFrom, trackMatrix, size]

/-- Track edges never end at a gadget vertex that is not an entry. -/
theorem trackEntry_eq_zero_of_not_entry (u : ℕ) {l : ℕ} (hl : numAux φ < l)
    (hne : ∀ o, l ≠ entryIdx φ o) : trackEntry φ u l = 0 := by
  have haux (b : Bool) (hu : u < numAux φ) : auxSucc φ u b ≠ l := by
    unfold auxSucc
    cases firstOcc φ ((varList φ).getD u 0, b) with
    | none =>
      dsimp only
      omega
    | some o => exact (hne o).symm
  have hex (o : ℕ) : exitSucc φ o ≠ l := by
    have := List.idxOf_le_length (a := (litAt φ o).1) (l := varList φ)
    unfold exitSucc
    cases nextOcc φ o with
    | none =>
      dsimp only
      have : numAux φ = (varList φ).length := rfl
      omega
    | some o' => exact (hne o').symm
  have := @haux true
  have := @haux false
  have := hex (exitOcc φ u)
  grind [trackEntry]

theorem gadgetEmb_val {k : ℕ} (hk : k < φ.length) (a : Fin 8) :
    (gadgetEmb φ k hk a).val = numAux φ + 8 * k + a := rfl

section Step

variable {k : ℕ} (hk : k < φ.length)

theorem gadgetAt_emb (a b : Fin 8) :
    gadgetMat φ k (gadgetEmb φ k hk a) (gadgetEmb φ k hk b) = gadget a b := by
  grind [gadgetMat, gadgetAt, gadget, gadgetEmb_val]

theorem gadgetAt_row (u : Fin (size φ)) (hu : ∀ a, u ≠ gadgetEmb φ k hk a) (v : Fin (size φ)) :
    gadgetMat φ k u v = 0 :=
  ite_eq_right_iff.2 fun h => (hu ⟨(u.val - numAux φ) % 8, by omega⟩ (Fin.ext (by
    simp only [gadgetEmb_val]; omega))).elim

theorem gadgetAt_col (v : Fin (size φ)) (hv : ∀ b, v ≠ gadgetEmb φ k hk b) (u : Fin (size φ)) :
    gadgetMat φ k u v = 0 :=
  ite_eq_right_iff.2 fun h => (hv ⟨(v.val - numAux φ) % 8, by omega⟩ (Fin.ext (by
    simp only [gadgetEmb_val]; omega))).elim

theorem stageMatrix_succ_row (a : Fin 8) (ha : ∀ p, a ≠ exitE p) (v : Fin (size φ)) :
    stageMatrix φ (k + 1) (gadgetEmb φ k hk a) v = 0 := by
  have ha' : a.val < 3 ∨ 6 ≤ a.val := by_contra fun h =>
    ha ⟨a.val - 3, by omega⟩ (Fin.ext (Nat.sub_add_cancel (by omega)).symm)
  grind [stageMatrix, gadgetFrom, trackEntry, gadgetEmb_val]

theorem stageMatrix_succ_col (b : Fin 8) (hb : ∀ p, b ≠ entryE p) (u : Fin (size φ)) :
    stageMatrix φ (k + 1) u (gadgetEmb φ k hk b) = 0 := by
  have hb' : 3 ≤ b.val := by_contra fun h => hb ⟨b.val, by omega⟩ (Fin.ext rfl)
  have ht : trackEntry φ u (gadgetEmb φ k hk b) = 0 :=
    trackEntry_eq_zero_of_not_entry _ (by grind [gadgetEmb_val]) fun o => by
      grind [gadgetEmb_val, entryIdx]
  grind [stageMatrix, gadgetFrom, gadgetEmb_val]

theorem mem_gadget (u : Fin (size φ)) :
    u ∈ univ.map (gadgetEmb φ k hk) ↔ numAux φ ≤ u.val ∧ (u.val - numAux φ) / 8 = k := by
  refine ⟨fun h => ?_, fun h => mem_map.2 ⟨⟨(u.val - numAux φ) % 8, by omega⟩, mem_univ _,
    by fin_index [gadgetEmb_val]⟩⟩
  obtain ⟨a, -, rfl⟩ := mem_map.1 h
  rw [gadgetEmb_val]
  omega

private theorem mem_gadget_map (e : Fin 3 ↪ Fin 8) (idx : ℕ → ℕ)
    (hidx : ∀ p : Fin 3, idx (3 * k + p.val) = numAux φ + 8 * k + (e p).val)
    (Q : Finset (Fin 3)) (u : Fin (size φ)) :
    u ∈ (Q.map e).map (gadgetEmb φ k hk) ↔ ∃ p ∈ Q, u.val = idx (3 * k + p.val) := by
  simp only [mem_map]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ => ⟨p, hp, by rw [← h, gadgetEmb_val, hidx]⟩,
    fun ⟨p, hp, h⟩ => ⟨e p, ⟨p, hp, rfl⟩, Fin.ext (by rw [gadgetEmb_val, h, hidx])⟩⟩

theorem mem_gadgetExits (Q : Finset (Fin 3)) (u : Fin (size φ)) :
    u ∈ (Q.map exitE).map (gadgetEmb φ k hk) ↔ ∃ p ∈ Q, u.val = exitIdx φ (3 * k + p.val) :=
  mem_gadget_map hk exitE (exitIdx φ)
    (fun p => show _ = numAux φ + 8 * k + (p.val + 3) by grind [exitIdx]) Q u

theorem mem_gadgetEntries (Q : Finset (Fin 3)) (u : Fin (size φ)) :
    u ∈ (Q.map entryE).map (gadgetEmb φ k hk) ↔ ∃ p ∈ Q, u.val = entryIdx φ (3 * k + p.val) :=
  mem_gadget_map hk entryE (entryIdx φ)
    (fun p => show _ = numAux φ + 8 * k + p.val by grind [entryIdx]) Q u

/-- The kept vertices after eliminating the gadgets before `k`, keeping the vertices `idx o` of the
occurrences `o ∈ P`; `stageRows` and `stageCols` are the instances `idx = exitIdx φ` and
`idx = entryIdx φ`. -/
private def stageSet (φ : CNF ℕ) (idx : ℕ → ℕ) (k : ℕ) (P : Finset ℕ) : Finset (Fin (size φ)) :=
  univ.filter fun u => u.val < numAux φ ∨ k ≤ (u.val - numAux φ) / 8 ∨ ∃ o ∈ P, u.val = idx o

/-- The common set decomposition behind `stageRows_step` and `stageCols_step`: replacing the
`k`-th gadget by its vertices `idx (3 * k + p)`, `p ∈ Q`, extends the kept occurrences by those of
the `k`-th clause, provided `idx o` lies in the gadget of clause `o / 3`. -/
private theorem stage_step (idx : ℕ → ℕ)
    (hidx : ∀ o, numAux φ ≤ idx o ∧ (idx o - numAux φ) / 8 = o / 3)
    {G E : Finset (Fin (size φ))} {P : Finset ℕ} (hP : P ⊆ range (3 * k)) {Q : Finset (Fin 3)}
    (hG : ∀ u, u ∈ G ↔ numAux φ ≤ u.val ∧ (u.val - numAux φ) / 8 = k)
    (hE : ∀ u, u ∈ E ↔ ∃ p ∈ Q, u.val = idx (3 * k + p.val)) :
    stageSet φ idx k P \ G ∪ E =
      stageSet φ idx (k + 1) (P ∪ Q.image fun p : Fin 3 => 3 * k + p.val) := by
  ext u
  simp only [stageSet, mem_union, mem_sdiff, mem_filter, mem_univ, true_and, mem_image, hG, hE]
  have hP' : ∀ o ∈ P, o < 3 * k := fun o ho => mem_range.1 (hP ho)
  grind

theorem stageRows_step {P : Finset ℕ} (hP : P ⊆ range (3 * k)) (Q : Finset (Fin 3)) :
    stageRows φ k P \ univ.map (gadgetEmb φ k hk) ∪ (Q.map exitE).map (gadgetEmb φ k hk) =
      stageRows φ (k + 1) (P ∪ Q.image fun p : Fin 3 => 3 * k + p.val) :=
  stage_step (exitIdx φ) (fun o => by unfold exitIdx; omega) hP (mem_gadget hk)
    (mem_gadgetExits hk Q)

theorem stageCols_step {P : Finset ℕ} (hP : P ⊆ range (3 * k)) (Q : Finset (Fin 3)) :
    stageCols φ k P \ univ.map (gadgetEmb φ k hk) ∪ (Q.map entryE).map (gadgetEmb φ k hk) =
      stageCols φ (k + 1) (P ∪ Q.image fun p : Fin 3 => 3 * k + p.val) :=
  stage_step (entryIdx φ) (fun o => by unfold entryIdx; omega) hP (mem_gadget hk)
    (mem_gadgetEntries hk Q)

theorem gadget_subset_stageRows (P : Finset ℕ) :
    univ.map (gadgetEmb φ k hk) ⊆ stageRows φ k P := fun u hu => by
  simp [stageRows, ((mem_gadget hk u).1 hu).2]

theorem gadget_subset_stageCols (P : Finset ℕ) :
    univ.map (gadgetEmb φ k hk) ⊆ stageCols φ k P := fun u hu => by
  simp [stageCols, ((mem_gadget hk u).1 hu).2]

include hk in
/-- One elimination step. -/
theorem permOn_stage_succ {P : Finset ℕ} (hP : P ⊆ range (3 * k)) :
    permOn (stageMatrix φ k) (stageRows φ k P) (stageCols φ k P) =
      12 * ∑ Q ∈ univ.filter fun Q : Finset (Fin 3) => Q.Nonempty,
        permOn (stageMatrix φ (k + 1))
          (stageRows φ (k + 1) (P ∪ Q.image fun p : Fin 3 => 3 * k + p.val))
          (stageCols φ (k + 1) (P ∪ Q.image fun p : Fin 3 => 3 * k + p.val)) := by
  rw [stageMatrix_succ, permOn_gadget_add (gadgetEmb φ k hk) _ _ (gadgetAt_emb hk)
    (gadgetAt_row hk) (gadgetAt_col hk) (stageMatrix_succ_row hk) (stageMatrix_succ_col hk)
    (gadget_subset_stageRows hk P) (gadget_subset_stageCols hk P)]
  exact congrArg _ (sum_congr rfl fun Q _ => by rw [stageRows_step hk hP, stageCols_step hk hP])

end Step

theorem stageChoices_succ (k : ℕ) :
    stageChoices (k + 1) =
      (stageChoices k ×ˢ univ.filter fun Q : Finset (Fin 3) => Q.Nonempty).image
      fun x => x.1 ∪ x.2.image fun p : Fin 3 => 3 * k + p.val := by
  ext P'
  simp only [stageChoices, Covers, mem_filter, mem_powerset, mem_image, mem_product, mem_univ,
    true_and, subset_iff, mem_range]
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨(P'.filter (· < 3 * k), univ.filter fun p : Fin 3 => 3 * k + p ∈ P'),
      ⟨⟨fun o ho => (mem_filter.1 ho).2, fun j hj => ?_⟩, ?_⟩, Finset.ext fun o => ?_⟩
    · obtain ⟨p, hp, hm⟩ := hcov j (by omega)
      exact ⟨p, hp, mem_filter.2 ⟨hm, by omega⟩⟩
    · obtain ⟨p, hp, hm⟩ := hcov k (by omega)
      exact ⟨⟨p, hp⟩, by simpa using hm⟩
    · simp only [mem_union, mem_filter, mem_image, mem_univ, true_and]
      refine ⟨by grind, fun ho => ?_⟩
      have := hsub ho
      exact if hlt : o < 3 * k then Or.inl ⟨ho, hlt⟩ else Or.inr
        ⟨⟨o - 3 * k, by omega⟩, by rwa [show 3 * k + (o - 3 * k) = o by omega],
          Nat.add_sub_of_le (Nat.not_lt.1 hlt)⟩
  · rintro ⟨⟨P, Q⟩, ⟨⟨hsub, hcov⟩, ⟨p₀, hp₀⟩⟩, rfl⟩
    refine ⟨fun o ho => ?_, fun j hj => ?_⟩
    · simp only [mem_union, mem_image] at ho
      grind
    · by_cases hjk : j < k
      · obtain ⟨p, hp, hm⟩ := hcov j hjk
        exact ⟨p, hp, mem_union_left _ hm⟩
      · exact ⟨p₀, p₀.isLt, mem_union_right _ (mem_image.2 ⟨p₀, hp₀, by omega⟩)⟩

/-- After eliminating the gadgets of the first `k` clauses. -/
theorem permanent_fullMatrix_stage {k : ℕ} (hk : k ≤ φ.length) :
    (fullMatrix φ).permanent = 12 ^ k * ∑ P ∈ stageChoices k,
      permOn (stageMatrix φ k) (stageRows φ k P) (stageCols φ k P) := by
  induction k with
  | zero =>
    rw [show stageChoices 0 = {∅} from Finset.ext fun P => by simp [stageChoices, Covers],
      sum_singleton,
      show stageRows φ 0 ∅ = univ from Finset.ext fun u => by simp [stageRows],
      show stageCols φ 0 ∅ = univ from Finset.ext fun u => by simp [stageCols],
      pow_zero, one_mul, ← fullMatrix_eq_stageMatrix_zero, permanent_eq_permOn]
  | succ k ih =>
    rw [ih (by omega), stageChoices_succ, sum_image, sum_product, pow_succ, mul_assoc]
    · congr 1
      rw [mul_sum]
      exact sum_congr rfl fun P hP =>
        permOn_stage_succ (by omega) (mem_powerset.1 (mem_filter.1 hP).1)
    · rintro ⟨P₁, Q₁⟩ h₁ ⟨P₂, Q₂⟩ h₂ h
      simp only [coe_product, Set.mem_prod, mem_coe, stageChoices, mem_filter, mem_powerset,
        subset_iff, mem_range] at h₁ h₂
      have h' (o : ℕ) := by simpa only [mem_union, mem_image] using Finset.ext_iff.1 h o
      refine Prod.ext (Finset.ext fun o => ?_) (Finset.ext fun p => ?_)
      · have := h' o
        grind
      · have := h' (3 * k + p.val)
        grind

/-- After all gadgets are eliminated. -/
theorem permanent_fullMatrix_tracks (hφ : WellFormed φ) :
    (fullMatrix φ).permanent = 12 ^ φ.length * ∑ P ∈ stageChoices φ.length,
      ((univ : Finset (Fin (numAux φ) → Bool)).filter (TrueExactly φ P)).card := by
  rw [permanent_fullMatrix_stage le_rfl, stageMatrix_length]
  push_cast
  refine congrArg _ (sum_congr rfl fun P hP => ?_)
  have hset (idx : ℕ → ℕ) : stageSet φ idx φ.length P =
      univ.filter fun u : Fin (size φ) => u.val < numAux φ ∨ ∃ o ∈ P, u.val = idx o :=
    Finset.ext fun u => by
      have := u.isLt
      simp only [stageSet, mem_filter, mem_univ, true_and]
      grind [size]
  rw [show stageRows φ φ.length P = rowSet φ P from hset _,
    show stageCols φ φ.length P = colSet φ P from hset _,
    permOn_trackMatrix hφ (mem_powerset.1 (mem_filter.1 hP).1)]

/-- Every clause has a true padded literal. -/
def SatOcc (φ : CNF ℕ) (a : Fin (numAux φ) → Bool) : Prop :=
  ∀ j < φ.length, ∃ p < 3, Literal.eval (assignVal φ a) (litAt φ (3 * j + p)) = true

instance : DecidablePred (SatOcc φ) := fun _ => by unfold SatOcc; infer_instance

theorem sum_card_trueExactly :
    ∑ P ∈ stageChoices φ.length,
      ((univ : Finset (Fin (numAux φ) → Bool)).filter (TrueExactly φ P)).card =
      ((univ : Finset (Fin (numAux φ) → Bool)).filter (SatOcc φ)).card := by
  classical
  let g : (Fin (numAux φ) → Bool) → Finset ℕ := fun a =>
    (range (numOcc φ)).filter fun o => Literal.eval (assignVal φ a) (litAt φ o) = true
  rw [card_eq_sum_card_fiberwise (f := g) (t := stageChoices φ.length)]
  · refine sum_congr rfl fun P hP => congrArg card (Finset.ext fun a => ?_)
    simp only [stageChoices, Covers, mem_filter, mem_powerset, subset_iff, mem_range] at hP
    simp only [mem_filter, mem_univ, true_and, TrueExactly, SatOcc, g, Finset.ext_iff, mem_range]
    grind [numOcc]
  · intro a ha
    simp only [stageChoices, Covers, SatOcc, mem_coe, mem_filter, mem_powerset, mem_univ,
      true_and, g, mem_range] at ha ⊢
    refine ⟨filter_subset _ _, fun j hj => ?_⟩
    obtain ⟨p, hp, ht⟩ := ha j hj
    exact ⟨p, hp, by grind [numOcc], ht⟩

theorem card_satOcc (hφ : WellFormed φ) :
    ((univ : Finset (Fin (numAux φ) → Bool)).filter (SatOcc φ)).card = φ.modelCount := by
  symm
  refine CNF.modelCount_eq_card_filter
    (fun σ (i : Fin (numAux φ)) => σ ((varList φ).getD i 0)) (SatOcc φ)
    (fun σ τ _ _ => ⟨fun h v hv => ?_, fun h => funext fun i =>
      h _ (CNF.mem_distinctVars.1 (getD_varList_mem i.isLt))⟩)
    (fun a => ⟨fun ha => ?_, fun ⟨σ, hσ, h⟩ j hj => ?_⟩)
  · have hv' : v ∈ varList φ := CNF.mem_distinctVars.2 hv
    simpa only [getD_varList_idxOf hv'] using congrFun h ⟨_, List.idxOf_lt_length_iff.2 hv'⟩
  · refine ⟨assignVal φ a, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_,
      funext fun i => assignVal_getD a i.isLt⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨p, hp, ht⟩ := ha j hj
    have hmem := litAt_mem hφ (show 3 * j + p < numOcc φ by grind [numOcc])
    exact (Clause.eval_eq_true_iff _ _).2 ⟨_,
      by simpa only [show (3 * j + p) / 3 = j by omega] using hmem,
      (Literal.eval_eq_true_iff _ _).1 ht⟩
  · subst h
    obtain ⟨l, hl, hlt⟩ :=
      (Clause.eval_eq_true_iff _ _).1 ((CNF.eval_eq_true_iff _ _).1 hσ _ (List.getElem_mem hj))
    obtain ⟨p, hp, hlp⟩ := exists_litAt_eq hφ hj hl
    have hv : l.1 ∈ varList φ :=
      CNF.mem_distinctVars.2 (CNF.mem_vars.2 ⟨_, List.getElem_mem hj, l.2, hl⟩)
    exact ⟨p, hp, by simpa [hlp, Literal.eval_eq_true_iff, assignVal, numAux,
      List.idxOf_lt_length_iff.2 hv, getD_varList_idxOf hv] using hlt⟩

/-- **The permanent of the matrix of a formula** (Goldreich, Proposition 6.21): `12 ^ m` times
the number of satisfying assignments of the variables of `φ`. -/
theorem permanent_fullMatrix (hφ : WellFormed φ) :
    (fullMatrix φ).permanent = 12 ^ φ.length * φ.modelCount := by
  rw [permanent_fullMatrix_tracks hφ, sum_card_trueExactly, card_satOcc hφ]

end Cslib.Complexity.PermanentThreeSAT
