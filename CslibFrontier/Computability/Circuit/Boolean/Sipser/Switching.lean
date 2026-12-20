/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-projection switching lemma for Sipser trees

This file develops a weighted block-projection switching lemma over `Fin r × Fin m` (`r` blocks of
size `m`) to collapse unbounded fan-in circuits of small depth while preserving alternating
read-once `AND`/`OR` trees (Sipser functions) [Sipser1983Borel], [Hastad1986], [Jukna2012].

## Block-projection distribution

For a neutral polarity `b₀ : Bool` (representing `true` for bottom `AND` gates and `false` for
bottom `OR` gates), a partial assignment `σ : PartialAssignment (Fin r × Fin m)` is *block-valid*
(`IsBlockValid b₀ σ`) when, in every block `i : Fin r`, at most one coordinate `k : Fin m` differs
from `some b₀`. Thus each block falls into one of three disjoint states:

* **All-neutral** (`IsAllNeutral b₀ σ i`): every `(i, j)` is `some b₀` (weight `Q`).
* **Dead at `k`**: `(i, k)` is `some (!b₀)` and every other `(i, j)` is `some b₀` (weight `Q`).
* **Alive at `k`** (`IsAliveBlock σ i`): `(i, k)` is `none` and every other `(i, j)` is `some b₀`
  (weight `1`).

The product weight of a block-valid restriction is `blockWeight Q σ = Q ^ (r - #σ.free)`, with
partition function `(m + m * Q + Q) ^ r` (`sum_blockWeight_blockValidFinset`). Crucially,
`IsBlockValid b₀` is upward-closed under `PartialAssignment.Extends` (`IsBlockValid.extends`), and
fixing any `s` free coordinates multiplies `blockWeight Q` by exactly `Q ^ s`. Consequently,
Razborov's encoding (`Cslib.Logic.PL.DNF.encode`, `Cslib.Logic.PL.DNF.decode_encode`)
[Razborov1995] transfers directly to give the block-projection switching bound
`Q ^ s * ∑_{bad} blockWeight Q σ ≤ (4 * k) ^ s * (m + m * Q + Q) ^ r`
(`pow_mul_sum_blockWeight_dnf_le`).

Combining the switching bound with elementary weight bounds against all-neutral blocks and dead
groups of `2 * Q * b` blocks yields the single-stage existence theorem `exists_blockValid_stage`
for programs over `Unbounded.signature`. Note that avoiding conditioned block restrictions requires
`4 * r ≤ m` per stage, which yields exponential circuit size lower bounds `2 ^ Ω_d(N ^ (1 / 2 ^ d))`
and the full strict AC⁰ depth hierarchy (whereas Håstad's conditioned `R_{q, B}^+` distribution
achieves exponent `1 / (c * d)` [Hastad1986]).

## Main definitions

* `Cslib.Circuits.Boolean.Sipser.IsBlockValid`, `IsAllNeutral`, `IsAliveBlock`: block states of a
  partial assignment on `Fin r × Fin m`.
* `Cslib.Circuits.Boolean.Sipser.blockValidFinset`, `blockWeight`: the finite support and integer
  product weights of the block-projection distribution.
* `Cslib.Circuits.Boolean.Sipser.liftBlock`: lift a restriction on `Fin r × Fin m` along an
  embedding `Fin r × Fin m ↪ Fin n` onto the free coordinates of an existing restriction.

## Main results

* `Cslib.Circuits.Boolean.Sipser.sum_blockWeight_blockValidFinset`: partition function identity.
* `Cslib.Circuits.Boolean.Sipser.pow_mul_sum_blockWeight_dnf_le`: block-projection switching lemma
  for `k`-DNFs.
* `Cslib.Circuits.Boolean.Sipser.exists_blockValid_stage`: single-stage collapse of a program layer
  while keeping every block non-neutral and preserving an alive block in every group.

## References

* [M. Sipser, *Borel sets and circuit complexity*][Sipser1983Borel]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*][Razborov1995]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean.Sipser

open Cslib.BitString Cslib.Circuits.Boolean.Unbounded Cslib.DecisionTree Cslib.Logic.PL Finset

/-! ### Block-valid partial assignments -/

/-- A partial assignment on `r` blocks of size `m` is *block-valid* for neutral polarity `b₀` if
in every block `i`, at most one coordinate `k` can differ from `some b₀`. -/
@[expose] def IsBlockValid {r m : ℕ} (b₀ : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) : Prop :=
  ∀ i : Fin r, ∃ k : Fin m, ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀

/-- Decidability of `IsBlockValid`. -/
instance {r m : ℕ} (b₀ : Bool) (σ : PartialAssignment (Fin r × Fin m)) :
    Decidable (IsBlockValid b₀ σ) :=
  inferInstanceAs (Decidable (∀ i : Fin r, ∃ k : Fin m, ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀))

/-- Block `i` is *all-neutral* under `σ` when every coordinate in block `i` is fixed to `b₀`. -/
@[expose] def IsAllNeutral {r m : ℕ} (b₀ : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) : Prop :=
  ∀ j : Fin m, σ (i, j) = some b₀

/-- Decidability of `IsAllNeutral`. -/
instance {r m : ℕ} (b₀ : Bool) (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) :
    Decidable (IsAllNeutral b₀ σ i) :=
  inferInstanceAs (Decidable (∀ j : Fin m, σ (i, j) = some b₀))

/-- Block `i` is *alive* under `σ` when it contains at least one free coordinate. -/
@[expose] def IsAliveBlock {r m : ℕ}
    (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) : Prop :=
  ∃ j : Fin m, σ (i, j) = none

/-- Decidability of `IsAliveBlock`. -/
instance {r m : ℕ} (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) :
    Decidable (IsAliveBlock σ i) :=
  inferInstanceAs (Decidable (∃ j : Fin m, σ (i, j) = none))

/-- The finite set of all block-valid partial assignments on `Fin r × Fin m`. -/
@[expose] def blockValidFinset (b₀ : Bool) (r m : ℕ) :
    Finset (PartialAssignment (Fin r × Fin m)) :=
  univ.filter (IsBlockValid b₀)

/-- The integer product weight `Q ^ (r - #σ.free)` of a block-valid partial assignment: alive
blocks carry weight `1` and non-alive blocks carry weight `Q`. -/
@[expose] def blockWeight {r m : ℕ} (Q : ℕ)
    (σ : PartialAssignment (Fin r × Fin m)) : ℕ :=
  Q ^ (r - #σ.free)

/-- Membership in `blockValidFinset` characterizes `IsBlockValid`. -/
@[simp] theorem mem_blockValidFinset {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} :
    σ ∈ blockValidFinset b₀ r m ↔ IsBlockValid b₀ σ := by
  simp only [blockValidFinset, mem_filter, mem_univ, true_and]

/-- Every extension of a block-valid partial assignment remains block-valid. -/
theorem IsBlockValid.extends {r m : ℕ} {b₀ : Bool}
    {σ θ : PartialAssignment (Fin r × Fin m)}
    (hσ : IsBlockValid b₀ σ) (hext : θ.Extends σ) :
    IsBlockValid b₀ θ := fun i =>
  (hσ i).imp fun _ hk j hj => hext (i, j) b₀ (hk j hj)

/-- A block-valid partial assignment has at most one free coordinate per block. -/
theorem IsBlockValid.unique_free {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ)
    {i : Fin r} {j₁ j₂ : Fin m} (h₁ : σ (i, j₁) = none) (h₂ : σ (i, j₂) = none) :
    j₁ = j₂ := by
  obtain ⟨k, hk⟩ := hσ i
  have h1k : j₁ = k := by
    by_cases h : j₁ = k
    · exact h
    · cases (hk j₁ h).symm.trans h₁
  have h2k : j₂ = k := by
    by_cases h : j₂ = k
    · exact h
    · cases (hk j₂ h).symm.trans h₂
  exact h1k.trans h2k.symm

/-- The number of free coordinates of a block-valid partial assignment equals the number of alive
blocks. -/
private theorem IsBlockValid.card_free_eq_card_alive {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ) :
    #σ.free = #(univ.filter (IsAliveBlock σ)) :=
  card_bij (fun p _ => p.1)
    (fun p hp => mem_filter.2 ⟨mem_univ _, p.2, PartialAssignment.mem_free.1 hp⟩)
    (fun _ hp₁ _ hp₂ h => Prod.ext h (hσ.unique_free (PartialAssignment.mem_free.1 hp₁)
      (h ▸ PartialAssignment.mem_free.1 hp₂)))
    fun i hi =>
      let ⟨j, hj⟩ := (mem_filter.1 hi).2
      ⟨(i, j), PartialAssignment.mem_free.2 hj, rfl⟩

/-- A block-valid partial assignment leaves at most `r` coordinates free. -/
theorem IsBlockValid.card_free_le {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ) :
    #σ.free ≤ r :=
  hσ.card_free_eq_card_alive ▸ (card_filter_le _ _).trans_eq (by simp)

/-- An alive block of a block-valid partial assignment has a unique free coordinate, with every
other coordinate fixed to `b₀`. -/
theorem IsBlockValid.exists_unique_free_of_alive {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ)
    {i : Fin r} (halive : IsAliveBlock σ i) :
    ∃ k : Fin m, σ (i, k) = none ∧ ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀ := by
  obtain ⟨k, hk⟩ := hσ i
  obtain ⟨j₀, hj₀⟩ := halive
  refine ⟨k, ?_, hk⟩
  by_cases h : j₀ = k
  · exact h ▸ hj₀
  · cases (hk j₀ h).symm.trans hj₀

/-- A block of a block-valid partial assignment that is neither all-neutral nor alive has a unique
coordinate fixed to `!b₀`, with every other coordinate fixed to `b₀`. -/
theorem IsBlockValid.eq_some_not_of_not_allNeutral_not_alive {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ)
    {i : Fin r} (hneut : ¬ IsAllNeutral b₀ σ i) (halive : ¬ IsAliveBlock σ i) :
    ∃ k : Fin m, σ (i, k) = some (!b₀) ∧ ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀ := by
  obtain ⟨k, hk⟩ := hσ i
  refine ⟨k, ?_, hk⟩
  cases hval : σ (i, k) with
  | none => exact absurd ⟨k, hval⟩ halive
  | some c =>
    cases b₀ <;> cases c
    · exfalso
      apply hneut
      intro j
      by_cases hj : j = k
      · exact hj ▸ hval
      · exact hk j hj
    · rfl
    · rfl
    · exfalso
      apply hneut
      intro j
      by_cases hj : j = k
      · exact hj ▸ hval
      · exact hk j hj

/-! ### Single-block decomposition and product weight sums -/

private def singleBlock {m : ℕ} (b₀ : Bool) : Option (Fin m × Bool) → PartialAssignment (Fin m)
  | none => fun _ => some b₀
  | some (k, a) => Function.update (fun _ => some b₀) k (if a then none else some (!b₀))

private def ofCode {r m : ℕ} (b₀ : Bool) (f : Fin r → Option (Fin m × Bool)) :
    PartialAssignment (Fin r × Fin m) :=
  fun p => singleBlock b₀ (f p.1) p.2

private def codeWeight {m : ℕ} (Q : ℕ) : Option (Fin m × Bool) → ℕ
  | some (_, true) => 1
  | _ => Q

private theorem singleBlock_injective {m : ℕ} (b₀ : Bool) :
    Function.Injective (singleBlock (m := m) b₀) := by
  rintro (_ | ⟨k₁, a₁⟩) (_ | ⟨k₂, a₂⟩) h
  · rfl
  · exact absurd (congrFun h k₂) (by cases a₂ <;> cases b₀ <;> simp [singleBlock])
  · exact absurd (congrFun h k₁) (by cases a₁ <;> cases b₀ <;> simp [singleBlock])
  · have h1 := congrFun h k₁
    by_cases hk : k₁ = k₂
    · subst hk
      cases a₁ <;> cases a₂ <;> cases b₀ <;> simp [singleBlock] at h1 ⊢
    · cases a₁ <;> cases b₀ <;> simp [singleBlock, Function.update_of_ne hk] at h1

private theorem isAliveBlock_ofCode {r m : ℕ} {b₀ : Bool}
    (f : Fin r → Option (Fin m × Bool)) (i : Fin r) :
    IsAliveBlock (ofCode b₀ f) i ↔ (f i).any Prod.snd = true := by
  simp only [IsAliveBlock, ofCode]
  rcases f i with _ | ⟨k, _ | _⟩
  · simp [singleBlock]
  · simp only [singleBlock, Bool.false_eq_true, ↓reduceIte, Function.update_apply,
      Option.any_some, iff_false, not_exists]
    exact fun x => by split_ifs <;> simp
  · simp [singleBlock, Function.update_apply]

private theorem isAllNeutral_ofCode {r m : ℕ} {b₀ : Bool}
    (f : Fin r → Option (Fin m × Bool)) (i : Fin r) :
    IsAllNeutral b₀ (ofCode b₀ f) i ↔ f i = none := by
  simp only [IsAllNeutral, ofCode]
  rcases f i with _ | ⟨k, _ | _⟩
  · simp [singleBlock]
  · simp only [singleBlock, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_false, not_forall]
    exact ⟨k, by cases b₀ <;> simp⟩
  · simp only [singleBlock, ↓reduceIte, reduceCtorEq, iff_false, not_forall]
    exact ⟨k, by simp⟩

private theorem sum_codeWeight {m Q : ℕ} :
    ∑ c : Option (Fin m × Bool), codeWeight Q c = m + m * Q + Q := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, codeWeight, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem sum_blockWeight_subset_eq {r m Q : ℕ} (b₀ : Bool) (hm : 1 ≤ m)
    (S : Finset (Fin r))
    (P : PartialAssignment (Fin r × Fin m) → Prop) [DecidablePred P]
    (q : Option (Fin m × Bool) → Prop) [DecidablePred q]
    (hPq : ∀ f, P (ofCode b₀ f) ↔ ∀ i ∈ S, q (f i)) :
    (m + m * Q + Q) ^ #S * ∑ σ ∈ (blockValidFinset b₀ r m).filter P, blockWeight Q σ =
      (∑ c : Option (Fin m × Bool), if q c then codeWeight Q c else 0) ^ #S *
        (m + m * Q + Q) ^ r := by
  have hmem (f : Fin r → Option (Fin m × Bool)) : ofCode b₀ f ∈ blockValidFinset b₀ r m :=
    mem_blockValidFinset.2 fun i => by
      rcases h : f i with _ | ⟨k, a⟩
      · exact ⟨⟨0, hm⟩, fun _ _ => by simp [ofCode, singleBlock, h]⟩
      · exact ⟨k, fun j hj => by simp [ofCode, singleBlock, h, Function.update_of_ne hj]⟩
  have hsurj (σ : PartialAssignment (Fin r × Fin m)) (hσ : σ ∈ blockValidFinset b₀ r m) :
      ∃ f, ∃ (_ : f ∈ (univ : Finset (Fin r → Option (Fin m × Bool)))), ofCode b₀ f = σ := by
    have hrow (i : Fin r) : ∃ c, ∀ j : Fin m, singleBlock b₀ c j = σ (i, j) := by
      obtain ⟨k, hk⟩ := mem_blockValidFinset.1 hσ i
      cases hval : σ (i, k) with
      | none => exact ⟨some (k, true), fun j => by
          by_cases hj : j = k <;> simp [singleBlock, hj, hval, hk]⟩
      | some c =>
        by_cases hc : c = b₀
        · exact ⟨none, fun j => by grind [singleBlock]⟩
        · exact ⟨some (k, false), fun j => by
            by_cases hj : j = k
            · subst hj
              cases b₀ <;> cases c <;> simp [singleBlock, hval] at hc ⊢
            · simp [singleBlock, Function.update_of_ne hj, hk j hj]⟩
    exact ⟨fun i => (hrow i).choose, mem_univ _, funext fun p => (hrow p.1).choose_spec p.2⟩
  have hw (f : Fin r → Option (Fin m × Bool)) :
      blockWeight Q (ofCode b₀ f) = ∏ i : Fin r, codeWeight Q (f i) := by
    rw [blockWeight, (mem_blockValidFinset.1 (hmem f)).card_free_eq_card_alive,
      show (∏ i : Fin r, codeWeight Q (f i)) = ∏ i : Fin r, if (f i).any Prod.snd then 1 else Q from
        prod_congr rfl fun i _ => by rcases f i with _ | ⟨_, _ | _⟩ <;> rfl,
      prod_ite, prod_const_one, one_mul, prod_const,
      filter_congr fun i _ => isAliveBlock_ofCode f i]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
      (fun i => (f i).any Prod.snd = true)
    simp only [card_univ, Fintype.card_fin] at hc
    exact congrArg (Q ^ ·) (by omega)
  have hsum : ∑ σ ∈ (blockValidFinset b₀ r m).filter P, blockWeight Q σ =
      ∏ i : Fin r, if i ∈ S then ∑ c, if q c then codeWeight Q c else 0 else m + m * Q + Q := by
    rw [sum_filter]
    trans ∑ f : Fin r → Option (Fin m × Bool),
        if ∀ i ∈ S, q (f i) then ∏ i, codeWeight Q (f i) else 0
    · refine (sum_bij (s := (univ : Finset (Fin r → Option (Fin m × Bool))))
        (fun f _ => ofCode b₀ f) (fun f _ => hmem f)
        (fun _ _ _ _ h => funext fun i =>
          singleBlock_injective b₀ (funext fun j => congrFun h (i, j)))
        hsurj fun f _ => by simp only [hPq f, hw f]).symm
    · trans ∏ i : Fin r, ∑ c : Option (Fin m × Bool),
          if i ∈ S → q c then codeWeight Q c else 0
      · rw [Fintype.prod_sum]
        refine sum_congr rfl fun f _ => ?_
        split_ifs with h
        · exact (prod_congr rfl fun i _ => by simp only [eq_true (h i), ↓reduceIte]).symm
        · push Not at h
          obtain ⟨i, hiS, hqi⟩ := h
          exact (prod_eq_zero (mem_univ i) (by simp only [hiS, true_implies, hqi, ↓reduceIte])).symm
      · exact prod_congr rfl fun i _ => by
          by_cases hi : i ∈ S <;>
            simp only [hi, true_implies, false_implies, ↓reduceIte, sum_codeWeight]
  rw [hsum, prod_ite, prod_const, prod_const]
  have hcardS : #{i ∈ (univ : Finset (Fin r)) | i ∈ S} = #S := by simp
  rw [hcardS, mul_left_comm, ← pow_add, ← hcardS, card_filter_add_card_filter_not, card_univ,
    Fintype.card_fin]

/-- **Partition function of the block-projection distribution**: the total weight of all
block-valid partial assignments on `Fin r × Fin m` is `(m + m * Q + Q) ^ r`. -/
theorem sum_blockWeight_blockValidFinset {r m Q : ℕ} (b₀ : Bool) (hm : 1 ≤ m) :
    ∑ σ ∈ blockValidFinset b₀ r m, blockWeight Q σ = (m + m * Q + Q) ^ r := by
  simpa only [card_empty, pow_zero, one_mul, filter_true] using
    sum_blockWeight_subset_eq (Q := Q) b₀ hm (∅ : Finset (Fin r)) (fun _ => True) (fun _ => True)
      fun _ => by simp

/-! ### Lifting block restrictions along an embedding -/

/-- Lift a partial assignment `σ` on `Fin r × Fin m` along `emb : Fin r × Fin m ↪ Fin n` onto the
free coordinates of an existing partial assignment `ρ`. -/
@[expose] noncomputable def liftBlock {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m)) :
    PartialAssignment (Fin n) :=
  Function.extend emb σ ρ

/-- On an embedded coordinate `emb ij`, `liftBlock ρ emb σ` evaluates to `σ ij`. -/
@[simp] theorem liftBlock_apply_emb {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m))
    (ij : Fin r × Fin m) :
    liftBlock ρ emb σ (emb ij) = σ ij :=
  emb.injective.extend_apply σ ρ ij

/-- Outside the range of `emb`, `liftBlock ρ emb σ` agrees with `ρ`. -/
theorem liftBlock_apply_notMem {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m))
    {i : Fin n} (hi : ∀ ij, emb ij ≠ i) :
    liftBlock ρ emb σ i = ρ i :=
  Function.extend_apply' σ ρ i (not_exists.2 hi)

/-- Whenever every embedded coordinate is free in `ρ`, `liftBlock ρ emb σ` extends `ρ`. -/
theorem extends_liftBlock {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hsub : ∀ ij, emb ij ∈ ρ.free)
    (σ : PartialAssignment (Fin r × Fin m)) :
    (liftBlock ρ emb σ).Extends ρ := fun i b hi => by
  by_cases h : ∃ ij, emb ij = i
  · obtain ⟨ij, rfl⟩ := h
    have := PartialAssignment.mem_free.1 (hsub ij)
    grind
  · rw [liftBlock_apply_notMem ρ emb σ (not_exists.1 h), hi]

/-- When `emb` surjects onto `ρ.free`, the free coordinates of `liftBlock ρ emb σ` are exactly the
image of `σ.free` under `emb`. -/
theorem free_liftBlock {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (σ : PartialAssignment (Fin r × Fin m)) :
    (liftBlock ρ emb σ).free = σ.free.image emb := by
  ext i
  simp only [PartialAssignment.mem_free, mem_image]
  by_cases h : ∃ ij, emb ij = i
  · obtain ⟨ij, rfl⟩ := h
    simp [emb.injective.eq_iff]
  · rw [liftBlock_apply_notMem ρ emb σ (not_exists.1 h)]
    refine ⟨fun hi => ?_, fun ⟨ij, _, hij⟩ => absurd ⟨ij, hij⟩ h⟩
    have ⟨ij, _, hij⟩ := mem_image.1 (hfree ▸ PartialAssignment.mem_free.2 hi)
    exact absurd ⟨ij, hij⟩ h

/-- Filling `liftBlock ρ emb σ` with `y` agrees at `emb ij` with filling `σ` with `y ∘ emb`. -/
theorem fill_liftBlock_apply_emb {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m))
    (y : BitString n) (ij : Fin r × Fin m) :
    (liftBlock ρ emb σ).fill y (emb ij) = σ.fill (y ∘ emb) ij := by
  simp only [PartialAssignment.fill, liftBlock_apply_emb, Function.comp_apply]

/-- Pull back a literal on `Fin n` along `emb : Fin r × Fin m ↪ Fin n`, dropping literals outside
the range of `emb`. -/
private noncomputable def pullbackLit {n r m : ℕ} (emb : Fin r × Fin m ↪ Fin n)
    (l : Fin n × Bool) : Option ((Fin r × Fin m) × Bool) :=
  Function.extend emb (fun ij => some (ij, l.2)) (fun _ => none) l.1

private theorem pullbackLit_eq_some_iff {n r m : ℕ} {emb : Fin r × Fin m ↪ Fin n}
    {l : Fin n × Bool} {l' : (Fin r × Fin m) × Bool} :
    pullbackLit emb l = some l' ↔ emb l'.1 = l.1 ∧ l'.2 = l.2 := by
  by_cases hex : ∃ ij, emb ij = l.1
  · obtain ⟨ij, hij⟩ := hex
    rw [pullbackLit, ← hij, emb.injective.extend_apply]
    simp only [Option.some.injEq, Prod.ext_iff, emb.injective.eq_iff]
    grind
  · rw [pullbackLit, Function.extend_apply' _ _ _ hex]
    grind

/-- Pull back a term on `Fin n` to `Fin r × Fin m` under `ρ` and `emb`, dropping terms already
falsified by `ρ` and erasing literals already satisfied by `ρ`. -/
private noncomputable def pullbackTerm {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (t : Term (Fin n)) : Option (Term (Fin r × Fin m)) :=
  if t.FalsifiedBy ρ then none else some (t.filterMap (pullbackLit emb))

/-- Pull back a DNF on `Fin n` to `Fin r × Fin m` under `ρ` and `emb`. -/
private noncomputable def pullbackDNF {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (D : DNF (Fin n)) : DNF (Fin r × Fin m) :=
  D.filterMap (pullbackTerm ρ emb)

private theorem eval_pullbackTerm_iff {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    {t : Term (Fin n)} {t' : Term (Fin r × Fin m)} (ht' : pullbackTerm ρ emb t = some t')
    (σ : PartialAssignment (Fin r × Fin m)) (y : BitString n) :
    Term.eval (σ.fill (y ∘ emb)) t' = true ↔ Term.eval ((liftBlock ρ emb σ).fill y) t = true := by
  have hext : (liftBlock ρ emb σ).Extends ρ :=
    extends_liftBlock (fun ij => hfree ▸ mem_image_of_mem emb (mem_univ ij)) σ
  unfold pullbackTerm at ht'
  split_ifs at ht' with hfals
  obtain rfl := Option.some.inj ht'
  simp only [Term.eval_eq_true_iff, List.mem_filterMap, pullbackLit_eq_some_iff]
  refine ⟨fun ht'eval l hl => ?_, fun hteval ⟨ij, b⟩ ⟨l, hl, hfst, hsnd⟩ =>
    hsnd ▸ (fill_liftBlock_apply_emb ρ emb σ y ij).symm ▸ hfst ▸ hteval l hl⟩
  by_cases h : ∃ ij, emb ij = l.1
  · obtain ⟨ij, hij⟩ := h
    exact (hij ▸ fill_liftBlock_apply_emb ρ emb σ y ij).symm ▸ ht'eval (ij, l.2) ⟨l, hl, hij, rfl⟩
  · cases hρ : ρ l.1 with
    | none =>
      obtain ⟨ij, _, hij⟩ := mem_image.1 (hfree ▸ PartialAssignment.mem_free.2 hρ)
      exact absurd ⟨ij, hij⟩ h
    | some c =>
      rw [PartialAssignment.fill_of_eq_some (hext l.1 c hρ)]
      by_contra hne
      have hcn : c = !l.2 := by
        revert hne
        cases c <;> cases l.2 <;> decide
      exact hfals ⟨l, hl, hcn ▸ hρ⟩

/-! ### Properties of Razborov's encoding and the block-projection switching lemma -/

/-- The finite set of Razborov path codes of length `s` over term width `k`. -/
private def codeFinset (k s : ℕ) : Finset (List (ℕ × Bool × Bool)) :=
  (Fintype.piFinset fun _ : Fin s => range k ×ˢ (univ : Finset (Bool × Bool))).image List.ofFn

/-- **Block-projection switching lemma** (weighted counting version). If every term of a DNF `F`
on `Fin r × Fin m` has at most `k` literals and reads each variable once, then the weighted sum of
block-valid restrictions leaving `F` with decision tree complexity at least `s` is at most
`((4 * k) / Q) ^ s` times the partition function `(m + m * Q + Q) ^ r` [Hastad1986],
[Razborov1995], [Jukna2012]. -/
theorem pow_mul_sum_blockWeight_dnf_le {r m k s Q : ℕ} (b₀ : Bool)
    {F : DNF (Fin r × Fin m)} (hk : ∀ t ∈ F, t.length ≤ k)
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) :
    Q ^ s * ∑ σ ∈ (blockValidFinset b₀ r m).filter
        (fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F),
          blockWeight Q σ ≤
      (4 * k) ^ s * (m + m * Q + Q) ^ r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · by_cases hrs : r = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := hrs
      simp only [pow_zero, one_mul, mul_one, blockWeight, Nat.zero_sub, sum_const, smul_eq_mul]
      exact (card_le_univ _).trans_eq <| card_univ.trans <|
        Fintype.card_eq_one_iff.2 ⟨fun p => p.1.elim0, fun f => funext fun p => p.1.elim0⟩
    · have hemp : (blockValidFinset b₀ r 0).filter
          (fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F) = ∅ :=
        filter_eq_empty_iff.2 fun σ hσ hle => by
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · have := complexity_le_depth (f := fun x => DNF.eval (σ.fill x) F)
              (t := .leaf (DNF.eval (σ.fill fun p => p.1.elim0) F))
              fun x => congrArg (fun z => DNF.eval (σ.fill z) F) (funext fun p => p.1.elim0)
            simp only [DecisionTree.depth_leaf] at this
            omega
          · exact ((mem_blockValidFinset.1 hσ) ⟨0, hr⟩).choose.elim0
      rw [hemp, sum_empty, mul_zero]
      exact Nat.zero_le _
  set bad := (blockValidFinset b₀ r m).filter
    fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F
  have hsum_decode : ∀ (A : Finset (PartialAssignment (Fin r × Fin m)))
      (B : Finset (PartialAssignment (Fin r × Fin m) × List (ℕ × Bool × Bool))),
      (∀ σ ∈ A, ∃ p ∈ B, F.decode p.1 p.2 = σ ∧ Q ^ s * blockWeight Q σ = blockWeight Q p.1) →
      ∑ σ ∈ A, Q ^ s * blockWeight Q σ ≤ ∑ p ∈ B, blockWeight Q p.1 := by
    classical
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ _ => sum_empty.trans_le (Nat.zero_le _)
    | insert σ A hσA ih =>
      intro B hB
      obtain ⟨p, hpB, hdec, hwt⟩ := hB σ (mem_insert_self _ _)
      rw [sum_insert hσA, hwt, ← add_sum_erase _ _ hpB]
      exact Nat.add_le_add_left (ih (B.erase p) fun σ' hσ' =>
        let ⟨p', hp'B, hdec', hwt'⟩ := hB σ' (mem_insert_of_mem hσ')
        ⟨p', mem_erase.2 ⟨fun heq => hσA ((hdec.symm.trans (heq ▸ hdec')) ▸ hσ'), hp'B⟩,
          hdec', hwt'⟩) _
  calc Q ^ s * ∑ σ ∈ bad, blockWeight Q σ
      = ∑ σ ∈ bad, Q ^ s * blockWeight Q σ := mul_sum ..
    _ ≤ ∑ p ∈ blockValidFinset b₀ r m ×ˢ codeFinset k s, blockWeight Q p.1 := by
          refine hsum_decode _ _ fun σ hσ => ?_
          obtain ⟨x, hx⟩ : ∃ x, s ≤ F.pathLength σ x := by
            by_contra! hlt
            exact (mem_filter.1 hσ).2.not_gt (DNF.complexity_lt_of_forall_pathLength_lt hlt)
          set p := F.encode s σ x
          have hlen : p.2.length = s := DNF.length_encode hx
          have hfr := (mem_blockValidFinset.1 (mem_filter.1 hσ).1).card_free_le
          have hsfr := hx.trans (DNF.pathLength_le_card_free hnd σ x)
          refine ⟨p, mem_product.2 ⟨mem_blockValidFinset.2
              ((mem_blockValidFinset.1 (mem_filter.1 hσ).1).extends (DNF.encode_extends s σ x)),
            mem_image.2 ⟨fun i => p.2[i.val]'(hlen.symm ▸ i.isLt), Fintype.mem_piFinset.2 fun i =>
              mem_product.2 ⟨mem_range.2 (DNF.fst_lt_of_mem_encode hk s σ x (List.getElem_mem _)),
                mem_univ _⟩, List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp⟩⟩,
            DNF.decode_encode hnd hx, ?_⟩
          simp only [blockWeight, p, DNF.card_free_encode hnd hx, ← pow_add]
          congr 1
          omega
    _ = #(codeFinset k s) * (m + m * Q + Q) ^ r := by
          rw [sum_product]
          simp only [sum_const, smul_eq_mul, ← mul_sum, sum_blockWeight_blockValidFinset b₀ hm]
    _ ≤ (4 * k) ^ s * (m + m * Q + Q) ^ r := Nat.mul_le_mul_right _ <|
          card_image_le.trans_eq <| by
            simp only [Fintype.card_piFinset, card_product, card_range, card_univ,
              Fintype.card_prod,
              Fintype.card_bool, prod_const, Fintype.card_fin]
            congr 1
            ring

/-! ### Single-stage switching for unbounded fan-in programs -/

/-- Switching bound for a single conjunction or disjunction of `(k + 1)`-shallow functions under
`ρ`, lifted along `emb`. -/
private theorem pow_mul_sum_blockWeight_not_shallow_le {n r m k s Q : ℕ}
    {ρ : PartialAssignment (Fin n)} {emb : Fin r × Fin m ↪ Fin n}
    (hfree : ρ.free = univ.image emb) (b₀ : Bool)
    {op : Unbounded.Op} (hop : op ≠ .not) {args : Fin op.arity → BitString n → Bool}
    (hargs : ∀ a, Shallow (k + 1) ρ (args a)) :
    Q ^ s * ∑ σ ∈ (blockValidFinset b₀ r m).filter
        (fun σ => ¬ Shallow s (liftBlock ρ emb σ) fun x =>
          Unbounded.interpretation op fun a => args a x),
          blockWeight Q σ ≤
      (4 * k) ^ s * (m + m * Q + Q) ^ r := by
  obtain ⟨D, b, hD, heval⟩ := Unbounded.exists_dnf_of_shallow hop hargs
  set D' := pullbackDNF ρ emb D
  have hD'mem : ∀ t' ∈ D', ∃ t ∈ D, ¬ t.FalsifiedBy ρ ∧ t' = t.filterMap (pullbackLit emb) :=
    fun t' ht' => by
      obtain ⟨t, ht, hmap⟩ := List.mem_filterMap.1 ht'
      unfold pullbackTerm at hmap
      split_ifs at hmap with h
      exact ⟨t, ht, h, (Option.some.inj hmap).symm⟩
  have hD'len : ∀ t' ∈ D', t'.length ≤ k := fun t' ht' =>
    let ⟨t, ht, _, heq⟩ := hD'mem t' ht'
    (heq ▸ List.length_filterMap_le _ _).trans (Nat.lt_succ_iff.1 (hD t ht).1)
  have hD'nd : ∀ t' ∈ D', (t'.map Prod.fst).Nodup := fun t' ht' => by
    obtain ⟨t, ht, _, rfl⟩ := hD'mem t' ht'
    have hsub_map : ∀ ts : Term (Fin n),
        List.Sublist (((ts.filterMap (pullbackLit emb)).map Prod.fst).map emb) (ts.map Prod.fst) :=
      fun ts => by
        induction ts with
        | nil => exact .slnil
        | cons l ts ih =>
          cases h : pullbackLit emb l with
          | none => simpa [h] using ih.cons l.1
          | some l' => simpa [h, (pullbackLit_eq_some_iff.1 h).1] using ih.cons_cons l.1
    exact ((hD t ht).2.sublist (hsub_map t)).of_map emb
  have hext (σ : PartialAssignment (Fin r × Fin m)) : (liftBlock ρ emb σ).Extends ρ :=
    extends_liftBlock (fun ij => hfree ▸ mem_image_of_mem emb (mem_univ ij)) σ
  refine (Nat.mul_le_mul_left _ (sum_le_sum_of_subset fun σ hσ => ?_)).trans
    (pow_mul_sum_blockWeight_dnf_le b₀ hD'len hD'nd)
  obtain ⟨hval, hdeep⟩ := mem_filter.1 hσ
  refine mem_filter.2 ⟨hval, (not_lt.1 hdeep).trans ?_⟩
  obtain ⟨dt, hdt, hd⟩ := exists_computes_depth_eq_complexity (fun z => DNF.eval (σ.fill z) D')
  have hcomp_eq : DecisionTree.complexity (fun y => DNF.eval ((liftBlock ρ emb σ).fill y) D) =
      DecisionTree.complexity (fun y => Unbounded.interpretation op
        (fun a => args a ((liftBlock ρ emb σ).fill y))) := by
    rw [show (fun y => DNF.eval ((liftBlock ρ emb σ).fill y) D) = (· != b) ∘ fun y =>
          Unbounded.interpretation op (fun a => args a ((liftBlock ρ emb σ).fill y)) from
        funext fun y => by rw [heval _, Function.comp_apply,
          PartialAssignment.fill_fill_of_extends (hext σ)],
      complexity_comp_of_injective (by cases b <;> decide)]
  refine hcomp_eq.symm.trans_le ((complexity_le_depth (t := dt.mapQueries emb) fun y => ?_).trans
    ((depth_mapQueries emb dt).symm ▸ hd.le))
  rw [eval_mapQueries, hdt (y ∘ emb), Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  refine ⟨fun ⟨t', ht', he⟩ => let ⟨t, ht, hm⟩ := List.mem_filterMap.1 ht'
      ⟨t, ht, (eval_pullbackTerm_iff hfree hm σ y).1 he⟩, fun ⟨t, ht, he⟩ => ?_⟩
  have hnf : ¬ t.FalsifiedBy ρ := fun hf =>
    Bool.false_ne_true ((Term.eval_fill_of_falsifiedBy (hf.mono (hext σ)) y).symm.trans he)
  have hm : pullbackTerm ρ emb t = some (t.filterMap (pullbackLit emb)) := by
    simp only [pullbackTerm, hnf, ↓reduceIte]
  exact ⟨_, List.mem_filterMap.2 ⟨t, ht, hm⟩, (eval_pullbackTerm_iff hfree hm σ y).2 he⟩

/-- Weight bound for the circuit-collapse bad event at depth `j + 1`. -/
private theorem sum_blockWeight_not_shallow_stage_le {n g r m k s j Q : ℕ}
    {p : Program Unbounded.signature n g} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (b₀ : Bool) (hk : 1 ≤ k) (hks : k + 1 ≤ s)
    (hgood : ∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow (k + 1) ρ fun x => p.eval Unbounded.interpretation x idx)
    (hQ : 16 * k ≤ Q)
    (hsize : #{idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1} ≤
      2 ^ s) :
    4 * ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ =>
        ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
          ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
          blockWeight Q σ ≤
      (m + m * Q + Q) ^ r := by
  set T : Finset (Fin g) :=
    {idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1}
  set E := (blockValidFinset b₀ r m).filter fun σ =>
    ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
    ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx
  set E_idx := fun idx => (blockValidFinset b₀ r m).filter fun σ =>
    ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx
  have hs : 2 ≤ s := by omega
  have hle : ∑ σ ∈ E, blockWeight Q σ ≤ ∑ idx ∈ T, ∑ σ ∈ E_idx idx, blockWeight Q σ := by
    simp only [E, E_idx, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun σ _ => ?_
    split_ifs with h
    · obtain ⟨idx₀, hidx₀, hdeep⟩ := h
      have hext := extends_liftBlock (fun ij => hfree ▸ mem_image_of_mem emb (mem_univ ij)) σ
      have ⟨idx, hidxT, hdeep'⟩ : ∃ idx ∈ T, ¬ Shallow s (liftBlock ρ emb σ)
          (fun x => p.eval Unbounded.interpretation x idx) := by
        by_contra! hall
        exact hdeep (Unbounded.shallow_trace_of_forall_ne_not hs (j := j + 1)
          (fun idx hop hidx => if hle' : p.depthsWith Unbounded.andOrCost idx ≤ j then
            ((hgood idx hle').of_le hks).mono hext
          else hall idx (mem_filter.2 ⟨mem_univ _, hop, by omega⟩)) (.gate idx₀) hidx₀)
      exact le_trans (by simp only [hdeep', not_false_eq_true, ↓reduceIte, le_refl])
        (single_le_sum (fun _ _ => Nat.zero_le _) hidxT)
    · exact Nat.zero_le _
  have hQpow : Q ^ s * ∑ σ ∈ E, blockWeight Q σ ≤ #T * (4 * k) ^ s * (m + m * Q + Q) ^ r :=
    (Nat.mul_le_mul_left _ hle).trans <| (mul_sum ..).trans_le <|
      (sum_le_sum fun idx hidx => by
        obtain ⟨hop, hdk⟩ := (mem_filter.1 hidx).2
        simp_rw [E_idx, ← p.lines_eval Unbounded.interpretation _ idx]
        refine pow_mul_sum_blockWeight_not_shallow_le hfree b₀ hop fun a =>
          Unbounded.shallow_trace_of_forall_ne_not (by omega) (fun idx' _ => hgood idx') _ ?_
        have hlt := p.wireDepthsWith_lines_add_le Unbounded.andOrCost idx a
        rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
        omega).trans_eq (by rw [sum_const, smul_eq_mul, mul_assoc])
  have h4T : 4 * (#T * (4 * k) ^ s) ≤ Q ^ s :=
    (Nat.mul_le_mul ((show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hs)
      (Nat.mul_le_mul_right _ hsize)).trans <|
      (show 2 ^ s * (2 ^ s * (4 * k) ^ s) = (16 * k) ^ s by
        rw [← mul_assoc, ← mul_pow, ← mul_pow]
        congr 1
        ring).trans_le (Nat.pow_le_pow_left hQ s)
  exact Nat.le_of_mul_le_mul_left
    ((show Q ^ s * (4 * ∑ σ ∈ E, blockWeight Q σ) =
        4 * (Q ^ s * ∑ σ ∈ E, blockWeight Q σ) by ring) ▸
      (Nat.mul_le_mul_left 4 hQpow).trans
        ((show 4 * (#T * (4 * k) ^ s * (m + m * Q + Q) ^ r) =
            4 * (#T * (4 * k) ^ s) * (m + m * Q + Q) ^ r by ring) ▸
          Nat.mul_le_mul_right _ h4T))
    (pow_pos (by omega : 0 < Q) s)

/-- **All-in-one single-stage block-projection lemma** for unbounded fan-in programs.
Given a restriction `ρ` whose free coordinates are indexed by `emb : Fin r × Fin m ↪ Fin n` such
that every gate of `p` of AND/OR depth at most `j` is `(k + 1)`-shallow under `ρ`, and given `R`
groups `G a ⊆ Fin r` of size `2 * Q * b` with `1 ≤ k`, `k + 1 ≤ s`, `16 * k ≤ Q`, at most `2 ^ s`
AND/OR gates at depth `j + 1`, `4 * r ≤ m`, and `4 * R < 2 ^ b`, there exists a block-valid
restriction `σ` such that:

1. No block is all-neutral under `σ`.
2. Every group `G a` contains at least one alive block.
3. Every gate of `p` of AND/OR depth at most `j + 1` is `s`-shallow under `liftBlock ρ emb σ`. -/
theorem exists_blockValid_stage {n g r m k s j Q R b : ℕ}
    {p : Program Unbounded.signature n g} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (b₀ : Bool) (hk : 1 ≤ k) (hks : k + 1 ≤ s)
    {G : Fin R → Finset (Fin r)} (hG : ∀ a, #(G a) = 2 * Q * b)
    (hgood : ∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow (k + 1) ρ fun x => p.eval Unbounded.interpretation x idx)
    (hQ : 16 * k ≤ Q)
    (hsize : #{idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1} ≤
      2 ^ s)
    (hm : 4 * r ≤ m) (hb : 4 * R < 2 ^ b) :
    ∃ σ : PartialAssignment (Fin r × Fin m),
      IsBlockValid b₀ σ ∧
      (∀ i : Fin r, ¬ IsAllNeutral b₀ σ i) ∧
      (∀ a : Fin R, ∃ i ∈ G a, IsAliveBlock σ i) ∧
      (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 →
        Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx) := by
  have hQ1 : 1 ≤ Q := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨fun p => p.1.elim0, fun i => i.elim0, fun i => i.elim0, fun a => ?_, fun idx _ => ?_⟩
    · have := Fin.pos a
      have h0 : 2 * Q * b = 0 := (hG a).symm.trans (by simp [eq_empty_of_isEmpty (G a)])
      rw [show b = 0 by nlinarith only [h0, hQ1]] at hb
      omega
    · refine (complexity_le_depth (t := .leaf (p.eval Unbounded.interpretation
        ((liftBlock ρ emb fun p => p.1.elim0).fill fun _ => false) idx)) fun x =>
        congrArg (fun z => p.eval Unbounded.interpretation z idx) <| funext fun i => by
          cases hval : liftBlock ρ emb (fun p => p.1.elim0) i with
          | some c => simp [PartialAssignment.fill_of_eq_some hval]
          | none => exact (mem_image.1
              (free_liftBlock hfree _ ▸ PartialAssignment.mem_free.2 hval)).choose.1.elim0).trans_lt
        ((DecisionTree.depth_leaf _).symm ▸ (by omega : 0 < s))
  have hm1 : 1 ≤ m := by omega
  set Z := (m + m * Q + Q) ^ r
  have hZpos : 0 < Z := pow_pos (by omega) r
  have hunion_bd {ι : Type} [Fintype ι] (P : ι → PartialAssignment (Fin r × Fin m) → Prop)
      [∀ a, DecidablePred (P a)] [DecidablePred fun σ => ∃ a, P a σ] (C B : ℕ)
      (hP : ∀ a, C * ∑ σ ∈ (blockValidFinset b₀ r m).filter (P a), blockWeight Q σ = B) :
      C * ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ => ∃ a, P a σ), blockWeight Q σ ≤
        Fintype.card ι * B := by
    refine (Nat.mul_le_mul_left C
      (?_ : _ ≤ ∑ a, ∑ σ ∈ (blockValidFinset b₀ r m).filter (P a), blockWeight Q σ)).trans_eq ?_
    · simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun σ _ => ?_
      split_ifs with h
      · obtain ⟨a, ha⟩ := h
        simpa only [ha, ↓reduceIte] using single_le_sum
          (f := fun a => if P a σ then blockWeight Q σ else 0) (fun _ _ => Nat.zero_le _)
          (mem_univ a)
      · exact Nat.zero_le _
    · rw [mul_sum]
      simp [hP]
  set S_circ := ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ =>
      ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
        ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
      blockWeight Q σ
  set S_all := ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ => ∃ i : Fin r, IsAllNeutral b₀ σ i),
      blockWeight Q σ
  set S_surv := ∑ σ ∈ (blockValidFinset b₀ r m).filter
      (fun σ => ∃ a : Fin R, ∀ i ∈ G a, ¬ IsAliveBlock σ i), blockWeight Q σ
  have hW_circ : 4 * S_circ ≤ Z :=
    sum_blockWeight_not_shallow_stage_le hfree b₀ hk hks hgood hQ hsize
  have hW_all : 4 * S_all < Z := by
    have hsum : (m + m * Q + Q) * S_all ≤ r * (Q * Z) := by
      simpa only [Fintype.card_fin] using hunion_bd (ι := Fin r) (fun i σ => IsAllNeutral b₀ σ i)
        (m + m * Q + Q) (Q * Z) fun i => by
          simpa only [card_singleton, pow_one, show (∑ c : Option (Fin m × Bool),
              if c = none then codeWeight Q c else 0) = Q by simp [codeWeight]] using
            sum_blockWeight_subset_eq (Q := Q) b₀ hm1 {i} (fun σ => IsAllNeutral b₀ σ i) (· = none)
              fun f => by simp only [mem_singleton, forall_eq, isAllNeutral_ofCode]
    have hcoeff : 4 * (r * Q) < m + m * Q + Q := by nlinarith only [hm, hm1, hQ1]
    exact Nat.lt_of_mul_lt_mul_left (a := m + m * Q + Q) (by nlinarith only [hsum, hcoeff, hZpos])
  have hW_surv : 4 * S_surv < Z := by
    set gSize := 2 * Q * b
    have hdead :
        (∑ c : Option (Fin m × Bool), if ¬ c.any Prod.snd = true then codeWeight Q c else 0) =
        (m + 1) * Q := by
      simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Option.any_none,
        Option.any_some, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte,
        codeWeight, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hsum : (m + m * Q + Q) ^ gSize * S_surv ≤ R * (((m + 1) * Q) ^ gSize * Z) := by
      simpa only [Fintype.card_fin] using hunion_bd (ι := Fin R)
        (fun a σ => ∀ i ∈ G a, ¬ IsAliveBlock σ i)
        ((m + m * Q + Q) ^ gSize) (((m + 1) * Q) ^ gSize * Z) fun a => by
          simpa only [hG a, hdead] using
            sum_blockWeight_subset_eq (Q := Q) b₀ hm1 (G a) (fun σ => ∀ i ∈ G a, ¬ IsAliveBlock σ i)
              (fun c => ¬ c.any Prod.snd = true) fun f => by simp only [isAliveBlock_ofCode]
    have hbern : ∀ n, ((m + 1) * Q) ^ n * ((m + 1) * Q + (n + 1) * m) ≤
        (m + m * Q + Q) ^ (n + 1) := fun n => by
      set A := (m + 1) * Q
      rw [show m + m * Q + Q = A + m by ring]
      induction n with
      | zero => simp only [pow_zero, one_mul, zero_add, pow_one, le_refl]
      | succ n ih =>
        rw [pow_succ (A + m), mul_add ((A + m) ^ (n + 1)), pow_succ A]
        exact (show A ^ n * A * (A + (n + 1 + 1) * m) =
            A ^ n * (A + (n + 1) * m) * A + A ^ n * A * m by ring).trans_le
          (Nat.add_le_add (Nat.mul_le_mul_right A ih)
            (Nat.mul_le_mul_right m
              (pow_succ A n ▸ Nat.pow_le_pow_left (Nat.le_add_right A m) (n + 1))))
    have hbase : 2 * ((m + 1) * Q) ^ (2 * Q) ≤ (m + m * Q + Q) ^ (2 * Q) := by
      have hN : 2 * Q - 1 + 1 = 2 * Q := by omega
      rw [← hN, pow_succ ((m + 1) * Q), mul_left_comm]
      exact (Nat.mul_le_mul_left _ (by nlinarith only [hm1, hQ1, hN])).trans (hbern (2 * Q - 1))
    have hcoeff : 4 * R * ((m + 1) * Q) ^ gSize < (m + m * Q + Q) ^ gSize :=
      (Nat.mul_lt_mul_of_pos_right hb (pow_pos (by positivity) gSize)).trans_le <| by
        rw [show gSize = 2 * Q * b from rfl, pow_mul ((m + 1) * Q),
          pow_mul (m + m * Q + Q), ← mul_pow]
        exact Nat.pow_le_pow_left hbase b
    exact Nat.lt_of_mul_lt_mul_left (a := (m + m * Q + Q) ^ gSize)
      (by nlinarith only [hsum, hcoeff, hZpos])
  by_contra! hall
  have hle : Z ≤ S_circ + S_all + S_surv := by
    dsimp only [Z, S_circ, S_all, S_surv]
    rw [← sum_blockWeight_blockValidFinset (Q := Q) b₀ hm1]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun σ hσ => ?_
    have := hall σ (mem_blockValidFinset.1 hσ)
    split_ifs <;> grind
  omega

end Cslib.Circuits.Boolean.Sipser
