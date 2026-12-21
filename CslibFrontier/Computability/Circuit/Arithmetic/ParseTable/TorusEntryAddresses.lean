/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PublicTorusPins
import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Addressing the shared words and fresh draws of a public torus entry

Each axis contributes a block of fresh digits. The comparison word comes last.
The two basis indices and the exponent words are read from memory. The layout
keeps the number and order of draws independent of the chosen addresses.

## Main results

* `TorusEntryAddresses.choices_layout` recovers the choice tape in draw order.
* `TorusEntryAddresses.packed_read_bounds` places every read in the reserved prefix.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable
open Cslib.Encoding Turing.MultiTapeTM Cslib.WordRAM.GuessFrame PublicTorusLayout

/-- Location of a fresh torus digit or a final comparison digit in the public entry. -/
abbrev TorusDrawBit (c b k : ℕ) := (Fin c × Fin b × Fin k) ⊕ Fin k

/-- Physical addresses of the shared little-endian entry words in the caller's prefix. -/
structure TorusEntryAddresses (c I M A : ℕ) where
  /-- Source basis index. -/
  sourceBasis : Fin A → ℕ
  /-- Target basis index. -/
  targetBasis : Fin A → ℕ
  /-- Shifted source exponent for each axis. -/
  source : Fin c → Fin I → ℕ
  /-- Shifted target exponent for each axis. -/
  target : Fin c → Fin I → ℕ
  /-- Monomial exponent for each axis. -/
  monomial : Fin c → Fin M → ℕ

/-- Shared labels are memory reads. Each torus or comparison label gets its own binary draw. -/
def torusReadOrDraw {c b k : ℕ} : ℕ ⊕ TorusDrawBit c b k → Pin :=
  Sum.elim Pin.read (fun _ => .choose)

/-- Arrange shared exponent and basis-index words beside independently guessed torus digits
and a comparison word, using the same axis order as the entry evaluator. -/
def TorusEntryAddresses.layout {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (b k : ℕ) : PublicTorusLayout (ℕ ⊕ TorusDrawBit c b k) where
  axes := List.ofFn fun l => (axis l, {
    source := List.ofFn (Sum.inl ∘ addr.source l)
    target := List.ofFn (Sum.inl ∘ addr.target l)
    monomial := List.ofFn (Sum.inl ∘ addr.monomial l)
    point := List.ofFn fun d => List.ofFn fun z => .inr (.inl (l, d, z)) })
  source := List.ofFn (Sum.inl ∘ addr.sourceBasis)
  target := List.ofFn (Sum.inl ∘ addr.targetBasis)
  guess := List.ofFn fun z => .inr (.inr z)

private theorem filter_choices_frame {σ : Type*} (source : σ → Pin) (xs : List (σ ⊕ Bool)) :
    (frame xs).filterMap (choiceLabel source) = xs.filterMap (choiceLabel source) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [frame] at ih ⊢
    cases choiceLabel source x <;> simp [choiceLabel, ih, List.filterMap_cons]

private theorem filterMap_ofFn_none {α β : Type*} {n : ℕ} (f : Fin n → α)
    (g : α → Option β) (h : ∀ j, g (f j) = none) : (List.ofFn f).filterMap g = [] :=
  List.filterMap_eq_nil_iff.mpr fun _ hj => let ⟨j, hj⟩ := List.mem_ofFn.mp hj; hj ▸ h j

private theorem filterMap_ofFn_some {α β : Type*} {n : ℕ} (f : Fin n → α)
    (g : α → Option β) (v : Fin n → β) (h : ∀ j, g (f j) = some (v j)) :
    (List.ofFn f).filterMap g = List.ofFn v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.filterMap_cons, h]
    exact congrArg (v 0 :: ·) (ih (fun j => f j.succ) (fun j => v j.succ) (fun j => h j.succ))

/-- The native draw order is lexicographic in axis, prime coordinate and digit, followed
by the digits of the comparison word. -/
private theorem TorusEntryAddresses.choiceLabels_layout {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) :
    ((addr.layout axis b k).choiceLabels fixed torusReadOrDraw) =
      (List.ofFn (fun l : Fin c => (List.ofFn (fun d : Fin b =>
        List.ofFn fun z : Fin k => Sum.inr (Sum.inl (l, d, z)))).flatten)).flatten ++
      List.ofFn (fun z : Fin k => Sum.inr (Sum.inr z)) := by
  have hLit : ∀ x : Bool, choiceLabel (torusReadOrDraw (c := c) (b := b) (k := k)) (.inr x) =
      none := fun _ => rfl
  have hRead (x : ℕ) : choiceLabel (torusReadOrDraw (c := c) (b := b) (k := k))
      (.inl (.inl x)) = none := rfl
  have hDraw : ∀ x : TorusDrawBit c b k,
      choiceLabel torusReadOrDraw (.inl (.inr x)) = some (.inr x) := by
    simp [choiceLabel, torusReadOrDraw]
  simp [PublicTorusLayout.choiceLabels, PublicTorusLayout.pins, TorusEntryAddresses.layout,
    PublicAxisLayout.pins, filter_choices_frame, List.flatMap_def, List.map_ofFn,
    List.filterMap_map, Function.comp_def, filterMap_ofFn_none _ _ (fun _ => hRead _),
    filterMap_ofFn_some _ _ _ (fun _ => hDraw _), hLit]

/-- The lexicographic draw order, with all comparison digits following the torus digits. -/
def torusDrawOrder (c b k : ℕ) : Fin (c * (b * k) + k) ≃ TorusDrawBit c b k :=
  (finSumFinEquiv (m := c * (b * k)) (n := k)).symm.trans
    (Equiv.sumCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)) (Equiv.refl _))

/-- Each geometric guess bit appears at the unique position given by the finite draw order. -/
private theorem TorusEntryAddresses.choiceLabels_eq_order {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) :
    (addr.layout axis b k).choiceLabels fixed torusReadOrDraw =
      List.ofFn (fun j => .inr (torusDrawOrder c b k j)) := by
  rw [addr.choiceLabels_layout]
  simp_rw [← BitString.ofFn_blocksEquiv_symm]
  rw [List.ofFn_add]
  apply congrArg₂ (· ++ ·)
  · apply congrArg List.ofFn
    funext i
    change _ = Sum.inr (torusDrawOrder c b k (Fin.castAdd k i))
    simp [torusDrawOrder, Equiv.sumCongr_apply, Function.comp_def]
  · apply congrArg List.ofFn
    funext i
    simp [torusDrawOrder, Equiv.sumCongr_apply]

/-- The guess clock uses one public bit for each torus digit and comparison digit. -/
theorem TorusEntryAddresses.choiceCount_layout {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) :
    choiceCount ((addr.layout axis b k).nativePins fixed torusReadOrDraw) = c * (b * k) + k := by
  have h := (addr.layout axis b k).length_choices fixed torusReadOrDraw (fun _ => false)
  rw [PublicTorusLayout.choices, addr.choiceLabels_eq_order,
    List.length_map, List.length_ofFn] at h
  exact h.symm

/-- Reading back the native guess word uses the same order at all entries. -/
theorem TorusEntryAddresses.choices_layout {c I M A : ℕ}
    (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
    (fixed : PublicTorusEntry) (b k : ℕ) (v : ℕ ⊕ TorusDrawBit c b k → Bool)
    (bits : Fin (c * (b * k) + k) → Fin 2)
    (hv : ∀ j, v (.inr (torusDrawOrder c b k j)) = decide ((bits j).val = 1)) :
    (addr.layout axis b k).choices fixed torusReadOrDraw v = List.ofFn bits := by
  rw [PublicTorusLayout.choices, addr.choiceLabels_eq_order, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, hv]
  generalize bits j = b'
  fin_cases b' <;> rfl

/-- Allocate contiguous caller words for the two basis indices, then one block per axis
with the shifted source, shifted target, and monomial coordinates in that order. -/
def TorusEntryAddresses.packed (c I M A base : ℕ) : TorusEntryAddresses c I M A where
  sourceBasis j := base + j.val
  targetBasis j := base + A + j.val
  source l j := base + 2 * A + l.val * (2 * I + M) + j.val
  target l j := base + 2 * A + l.val * (2 * I + M) + I + j.val
  monomial l j := base + 2 * A + l.val * (2 * I + M) + 2 * I + j.val

private theorem inl_mem_frame {σ : Type*} (label : σ) (xs : List (σ ⊕ Bool)) :
    Sum.inl label ∈ frame xs ↔ Sum.inl label ∈ xs := by
  simp [frame, List.mem_flatMap]

/-- All reads of the packed native entry occur in one caller interval with the explicit
length `2 * A + c * (2 * I + M)`. Placing the entry reservation immediately afterwards
makes the reader's shared inputs disjoint from all writable scratch. -/
theorem TorusEntryAddresses.packed_read_bounds {c I M A b k : ℕ} (base address : ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry)
    (h : Pin.read address ∈
      ((TorusEntryAddresses.packed c I M A base).layout axis b k).nativePins
        fixed torusReadOrDraw) :
    base ≤ address ∧ address < base + 2 * A + c * (2 * I + M) := by
  unfold PublicTorusLayout.nativePins at h
  obtain ⟨p, hp, hp'⟩ := List.mem_map.mp h
  have hlabel : p = .inl (.inl address) := by
    cases p with
    | inr b => cases hp'
    | inl t =>
      cases t with
      | inl a => simpa [torusReadOrDraw] using hp'
      | inr d => cases hp'
  subst p
  clear h hp'
  simp only [TorusEntryAddresses.layout, PublicTorusLayout.pins, inl_mem_frame,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_ofFn,
    Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
    false_or, or_false] at hp
  rcases hp with ((hAxis | hSrc) | hDst) | hGuess
  · obtain ⟨pair, ⟨l, rfl⟩, hAxis⟩ := hAxis
    simp only [PublicAxisLayout.pins, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_cons, List.not_mem_nil, inl_mem_frame, List.mem_ofFn, reduceCtorEq, and_false,
      exists_false, false_or, or_false] at hAxis
    have hblock : l.val * (2 * I + M) + (2 * I + M) ≤ c * (2 * I + M) := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (2 * I + M) l.isLt
    rcases hAxis with ⟨xs, hxs, q, hq, hEq⟩ | ⟨_, ⟨d, rfl⟩, q, hq, hEq⟩
    · have hread : Sum.inl address ∈ xs := (Sum.inl.inj hEq) ▸ hq
      rcases hxs with rfl | rfl | rfl
      all_goals
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp hread
        simp only [Function.comp_apply, Sum.inl.injEq, packed] at hj
        have hLt := j.isLt
        omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      cases Sum.inl.inj hEq
  · obtain ⟨_, ⟨d, rfl⟩, he⟩ := hSrc
    have hadd : base + d.val = address := Sum.inl.inj he
    have hLt := d.isLt
    omega
  · obtain ⟨_, ⟨d, rfl⟩, he⟩ := hDst
    have hadd : base + A + d.val = address := Sum.inl.inj he
    have hLt := d.isLt
    omega
  · obtain ⟨_, ⟨d, rfl⟩, he⟩ := hGuess
    cases he

end Cslib.Circuits.Arithmetic.ParseTable
