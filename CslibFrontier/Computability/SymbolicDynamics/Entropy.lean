/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.WithBot

import Mathlib.Analysis.Subadditive

/-!
# Topological Entropy of Two-Sided Subshifts

Defines the block count `Subshift.blockCount` and topological entropy
`Subshift.topEntropy : Subshift A → WithBot ℝ` (taking `⊥` for the empty subshift, matching
[Lind and Marcus, Definition 4.1.1][LindMarcus1995] and avoiding `Real.log 0 = 0` degeneracy).
Convergence of `(log |B_n(X)|) / n` to `topEntropy X` is established via Mathlib's Fekete lemma
(`Subadditive.tendsto_lim`).

## Main definitions

* `Cslib.SymbolicDynamics.Subshift.blockCount`: cardinality `|B_n(X)|` of length-`n` blocks.
* `Cslib.SymbolicDynamics.Subshift.topEntropy`: topological entropy in `WithBot ℝ`.

## Main results

* `Cslib.SymbolicDynamics.Subshift.tendsto_log_blockCount_div`: Fekete convergence of
  `Real.log (X.blockCount n) / n` to `X.topEntropy` for nonempty subshifts over finite alphabets.
* `Cslib.SymbolicDynamics.ShiftEquiv.topEntropy_eq`: topological entropy is a conjugacy invariant.
* `Cslib.SymbolicDynamics.Subshift.topEntropy_fullShift`: `h(A^ℤ) = log |A|`.
* `Cslib.SymbolicDynamics.Subshift.topEntropy_union`: `h(X ∪ Y) = max (h(X)) (h(Y))`.
* `Cslib.SymbolicDynamics.Subshift.eventually_blockCount_le_exp`,
  `Cslib.SymbolicDynamics.Subshift.eventually_exp_le_blockCount`: asymptotic exponential bounds
  from strict entropy inequalities.

## References

* [D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*][LindMarcus1995]
-/

public section

namespace Cslib.SymbolicDynamics

namespace Subshift

variable {A B : Type*}

/-- The number `|B_n(X)|` of length-`n` blocks occurring in a subshift `X` over a finite
alphabet `A`. -/
-- Finiteness restricts the public domain; `Nat.card` itself does not require it.
@[nolint unusedArguments]
noncomputable def blockCount [Finite A] (X : Subshift A) (n : ℕ) : ℕ :=
  Nat.card (X.blocks n)

theorem blockCount_eq_card [Finite A] (X : Subshift A) (n : ℕ) :
    X.blockCount n = Nat.card (X.blocks n) := by rfl

theorem card_toFinset_blocks [Finite A] (X : Subshift A) (n : ℕ) :
    (X.blocks_finite n).toFinset.card = X.blockCount n := by
  classical
  have hfin := X.blocks_finite n
  have heq : Nat.card (X.blocks n) = Nat.card hfin.toFinset :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => (Set.Finite.mem_toFinset hfin).symm)
  rw [blockCount_eq_card, heq, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem blockCount_pos_of_nonempty [Finite A] {X : Subshift A}
    (hX : (X : Set (ℤ → A)).Nonempty) (n : ℕ) : 0 < X.blockCount n := by
  have _ : Finite (X.blocks n) := (X.blocks_finite n).to_subtype
  rcases hX with ⟨x, hx⟩
  have _ : Nonempty (X.blocks n) :=
    ⟨⟨block x 0 n, X.block_mem_language hx 0 n, length_block _ _ _⟩⟩
  exact Nat.card_pos

theorem blockCount_eq_zero_of_empty [Finite A] {X : Subshift A}
    (hX : (X : Set (ℤ → A)) = ∅) (n : ℕ) :
    X.blockCount n = 0 := by
  have hempty : X.blocks n = ∅ := by
    ext w
    simp only [blocks, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw _
    rcases hw with ⟨x, hx, _⟩
    have : x ∈ (∅ : Set (ℤ → A)) := hX ▸ hx
    exact this
  simp [blockCount, hempty]

theorem blockCount_le_pow [Finite A] (X : Subshift A) (n : ℕ) :
    X.blockCount n ≤ (Nat.card A) ^ n := by
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Finite (X.blocks n) := (X.blocks_finite n).to_subtype
  let f : X.blocks n → (Fin n → A) := fun w k => w.val[k.val]'(w.property.right.symm ▸ k.isLt)
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    apply Subtype.ext
    apply List.ext_getElem (w₁.property.right.trans w₂.property.right.symm)
    intro k hk₁ _
    have := congrFun h ⟨k, w₁.property.right ▸ hk₁⟩
    simpa [f] using this
  calc X.blockCount n
      ≤ Nat.card (Fin n → A) := Nat.card_le_card_of_injective f hf
    _ = (Nat.card A) ^ n := by simp [Nat.card_eq_fintype_card]

theorem blockCount_add_le [Finite A] (X : Subshift A) (m n : ℕ) :
    X.blockCount (m + n) ≤ X.blockCount m * X.blockCount n := by
  have _ : Finite (X.blocks m) := (X.blocks_finite m).to_subtype
  have _ : Finite (X.blocks n) := (X.blocks_finite n).to_subtype
  let split : X.blocks (m + n) → X.blocks m × X.blocks n := fun w =>
    (⟨w.val.take m, X.mem_language_of_infix (List.take_prefix m w.val).isInfix w.property.left,
        by simp [w.property.right]⟩,
     ⟨w.val.drop m, X.mem_language_of_infix (List.drop_suffix m w.val).isInfix w.property.left,
        by simp [w.property.right]⟩)
  have hinj : Function.Injective split := by
    intro w₁ w₂ h
    apply Subtype.ext
    have h1 : w₁.val.take m = w₂.val.take m := congrArg (fun p => p.fst.val) h
    have h2 : w₁.val.drop m = w₂.val.drop m := congrArg (fun p => p.snd.val) h
    rw [← List.take_append_drop m w₁.val, ← List.take_append_drop m w₂.val, h1, h2]
  calc X.blockCount (m + n)
      ≤ Nat.card (X.blocks m × X.blocks n) := Nat.card_le_card_of_injective split hinj
    _ = X.blockCount m * X.blockCount n := Nat.card_prod _ _

theorem blockCount_mono [Finite A] {X Y : Subshift A}
    (hXY : (X : Set (ℤ → A)) ⊆ (Y : Set (ℤ → A))) (n : ℕ) :
    X.blockCount n ≤ Y.blockCount n := by
  have _ : Finite (Y.blocks n) := (Y.blocks_finite n).to_subtype
  let incl : X.blocks n → Y.blocks n := fun w =>
    ⟨w.val, by rcases w.property.left with ⟨x, hx, hocc⟩; exact ⟨x, hXY hx, hocc⟩, w.property.right⟩
  exact Nat.card_le_card_of_injective incl fun _ _ h => Subtype.ext (congrArg (fun z => z.val) h)

theorem blockCount_le_of_le [Finite A] (X : Subshift A) {m n : ℕ} (hmn : m ≤ n) :
    X.blockCount m ≤ X.blockCount n := by
  have _ : Finite (X.blocks n) := (X.blocks_finite n).to_subtype
  have hex : ∀ w : X.blocks m, ∃ w' : X.blocks n, w'.val.take m = w.val := fun w => by
    rcases X.mem_language_iff.mp w.property.left with ⟨y, hy, hy0⟩
    refine ⟨⟨block y 0 n, X.block_mem_language hy 0 n, length_block _ _ _⟩, ?_⟩
    rw [block_take, Nat.min_eq_left hmn]
    rwa [w.property.right] at hy0
  choose ext hext using hex
  rw [blockCount_eq_card, blockCount_eq_card]
  refine Nat.card_le_card_of_injective ext fun w₁ w₂ heq => Subtype.ext ?_
  rw [← hext w₁, ← hext w₂, heq]

theorem leastPeriodCount_le_blockCount [Finite A] (X : Subshift A) (q : ℕ) :
    X.leastPeriodCount q ≤ X.blockCount q := by
  rw [leastPeriodCount_eq_card, blockCount_eq_card]
  have _ : Finite (X.blocks q) := (X.blocks_finite q).to_subtype
  let f : {x : ℤ → A // x ∈ X ∧ HasLeastPeriod x q} → X.blocks q :=
    fun x => ⟨block x.val 0 q, X.block_mem_language x.property.left 0 q, length_block _ _ _⟩
  refine Nat.card_le_card_of_injective f fun x₁ x₂ heq => Subtype.ext ?_
  exact isPeriodic_eq_of_block_eq x₁.property.right.left x₂.property.right.left 0
    (congrArg (fun w => w.val) heq)

theorem blockCount_le_card_of_finite [Finite A] {X : Subshift A}
    (hfin : (X : Set (ℤ → A)).Finite) (n : ℕ) :
    X.blockCount n ≤ Nat.card X := by
  have _ : Finite X := hfin.to_subtype
  have hex : ∀ w : X.blocks n, ∃ x : X, block x.val 0 n = w.val := fun w => by
    rcases (X.mem_language_iff).mp w.property.left with ⟨x, hx, h0⟩
    exact ⟨⟨x, hx⟩, by simpa [w.property.right] using h0⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro w₁ w₂ h
    apply Subtype.ext
    rw [← hg w₁, ← hg w₂, h]
  exact Nat.card_le_card_of_injective g hinj

theorem blockCount_fullShift [Finite A] [Nonempty A] (n : ℕ) :
    (fullShift A).blockCount n = (Nat.card A) ^ n := by
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Finite ((fullShift A).blocks n) := ((fullShift A).blocks_finite n).to_subtype
  let a₀ : A := Classical.arbitrary A
  let toFn : (fullShift A).blocks n → (Fin n → A) :=
    fun w k => w.val[k.val]'(w.property.right.symm ▸ k.isLt)
  let ofFn : (Fin n → A) → (fullShift A).blocks n := fun f =>
    ⟨List.ofFn f,
      ⟨fun i => if h : 0 ≤ i ∧ i < n then f ⟨i.toNat, by omega⟩ else a₀, mem_fullShift _,
        0, by
          apply List.ext_getElem
          · simp
          · intro k hk₁ _
            have hk : k < n := by simpa using hk₁
            simp [hk]⟩,
      by simp⟩
  have hbij : Function.Bijective toFn := by
    refine ⟨fun w₁ w₂ h => ?_, fun f => ⟨ofFn f, ?_⟩⟩
    · apply Subtype.ext
      apply List.ext_getElem (w₁.property.right.trans w₂.property.right.symm)
      intro k hk₁ _
      simpa [toFn] using congrFun h ⟨k, w₁.property.right ▸ hk₁⟩
    · funext k; simp [toFn, ofFn]
  calc (fullShift A).blockCount n
      = Nat.card (Fin n → A) := Nat.card_congr (Equiv.ofBijective toFn hbij)
    _ = (Nat.card A) ^ n := by simp [Nat.card_eq_fintype_card]

theorem blockCount_union_le [Finite A] (X Y : Subshift A) (n : ℕ) :
    (X.union Y).blockCount n ≤ X.blockCount n + Y.blockCount n := by
  classical
  have hsub : (X.union Y).blocks n = X.blocks n ∪ Y.blocks n := by
    ext w
    simp only [blocks, language_union, Set.mem_ofPred_eq, Set.mem_union]
    change (w ∈ X.language ∨ w ∈ Y.language) ∧ w.length = n ↔ _
    exact or_and_right
  have hXfin : (X.blocks n).Finite := X.blocks_finite n
  have hYfin : (Y.blocks n).Finite := Y.blocks_finite n
  have hUfin : ((X.union Y).blocks n).Finite := (X.union Y).blocks_finite n
  have hfin_eq : hUfin.toFinset = hXfin.toFinset ∪ hYfin.toFinset := by
    ext w
    simp [hsub]
  have hcard : ∀ {S : Set (List A)} (hS : S.Finite), Nat.card S = hS.toFinset.card :=
    fun {S} hS => by
    have heq : Nat.card S = Nat.card hS.toFinset :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w => (Set.Finite.mem_toFinset hS).symm)
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [blockCount, blockCount, blockCount, hcard hUfin, hcard hXfin, hcard hYfin, hfin_eq]
  exact Finset.card_union_le _ _

open Classical in
/-- Topological entropy of a subshift `X` over a finite alphabet `A`, taking `⊥` (`-∞`) on the
empty subshift and `inf_{n ≥ 1} (log |B_n(X)|) / n = lim_{n → ∞} (log |B_n(X)|) / n` on nonempty
subshifts ([Lind and Marcus, Definition 4.1.1][LindMarcus1995]). -/
noncomputable def topEntropy [Finite A] (X : Subshift A) : WithBot ℝ :=
  if (X : Set (ℤ → A)).Nonempty then
    ((sInf ((fun n : ℕ => Real.log (X.blockCount n) / n) '' Set.Ici 1) : ℝ) : WithBot ℝ)
  else
    ⊥

theorem topEntropy_eq_bot_iff [Finite A] (X : Subshift A) :
    X.topEntropy = ⊥ ↔ (X : Set (ℤ → A)) = ∅ := by
  classical
  unfold topEntropy
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

theorem topEntropy_of_nonempty [Finite A] {X : Subshift A} (hX : (X : Set (ℤ → A)).Nonempty) :
    X.topEntropy =
      ((sInf ((fun n : ℕ => Real.log (X.blockCount n) / n) '' Set.Ici 1) : ℝ) : WithBot ℝ) := by
  classical
  simp [topEntropy, hX]

private theorem subadditive_log_blockCount [Finite A] {X : Subshift A}
    (hX : (X : Set (ℤ → A)).Nonempty) :
    Subadditive (fun n : ℕ => Real.log (X.blockCount n)) := by
  intro m n
  have hm : (0 : ℝ) < X.blockCount m := Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX m)
  have hn : (0 : ℝ) < X.blockCount n := Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX n)
  have hmn : (0 : ℝ) < X.blockCount (m + n) :=
    Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX (m + n))
  rw [← Real.log_mul hm.ne' hn.ne']
  exact Real.log_le_log hmn (by exact_mod_cast X.blockCount_add_le m n)

private theorem bddBelow_log_blockCount_div [Finite A] {X : Subshift A}
    (hX : (X : Set (ℤ → A)).Nonempty) :
    BddBelow (Set.range fun n : ℕ => Real.log (X.blockCount n) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : (1 : ℝ) ≤ X.blockCount n := by exact_mod_cast X.blockCount_pos_of_nonempty hX n
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)

/-- Fekete convergence for topological entropy: for any nonempty subshift `X` over a finite
alphabet, `Real.log (X.blockCount n) / n` converges to the real value of `X.topEntropy`. -/
theorem tendsto_log_blockCount_div [Finite A] {X : Subshift A}
    (hX : (X : Set (ℤ → A)).Nonempty) :
    ∃ r : ℝ, X.topEntropy = (r : WithBot ℝ) ∧
      Filter.Tendsto (fun n : ℕ => Real.log (X.blockCount n) / n) Filter.atTop (nhds r) := by
  have hsub := subadditive_log_blockCount hX
  have hbdd := bddBelow_log_blockCount_div hX
  refine ⟨hsub.lim, ?_, hsub.tendsto_lim hbdd⟩
  rw [topEntropy_of_nonempty hX, Subadditive.lim]

theorem topEntropy_eq_of_tendsto [Finite A] {X : Subshift A}
    (hX : (X : Set (ℤ → A)).Nonempty) {r : ℝ}
    (ht : Filter.Tendsto (fun n : ℕ => Real.log (X.blockCount n) / n) Filter.atTop (nhds r)) :
    X.topEntropy = (r : WithBot ℝ) := by
  rcases tendsto_log_blockCount_div hX with ⟨r', hr', ht'⟩
  rw [hr', tendsto_nhds_unique ht' ht]

theorem topEntropy_nonneg [Finite A] {X : Subshift A} (hX : (X : Set (ℤ → A)).Nonempty) :
    ((0 : ℝ) : WithBot ℝ) ≤ X.topEntropy := by
  rcases tendsto_log_blockCount_div hX with ⟨r, hr, ht⟩
  rw [hr, WithBot.coe_le_coe]
  exact ge_of_tendsto' ht fun n =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast X.blockCount_pos_of_nonempty hX n))
      (Nat.cast_nonneg n)

theorem topEntropy_le_log_card [Finite A] (X : Subshift A) :
    X.topEntropy ≤ ((Real.log (Nat.card A) : ℝ) : WithBot ℝ) := by
  by_cases hX : (X : Set (ℤ → A)).Nonempty
  · rcases tendsto_log_blockCount_div hX with ⟨r, hr, ht⟩
    rw [hr, WithBot.coe_le_coe]
    refine le_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbc : (0 : ℝ) < X.blockCount n := Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX n)
    have hle : Real.log (X.blockCount n) ≤ n * Real.log (Nat.card A) := by
      calc Real.log (X.blockCount n)
          ≤ Real.log (((Nat.card A : ℝ)) ^ n) :=
            Real.log_le_log hbc (by exact_mod_cast X.blockCount_le_pow n)
        _ = n * Real.log (Nat.card A) := Real.log_pow _ n
    exact (div_le_iff₀ hpos).mpr (by linarith)
  · rw [(topEntropy_eq_bot_iff X).mpr (Set.not_nonempty_iff_eq_empty.mp hX)]
    exact bot_le

theorem topEntropy_mono [Finite A] {X Y : Subshift A}
    (hXY : (X : Set (ℤ → A)) ⊆ (Y : Set (ℤ → A))) :
    X.topEntropy ≤ Y.topEntropy := by
  by_cases hX : (X : Set (ℤ → A)).Nonempty
  · have hY : (Y : Set (ℤ → A)).Nonempty := hX.mono hXY
    rcases tendsto_log_blockCount_div hX with ⟨rX, hrX, htX⟩
    rcases tendsto_log_blockCount_div hY with ⟨rY, hrY, htY⟩
    rw [hrX, hrY, WithBot.coe_le_coe]
    refine le_of_tendsto_of_tendsto htX htY ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < X.blockCount n := Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX n)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hpos (by exact_mod_cast blockCount_mono hXY n)) (Nat.cast_nonneg n)
  · have hbot : X.topEntropy = ⊥ :=
      (topEntropy_eq_bot_iff X).mpr (Set.not_nonempty_iff_eq_empty.mp hX)
    rw [hbot]
    exact bot_le

theorem blockCount_image_le [Finite A] [Finite B] {X : Subshift A} {Y : Subshift B}
    (f : ShiftHom X Y) :
    ∃ C : ℕ, ∀ n : ℕ, f.image.blockCount n ≤ X.blockCount (n + C) := by
  rcases f.isSlidingBlockCode with ⟨m, a, hrule⟩
  refine ⟨m + a, fun n => ?_⟩
  have _ : Finite (X.blocks (n + (m + a))) := (X.blocks_finite _).to_subtype
  have hpre : ∀ w : f.image.blocks n, ∃ u : X.blocks (n + (m + a)),
      ∀ x : X, block x.val (-(m : ℤ)) (n + (m + a)) = u.val → block (f x).val 0 n = w.val := by
    intro w
    rcases (f.image.mem_language_iff).mp w.property.left with ⟨y, hy, hy0⟩
    rcases f.mem_image.mp hy with ⟨x, hfx⟩
    refine ⟨⟨block x.val (-(m : ℤ)) (n + (m + a)), X.block_mem_language x.property _ _,
      length_block _ _ _⟩, fun x' hx' => ?_⟩
    rw [← hy0, w.property.right, ← hfx, block_eq_iff]
    intro k hk
    rw [zero_add]
    apply hrule x' x (k : ℤ) (k : ℤ)
    rw [block_eq_iff]
    intro r hr
    have h1 := (block_eq_iff x'.val x.val (-(m : ℤ)) (-(m : ℤ)) (n + (m + a))).mp hx'
      (k + r) (by omega)
    have hidx : -(m : ℤ) + ((k + r : ℕ) : ℤ) = (k : ℤ) - m + r := by omega
    rwa [hidx] at h1
  choose g hg using hpre
  have hinj : Function.Injective g := by
    intro w₁ w₂ heq
    apply Subtype.ext
    rcases (X.mem_language_iff).mp (g w₁).property.left with ⟨x, hx, hx0⟩
    let x' : X := X.shiftBySub (m : ℤ) ⟨x, hx⟩
    have hblk : block x'.val (-(m : ℤ)) (n + (m + a)) = (g w₁).val := by
      dsimp only [x', Subshift.shiftBySub]
      rw [block_shiftBy, neg_add_cancel]
      simpa [(g w₁).property.right] using hx0
    have h1 := hg w₁ x' hblk
    have h2 := hg w₂ x' (hblk.trans (congrArg Subtype.val heq))
    exact h1.symm.trans h2
  exact Nat.card_le_card_of_injective g hinj

theorem topEntropy_image_le [Finite A] [Finite B] {X : Subshift A} {Y : Subshift B}
    (f : ShiftHom X Y) : f.image.topEntropy ≤ X.topEntropy := by
  by_cases hX : (X : Set (ℤ → A)).Nonempty
  · rcases hX with ⟨x₀, hx₀⟩
    have hIm : (f.image : Set (ℤ → B)).Nonempty :=
      ⟨(f ⟨x₀, hx₀⟩).val, f.mem_image.mpr ⟨⟨x₀, hx₀⟩, rfl⟩⟩
    rcases tendsto_log_blockCount_div (X := X) ⟨x₀, hx₀⟩ with ⟨rX, hrX, htX⟩
    rcases blockCount_image_le f with ⟨C, hC⟩
    rw [topEntropy_of_nonempty hIm, hrX, WithBot.coe_le_coe]
    have hbdd : BddBelow ((fun n : ℕ => Real.log (f.image.blockCount n) / n) '' Set.Ici 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, _, rfl⟩
      refine div_nonneg ?_ (Nat.cast_nonneg n)
      rcases Nat.eq_zero_or_pos (f.image.blockCount n) with h0 | hpos
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast hpos)
    have hshift : Filter.Tendsto (fun n : ℕ => Real.log (X.blockCount (n + C)) / (n + C))
        Filter.atTop (nhds rX) := by
      have := htX.comp (Filter.tendsto_add_atTop_nat C)
      simpa [Function.comp_def, Nat.cast_add] using this
    have hratio : Filter.Tendsto (fun n : ℕ => ((n + C : ℕ) : ℝ) / n) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (C : ℝ) / n) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_add, add_div, div_self hn0]
    have hprod : Filter.Tendsto
        (fun n : ℕ => (Real.log (X.blockCount (n + C)) / (n + C)) * (((n + C : ℕ) : ℝ) / n))
        Filter.atTop (nhds (rX * 1)) := hshift.mul hratio
    rw [mul_one] at hprod
    refine ge_of_tendsto hprod ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnc0 : ((n + C : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Real.log (f.image.blockCount n) ≤ Real.log (X.blockCount (n + C)) := by
      rcases Nat.eq_zero_or_pos (f.image.blockCount n) with h0 | hpos
      · simp only [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast X.blockCount_pos_of_nonempty ⟨x₀, hx₀⟩ (n + C))
      · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hC n)
    have hsimp : Real.log (X.blockCount (n + C)) / (n + C) * (((n + C : ℕ) : ℝ) / n) =
        Real.log (X.blockCount (n + C)) / n := by
      rw [Nat.cast_add] at hnc0 ⊢
      field_simp [hnc0, hn0.ne']
    rw [hsimp]
    exact (csInf_le hbdd ⟨n, hn, rfl⟩).trans (div_le_div_of_nonneg_right hlog hn0.le)
  · have hbot : f.image.topEntropy = ⊥ := by
      rw [topEntropy_eq_bot_iff]
      ext y
      simp only [SetLike.mem_coe, ShiftHom.mem_image, Set.mem_empty_iff_false, iff_false,
        not_exists]
      intro x
      exact (hX ⟨x.val, x.property⟩).elim
    rw [hbot]
    exact bot_le

/-- Topological entropy is invariant under topological conjugacy. -/
theorem _root_.Cslib.SymbolicDynamics.ShiftEquiv.topEntropy_eq [Finite A] [Finite B]
    {X : Subshift A} {Y : Subshift B} (e : ShiftEquiv X Y) :
    X.topEntropy = Y.topEntropy := by
  have him : e.toFun.image = Y := by
    ext y
    rw [e.toFun.mem_image]
    constructor
    · rintro ⟨x, rfl⟩; exact (e.toFun x).property
    · intro hy; exact ⟨e.invFun ⟨y, hy⟩, congrArg Subtype.val (e.right_inv ⟨y, hy⟩)⟩
  have him' : e.invFun.image = X := by
    ext x
    rw [e.invFun.mem_image]
    constructor
    · rintro ⟨y, rfl⟩; exact (e.invFun y).property
    · intro hx; exact ⟨e.toFun ⟨x, hx⟩, congrArg Subtype.val (e.left_inv ⟨x, hx⟩)⟩
  exact le_antisymm
    (him' ▸ topEntropy_image_le e.invFun)
    (him ▸ topEntropy_image_le e.toFun)

theorem topEntropy_le_of_injective [Finite A] [Finite B] {X : Subshift A} {Y : Subshift B}
    {f : ShiftHom X Y} (hinj : Function.Injective f) : X.topEntropy ≤ Y.topEntropy := by
  rcases f.exists_equiv_image_of_injective hinj with ⟨e⟩
  rw [e.topEntropy_eq]
  exact topEntropy_mono f.image_subset

theorem topEntropy_fullShift [Finite A] [Nonempty A] :
    (fullShift A).topEntropy = ((Real.log (Nat.card A) : ℝ) : WithBot ℝ) := by
  have hne : ((fullShift A) : Set (ℤ → A)).Nonempty :=
    ⟨fun _ => Classical.arbitrary A, mem_fullShift _⟩
  refine topEntropy_eq_of_tendsto hne ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [blockCount_fullShift, Nat.cast_pow, Real.log_pow, mul_div_cancel_left₀ _ hn0]

theorem topEntropy_of_finite [Finite A] {X : Subshift A}
    (hX : (X : Set (ℤ → A)).Nonempty) (hfin : (X : Set (ℤ → A)).Finite) :
    X.topEntropy = ((0 : ℝ) : WithBot ℝ) := by
  rcases tendsto_log_blockCount_div hX with ⟨r, hr, ht⟩
  have hr0 : 0 ≤ r := by
    have := topEntropy_nonneg hX
    rwa [hr, WithBot.coe_le_coe] at this
  have hrle : r ≤ 0 := by
    have h0 : Filter.Tendsto (fun n : ℕ => Real.log (Nat.card X) / n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine le_of_tendsto_of_tendsto ht h0 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < X.blockCount n := Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX n)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hpos (by exact_mod_cast X.blockCount_le_card_of_finite hfin n))
      (Nat.cast_nonneg n)
  rw [hr, le_antisymm hrle hr0]

theorem topEntropy_union [Finite A] (X Y : Subshift A) :
    (X.union Y).topEntropy = max X.topEntropy Y.topEntropy := by
  have hsubX : (X : Set (ℤ → A)) ⊆ (X.union Y : Set (ℤ → A)) := fun _ hx =>
    Subshift.mem_union.mpr (Or.inl hx)
  have hsubY : (Y : Set (ℤ → A)) ⊆ (X.union Y : Set (ℤ → A)) := fun _ hy =>
    Subshift.mem_union.mpr (Or.inr hy)
  have hge : max X.topEntropy Y.topEntropy ≤ (X.union Y).topEntropy :=
    max_le (topEntropy_mono hsubX) (topEntropy_mono hsubY)
  refine le_antisymm ?_ hge
  by_cases hX : (X : Set (ℤ → A)).Nonempty
  · by_cases hY : (Y : Set (ℤ → A)).Nonempty
    · have hXY : ((X.union Y) : Set (ℤ → A)).Nonempty := hX.mono hsubX
      rcases tendsto_log_blockCount_div hX with ⟨rX, hrX, htX⟩
      rcases tendsto_log_blockCount_div hY with ⟨rY, hrY, htY⟩
      rcases tendsto_log_blockCount_div hXY with ⟨rU, hrU, htU⟩
      rw [hrU, hrX, hrY, ← WithBot.coe_max, WithBot.coe_le_coe]
      have hmax : Filter.Tendsto
          (fun n : ℕ => Real.log 2 / n + max (Real.log (X.blockCount n) / n)
            (Real.log (Y.blockCount n) / n))
          Filter.atTop (nhds (0 + max rX rY)) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (htX.max htY)
      rw [zero_add] at hmax
      refine le_of_tendsto_of_tendsto htU hmax ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hposU : (0 : ℝ) < (X.union Y).blockCount n :=
        Nat.cast_pos.mpr ((X.union Y).blockCount_pos_of_nonempty hXY n)
      have hle2 : ((X.union Y).blockCount n : ℝ) ≤
          2 * (max (X.blockCount n) (Y.blockCount n) : ℕ) := by
        have h1 : (X.union Y).blockCount n ≤ X.blockCount n + Y.blockCount n :=
          blockCount_union_le X Y n
        have h2 : X.blockCount n + Y.blockCount n ≤
            2 * max (X.blockCount n) (Y.blockCount n) := by omega
        exact_mod_cast h1.trans h2
      have hmaxpos : (0 : ℝ) < (max (X.blockCount n) (Y.blockCount n) : ℕ) := by
        exact_mod_cast lt_of_lt_of_le (X.blockCount_pos_of_nonempty hX n) (le_max_left _ _)
      have hlog : Real.log ((X.union Y).blockCount n) ≤
          Real.log 2 + Real.log (max (X.blockCount n) (Y.blockCount n) : ℕ) := by
        rw [← Real.log_mul (by norm_num) hmaxpos.ne']
        exact Real.log_le_log hposU hle2
      have hlogmax : Real.log (max (X.blockCount n) (Y.blockCount n) : ℕ) / n =
          max (Real.log (X.blockCount n) / n) (Real.log (Y.blockCount n) / n) := by
        rcases le_total (X.blockCount n) (Y.blockCount n) with h | h
        · rw [max_eq_right h, max_eq_right]
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX n))
              (by exact_mod_cast h)) hn0.le
        · rw [max_eq_left h, max_eq_left]
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr (Y.blockCount_pos_of_nonempty hY n))
              (by exact_mod_cast h)) hn0.le
      calc Real.log ((X.union Y).blockCount n) / n
          ≤ (Real.log 2 + Real.log (max (X.blockCount n) (Y.blockCount n) : ℕ)) / n :=
            div_le_div_of_nonneg_right hlog hn0.le
        _ = Real.log 2 / n + Real.log (max (X.blockCount n) (Y.blockCount n) : ℕ) / n :=
            add_div _ _ _
        _ = Real.log 2 / n + max (Real.log (X.blockCount n) / n)
              (Real.log (Y.blockCount n) / n) := by rw [hlogmax]
    · have heq : X.union Y = X := by
        ext x
        simp only [mem_union]
        exact ⟨fun h => h.elim id fun hxY => (hY ⟨x, hxY⟩).elim, Or.inl⟩
      rw [heq]
      exact le_max_left _ _
  · have heq : X.union Y = Y := by
      ext x
      simp only [mem_union]
      exact ⟨fun h => h.elim (fun hxX => (hX ⟨x, hxX⟩).elim) id, Or.inr⟩
    rw [heq]
    exact le_max_right _ _

/-- If `X.topEntropy < r` (for real `r`), then eventually `|B_n(X)| ≤ exp (r * n)`. -/
theorem eventually_blockCount_le_exp [Finite A] {X : Subshift A} {r : ℝ}
    (hr : X.topEntropy < (r : WithBot ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, (X.blockCount n : ℝ) ≤ Real.exp (r * n) := by
  by_cases hX : (X : Set (ℤ → A)).Nonempty
  · rcases tendsto_log_blockCount_div hX with ⟨h, hh, ht⟩
    rw [hh, WithBot.coe_lt_coe] at hr
    filter_upwards [ht.eventually (gt_mem_nhds hr), Filter.eventually_ge_atTop 1] with n hn h1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log (X.blockCount n) ≤ r * n := ((div_lt_iff₀ hn0).mp hn).le
    have hpos : (0 : ℝ) < X.blockCount n := Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX n)
    calc (X.blockCount n : ℝ)
        = Real.exp (Real.log (X.blockCount n)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (r * n) := Real.exp_le_exp.mpr hlog
  · have hE : (X : Set (ℤ → A)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hX
    filter_upwards with n
    rw [blockCount_eq_zero_of_empty hE n, Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- If `r < X.topEntropy` (for real `r`), then eventually `exp (r * n) ≤ |B_n(X)|`. -/
theorem eventually_exp_le_blockCount [Finite A] {X : Subshift A} {r : ℝ}
    (hr : (r : WithBot ℝ) < X.topEntropy) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.exp (r * n) ≤ (X.blockCount n : ℝ) := by
  have hX : (X : Set (ℤ → A)).Nonempty := by
    by_contra h
    have hbot := (topEntropy_eq_bot_iff X).mpr (Set.not_nonempty_iff_eq_empty.mp h)
    rw [hbot] at hr
    exact not_lt_bot hr
  rcases tendsto_log_blockCount_div hX with ⟨h, hh, ht⟩
  rw [hh, WithBot.coe_lt_coe] at hr
  filter_upwards [ht.eventually (lt_mem_nhds hr), Filter.eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : r * n ≤ Real.log (X.blockCount n) := ((lt_div_iff₀ hn0).mp hn).le
  have hpos : (0 : ℝ) < X.blockCount n := Nat.cast_pos.mpr (X.blockCount_pos_of_nonempty hX n)
  calc Real.exp (r * n)
      ≤ Real.exp (Real.log (X.blockCount n)) := Real.exp_le_exp.mpr hlog
    _ = (X.blockCount n : ℝ) := Real.exp_log hpos

end Subshift

end Cslib.SymbolicDynamics
