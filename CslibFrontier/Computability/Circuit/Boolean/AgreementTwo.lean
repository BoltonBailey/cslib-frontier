/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Agreement
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Circuit.Formula.RestrictionCount
import CslibFrontier.Foundations.Combinatorics.HalvingCover
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Agreement on two instances

[ChukhinKulikovMihajlinSmal2026], Theorem 1.5 (printed pp. 2, 8–9; PDF pp. 3, 9–10): for any
partial Boolean function `f` on `n` bits, `D(f) ≤ D(Agr₂(f)) + ⌈log₂ n⌉ + 1`
(`partialFormulaDepth_le_agreement_two`), and when `|f⁻¹(0)|, |f⁻¹(1)| ≥ 2`,
`L(f) ≤ 2 n L(Agr₂(f))` (`partialFormulaSize_le_agreement_two`). When both preimages have size at
least `2`, both follow from one construction: `exists_computesPartial_of_agreement_two` turns a
formula `H` for `Agr₂(f)` with depth `d` and `ℓ` leaves into a formula for `f` with depth at most
`d + ⌈log₂ n⌉ + 1` and at most `2 n ℓ` leaves. When a preimage has size at most `1`, a constant or
a single (negated) minterm directly computes `f` in depth at most `⌈log₂ n⌉`, so the depth bound
needs no cardinality hypotheses.

The proof follows the source, which adapts [BeimelBenDanielKushilevitzWeinreb2010], Theorem 4.
If `H` reads only one of its two input blocks, fixing the other block computes `f`. Otherwise
consider the matrix of `H` on `f⁻¹(0) × f⁻¹(1)`. If `H` has `a` leaves in the first block, it has
at most `2 ^ a` distinct rows (`Formula.card_image_eval_piecewise_le`), and similarly for columns.
The halving cover (`Cslib.ForMathlib.Finset.exists_cover_zero_or_one`), applied to one
representative of each distinct row and column, gives one of two things:
* `t ≤ min {n, ℓ}` inputs `v_j ∈ f⁻¹(1)` such that every `x ∈ f⁻¹(0)` has `H(x, v_j) = 0` for
  some `j`; then `⋀_j (H(x, v_j) ∨ EQ_{v_j}(x))` computes `f`;
* or the dual, with `u_j ∈ f⁻¹(0)` and `⋁_j (H(u_j, x) ∧ ¬EQ_{u_j}(x))`.

Each term has depth `max {d, ⌈log₂ n⌉} + 1`. The balanced tree over the terms adds
`⌈log₂ t⌉ ≤ min {d, ⌈log₂ n⌉}`, because `t ≤ ℓ ≤ 2 ^ d`.

`partialFormulaSize` (defined in `PartialKarchmerWigderson`) is the source's `L(f)` for partial
functions; on total functions it is `formulaSize` (`partialFormulaSize_some`).

Three points differ from the source; none changes the theorem on its stated domain.
* The source proves the sharper intermediate bound `L(f) ≤ min {n, ℓ} (ℓ + n)`; the construction
  here records only its consequence `2 n ℓ`, which is the bound Theorem 1.5 states.
* The source bounds the distinct rows by `2 ^ a` for `a` the number of distinct variables of the
  first block that `H` reads. Here `a` is the number of leaves of `H` in that block, counted with
  multiplicity. This is weaker, but still gives `t ≤ a + 1 ≤ ℓ` when `H` reads both blocks.
  The source's degenerate case, where `H` depends on only one string, becomes "`H` has no leaf
  in one block".
* [ChukhinKulikovMihajlinSmal2026], Section 3.1 (printed pp. 6–7; PDF pp. 7–8), counts constant
  leaves in `L(f)`, whereas `partialFormulaSize` uses `Formula.leafSize` (input leaves only). Under
  `|f⁻¹(0)|, |f⁻¹(1)| ≥ 2`, both `f` and `Agr₂(f)` are non-constant, so constant folding
  (`Formula.exists_eval_eq_leafCount_le`) equates the two measures on both sides of Theorem 1.5.

## Main results

* `Cslib.Circuits.Boolean.exists_computesPartial_of_agreement_two`: the construction.
* `Cslib.Circuits.Boolean.partialFormulaDepth_le_agreement_two`: Theorem 1.5, depth.
* `Cslib.Circuits.Boolean.partialFormulaSize_le_agreement_two`: Theorem 1.5, size.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
* [A. Beimel, S. Ben Daniel, E. Kushilevitz and E. Weinreb, *Choosing, Agreeing, and Eliminating
  in Communication Complexity*][BeimelBenDanielKushilevitzWeinreb2010]
-/

public section

namespace Cslib.Circuits

namespace Boolean

open Cslib.BitString Formula
open Cslib.ForMathlib.Finset (exists_cover_zero_or_one)

variable {n : ℕ} {f : BitString n → Option Bool}

/-- The input of a formula on two blocks of `n` bits with `x` in block `i` and `w` in the other. -/
private def place (i : Fin 2) (x w : BitString n) : BitString (2 * n) :=
  blocksEquiv.symm fun j => if j = i then x else w

private theorem block_place (i : Fin 2) (x w : BitString n) (j : Fin 2) :
    block (place i x w) j = if j = i then x else w := by
  simp [place]

private theorem place_swap (x y : BitString n) : place 1 y x = place 0 x y := by
  unfold place
  congr 1
  funext j
  fin_cases j <;> rfl

/-- A formula for `Agr₂(f)` is `b` on two distinct inputs where `f` is `b`. -/
private theorem eval_place {H : Formula signature (2 * n)}
    (hH : H.ComputesPartial (agreement 2 f)) (i : Fin 2) {x w : BitString n} {b : Bool}
    (hxw : x ≠ w) (hx : f x = some b) (hw : f w = some b) :
    H.eval interpretation (place i x w) = b := by
  refine hH _ _ (agreement_eq_some_iff.2 ⟨fun j j' h => ?_, fun j => ?_⟩)
  · simp only [block_place] at h
    by_cases hj : j = i <;> by_cases hj' : j' = i <;> simp only [hj, hj', ite_true, ite_false] at h
    · exact hj.trans hj'.symm
    · exact absurd h hxw
    · exact absurd h.symm hxw
    · fin_cases i <;> fin_cases j <;> fin_cases j' <;> simp_all
  · rw [block_place]
    split_ifs <;> assumption

/-- `H` reading block `i` from its input, with the other block fixed to `w`. -/
private def restrict (H : Formula signature (2 * n)) (i : Fin 2) (w : BitString n) :
    Formula signature n :=
  H.bind fun p => if (finProdFinEquiv.symm p).1 = i then .input (finProdFinEquiv.symm p).2
    else .const (w (finProdFinEquiv.symm p).2)

private theorem eval_restrict (H : Formula signature (2 * n)) (i : Fin 2) (w x : BitString n) :
    (restrict H i w).eval interpretation x = H.eval interpretation (place i x w) := by
  rw [restrict, eval_bind]
  congr 1
  funext p
  simp only [place, blocksEquiv_symm_apply]
  split_ifs <;> simp

private theorem depthWith_restrict_le (H : Formula signature (2 * n)) (i : Fin 2)
    (w : BitString n) : (restrict H i w).depthWith binaryCost ≤ H.depthWith binaryCost := by
  rw [restrict]
  simpa using depthWith_bind_le (c := 0) (fun p => by split_ifs <;> simp) H

private theorem leafSize_restrict_le (H : Formula signature (2 * n)) (i : Fin 2)
    (w : BitString n) : (restrict H i w).leafSize ≤ H.leafSize :=
  leafSize_bind_le (fun p => by split_ifs <;> simp) H

private theorem depthWith_minterm_le (w : BitString n) :
    (minterm w).depthWith binaryCost ≤ Nat.clog 2 n := by
  simpa [minterm] using depthWith_binaryCost_andList_le (d := 0)
    (l := (List.finRange n).map (literal w)) (by simp)

/-- `F`, negated when `c` is `true`. -/
private def negIf (c : Bool) (F : Formula signature n) : Formula signature n :=
  if c then F.not else F

private theorem eval_negIf (c : Bool) (F : Formula signature n) (x : BitString n) :
    (negIf c F).eval interpretation x = (c ^^ F.eval interpretation x) := by
  cases c <;> simp [negIf]

private theorem depthWith_negIf (c : Bool) (F : Formula signature n) :
    (negIf c F).depthWith binaryCost = F.depthWith binaryCost := by
  cases c <;> simp [negIf]

private theorem leafSize_negIf (c : Bool) (F : Formula signature n) :
    (negIf c F).leafSize = F.leafSize := by
  cases c <;> simp [negIf]

/-- The formula of the covering argument for inputs `ws` where `f` is `b`, reading block `i`.
For `b = true` it is `⋀_w (H(x, w) ∨ EQ_w(x))`; for `b = false` it is the dual
`⋁_w (H(w, x) ∧ ¬EQ_w(x))`, written with negations. -/
private def coverFormula (H : Formula signature (2 * n)) (i : Fin 2) (b : Bool)
    (ws : List (BitString n)) : Formula signature n :=
  negIf (!b) (andList (ws.map fun w => (negIf (!b) (restrict H i w)).or (minterm w)))

/-- **The covering formula computes `f`** ([ChukhinKulikovMihajlinSmal2026], proof of
Theorem 1.5): if `f` is `b` on every `w ∈ ws`, and every input where `f` is `!b` has some
`w ∈ ws` where `H` is `!b`, then on inputs where `f` is `b` every term holds by agreement or
equality, and on inputs where `f` is `!b` the covering term fails. -/
private theorem computesPartial_coverFormula {H : Formula signature (2 * n)}
    (hH : H.ComputesPartial (agreement 2 f)) (i : Fin 2) {b : Bool} {ws : List (BitString n)}
    (hws : ∀ w ∈ ws, f w = some b)
    (hcov : ∀ x, f x = some (!b) → ∃ w ∈ ws, H.eval interpretation (place i x w) = !b) :
    (coverFormula H i b ws).ComputesPartial f := by
  intro x c hx
  simp only [coverFormula, eval_negIf, eval_andList, List.all_map, Function.comp_def, eval_or,
    eval_restrict, eval_minterm]
  rcases eq_or_ne c b with rfl | hc
  · suffices ∀ w ∈ ws, H.eval interpretation (place i x w) = c ∨ x = w by
      cases c <;> simpa [List.all_eq_true] using this
    exact fun w hw => by_cases .inr fun hxw => .inl (eval_place hH i hxw hx (hws w hw))
  · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    obtain ⟨w, hw, hHw⟩ := hcov x hx
    have hxw : x ≠ w := fun h =>
      Bool.not_ne_self b (Option.some.inj ((h ▸ hx).symm.trans (hws w hw)))
    have hmem : ∃ w ∈ ws, H.eval interpretation (place i x w) = !b ∧ x ≠ w := ⟨w, hw, hHw, hxw⟩
    cases b <;> simpa [List.all_eq_false] using hmem

private theorem depthWith_coverFormula_le (H : Formula signature (2 * n)) (i : Fin 2) (b : Bool)
    (ws : List (BitString n)) :
    (coverFormula H i b ws).depthWith binaryCost ≤
      max (H.depthWith binaryCost) (Nat.clog 2 n) + 1 + Nat.clog 2 ws.length := by
  rw [coverFormula, depthWith_negIf]
  simpa using depthWith_binaryCost_andList_le (d := max (H.depthWith binaryCost) (Nat.clog 2 n) + 1)
    (l := ws.map fun w => (negIf (!b) (restrict H i w)).or (minterm w)) (by
      simp only [List.mem_map]
      rintro _ ⟨w, -, rfl⟩
      simp only [depthWith_or, depthWith_negIf, binaryCost_or]
      have := depthWith_restrict_le H i w
      have := depthWith_minterm_le w
      omega)

private theorem leafSize_coverFormula_le (H : Formula signature (2 * n)) (i : Fin 2) (b : Bool)
    (ws : List (BitString n)) :
    (coverFormula H i b ws).leafSize ≤ ws.length * (H.leafSize + n) := by
  rw [coverFormula, leafSize_negIf, leafSize_andList]
  refine (List.sum_le_length_nsmul _ (H.leafSize + n) fun L hL => ?_).trans (by simp)
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hL
  obtain ⟨w, -, rfl⟩ := hL
  simp only [leafSize_or, leafSize_negIf, leafSize_minterm]
  have := leafSize_restrict_le H i w
  omega

/-- If `H` reads no bit of block `j ≠ i`, then `H` with block `j` fixed computes `f` on block
`i`: for each input some distinct input with the same value of `f` exists, and `H` cannot see the
difference. -/
private theorem computesPartial_restrict_of_leafSizeIn_eq_zero {H : Formula signature (2 * n)}
    (hH : H.ComputesPartial (agreement 2 f))
    (hcard : ∀ b, 2 ≤ Fintype.card {x // f x = some b}) {i j : Fin 2} (hij : j ≠ i)
    (h0 : H.leafSizeIn (blockBits n j) = 0) (w₀ : BitString n) :
    (restrict H i w₀).ComputesPartial f := by
  intro x b hx
  obtain ⟨⟨w, hw⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (hcard b) ⟨x, hx⟩
  have hxw : x ≠ w := fun h => hne (Subtype.ext h.symm)
  rw [eval_restrict, ← eval_place hH i hxw hx hw]
  refine dependsOn_eval_of_leafSizeIn_eq_zero h0 interpretation fun p hp => ?_
  have hpj : (finProdFinEquiv.symm p).1 ≠ j := by simpa [mem_blockBits] using hp
  have hpi : (finProdFinEquiv.symm p).1 = i := by
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  have hpi' : p.divNat = i := by simpa using hpi
  simp [place, blocksEquiv_symm_apply, hpi']

/-- The row of `x` in block `i`: the values of `H` with `x` in block `i`, as a function of the
other block. -/
private def key (H : Formula signature (2 * n)) (i : Fin 2) (x : BitString n) :
    BitString n → Bool :=
  fun w => H.eval interpretation (place i x w)

/-- `H` has at most `2 ^ a` distinct rows in block `i`, for `a` its leaves in that block. -/
private theorem card_image_key_le (H : Formula signature (2 * n)) (i : Fin 2)
    (S : Finset (BitString n)) : (S.image (key H i)).card ≤ 2 ^ H.leafSizeIn (blockBits n i) := by
  set U := blockBits n i
  have hsplit (x w : BitString n) :
      place i x w = U.piecewise (place i x fun _ => false) (place i (fun _ => false) w) :=
    blocksEquiv.injective <| funext fun j => by
      simp only [blocksEquiv_apply, block_piecewise, block_place, U]
      split_ifs <;> rfl
  refine le_trans (Finset.card_le_card (t := (Finset.univ.image fun z : BitString (2 * n) =>
      fun z' => H.eval interpretation (U.piecewise z z')).image
        fun g w => g (place i (fun _ => false) w)) fun g hg => ?_)
    ((Finset.card_image_le.trans (card_image_eval_piecewise_le interpretation U H)).trans_eq
      (by rw [Fintype.card_bool]))
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
  exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨place i x fun _ => false,
    Finset.mem_univ _, rfl⟩, funext fun w => by simp only [key, hsplit x w]⟩

/-- One representative in `S` of each distinct value of `k` on `S`, chosen with least encoding. -/
private def reps (S : Finset (BitString n)) (k : BitString n → BitString n → Bool) :
    Finset (BitString n) :=
  S.filter fun x => ∀ y ∈ S, k y = k x → (equivFin n x).val ≤ (equivFin n y).val

private theorem reps_subset (S : Finset (BitString n)) (k : BitString n → BitString n → Bool) :
    reps S k ⊆ S :=
  Finset.filter_subset _ S

private theorem exists_mem_reps (S : Finset (BitString n)) (k : BitString n → BitString n → Bool)
    {x : BitString n} (hx : x ∈ S) : ∃ r ∈ reps S k, k r = k x := by
  have hne : (S.filter fun y => k y = k x).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  obtain ⟨r, hr, hmin⟩ :=
    (S.filter fun y => k y = k x).exists_min_image (fun y => (equivFin n y).val) hne
  obtain ⟨hrS, hkr⟩ := Finset.mem_filter.1 hr
  exact ⟨r, Finset.mem_filter.2 ⟨hrS, fun y hy hky =>
    hmin y (Finset.mem_filter.2 ⟨hy, hky.trans hkr⟩)⟩, hkr⟩

private theorem card_reps_le (S : Finset (BitString n)) (k : BitString n → BitString n → Bool) :
    (reps S k).card ≤ (S.image k).card :=
  Finset.card_le_card_of_injOn k (fun _ hr => Finset.mem_image_of_mem k (reps_subset S k hr))
    fun r₁ hr₁ r₂ hr₂ hk => by
      obtain ⟨h₁S, h₁min⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hr₁)
      obtain ⟨h₂S, h₂min⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hr₂)
      exact (equivFin n).injective <| Fin.ext <|
        le_antisymm (h₁min r₂ h₂S hk.symm) (h₂min r₁ h₁S hk)

/-- The final accounting: `t ≤ min {n, ℓ}` covering terms over a formula of depth `d` with
`ℓ ≤ 2 ^ d` leaves give depth `d + ⌈log₂ n⌉ + 1` and at most `2 n ℓ` leaves. -/
private theorem bounds_of_le {d ℓ t : ℕ} (hℓ : ℓ ≤ 2 ^ d) (htn : t ≤ n) (htℓ : t ≤ ℓ) :
    max d (Nat.clog 2 n) + 1 + Nat.clog 2 t ≤ d + Nat.clog 2 n + 1 ∧
      t * (ℓ + n) ≤ 2 * n * ℓ := by
  have h1 : Nat.clog 2 t ≤ Nat.clog 2 n := Nat.clog_mono_right 2 htn
  have h2 : Nat.clog 2 t ≤ d := Nat.clog_le_of_le_pow (htℓ.trans hℓ)
  refine ⟨by omega, ?_⟩
  nlinarith [Nat.mul_le_mul htn (le_refl ℓ), Nat.mul_le_mul htℓ (le_refl n)]

/-- `f⁻¹(b)` as a finset. -/
private theorem card_filter_eq (b : Bool) :
    (Finset.univ.filter fun x => f x = some b).card = Fintype.card {x // f x = some b} :=
  (Fintype.card_subtype _).symm

/-- **[ChukhinKulikovMihajlinSmal2026], Theorem 1.5, for one formula.** Let `f` be a partial
function on `n` bits with `|f⁻¹(0)|, |f⁻¹(1)| ≥ 2`, and let `H` compute `Agr₂(f)`, with
`binaryCost` depth `d` and `ℓ` leaves. Then some formula computing `f` has depth at most
`d + ⌈log₂ n⌉ + 1` and at most `2 n ℓ` leaves. -/
theorem exists_computesPartial_of_agreement_two
    (hT : 2 ≤ Fintype.card {x // f x = some true}) (hF : 2 ≤ Fintype.card {x // f x = some false})
    {H : Formula signature (2 * n)} (hH : H.ComputesPartial (agreement 2 f)) :
    ∃ G : Formula signature n, G.ComputesPartial f ∧
      G.depthWith binaryCost ≤ H.depthWith binaryCost + Nat.clog 2 n + 1 ∧
      G.leafSize ≤ 2 * n * H.leafSize := by
  have hcard (b : Bool) : 2 ≤ Fintype.card {x // f x = some b} := by cases b <;> assumption
  set d := H.depthWith binaryCost
  set ℓ := H.leafSize
  set a := H.leafSizeIn (blockBits n 0)
  set a' := H.leafSizeIn (blockBits n 1)
  have hsum : a + a' ≤ ℓ := by
    simpa [Fin.sum_univ_two] using H.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_blockBits n)
  have hpos : 0 < n := Nat.pos_of_ne_zero fun hn =>
    absurd ((hcard true).trans (Fintype.card_subtype_le _)) (by simp [hn])
  have hdeg (i j : Fin 2) (hij : j ≠ i) (h0 : H.leafSizeIn (blockBits n j) = 0) :
      ∃ G : Formula signature n, G.ComputesPartial f ∧
        G.depthWith binaryCost ≤ d + Nat.clog 2 n + 1 ∧ G.leafSize ≤ 2 * n * ℓ :=
    ⟨restrict H i fun _ => false, computesPartial_restrict_of_leafSizeIn_eq_zero hH hcard hij h0 _,
      (depthWith_restrict_le H i _).trans (by omega),
      (leafSize_restrict_le H i _).trans (by nlinarith)⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact hdeg 1 0 (by decide) ha
  rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · exact hdeg 0 1 (by decide) ha'
  set F0 := Finset.univ.filter fun x => f x = some false
  set F1 := Finset.univ.filter fun x => f x = some true
  have hunion : F0.card + F1.card ≤ 2 ^ n := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun _ _ h0 h1 => by cases h0.symm.trans h1)]
    simpa using Finset.card_le_univ (F0 ∪ F1)
  have hreps (i : Fin 2) (S S' : Finset (BitString n)) (hS : S.card + S'.card ≤ 2 ^ n)
      (hS' : 2 ≤ S'.card) : (reps S (key H i)).card ≤ 2 ^ H.leafSizeIn (blockBits n i) ∧
        (reps S (key H i)).card + 1 ≤ 2 ^ n :=
    ⟨(card_reps_le _ _).trans (card_image_key_le H i S),
      (Nat.add_le_add_right (Finset.card_le_card (reps_subset _ _)) 1).trans (by omega)⟩
  have hR := hreps 0 F0 F1 hunion (card_filter_eq true ▸ hcard true)
  have hC := hreps 1 F1 F0 (by omega) (card_filter_eq false ▸ hcard false)
  have hfinish (i : Fin 2) (b : Bool) (ws : List (BitString n)) {r e : ℕ}
      (hr : r ≤ 2 ^ e ∧ r + 1 ≤ 2 ^ n) (he : e + 1 ≤ ℓ) (hlen : ws.length ≤ Nat.clog 2 (r + 1))
      (hws : ∀ w ∈ ws, f w = some b)
      (hcov : ∀ x, f x = some (!b) → ∃ w ∈ ws, H.eval interpretation (place i x w) = !b) :
      ∃ G : Formula signature n, G.ComputesPartial f ∧
        G.depthWith binaryCost ≤ d + Nat.clog 2 n + 1 ∧ G.leafSize ≤ 2 * n * ℓ := by
    have hr' : r + 1 ≤ 2 ^ (e + 1) :=
      (Nat.add_le_add hr.1 (Nat.one_le_two_pow (n := e))).trans_eq (by rw [pow_succ, Nat.mul_two])
    obtain ⟨hd, hl⟩ := bounds_of_le (leafSize_le_two_pow_depthWith_binaryCost H)
      (hlen.trans (Nat.clog_le_of_le_pow hr.2)) (hlen.trans ((Nat.clog_le_of_le_pow hr').trans he))
    exact ⟨coverFormula H i b ws, computesPartial_coverFormula hH i hws hcov,
      (depthWith_coverFormula_le H i b ws).trans hd, (leafSize_coverFormula_le H i b ws).trans hl⟩
  rcases exists_cover_zero_or_one (fun x y => H.eval interpretation (place 0 x y))
      (reps F0 (key H 0)) (reps F1 (key H 1)) with
    ⟨cs, hcs, hlen, hcov⟩ | ⟨rs, hrs, hlen, hcov⟩
  · refine hfinish 0 true cs hR (by omega) hlen
      (fun w hw => (Finset.mem_filter.1 (reps_subset _ _ (hcs w hw))).2) fun x hx => ?_
    obtain ⟨r, hr, hkey⟩ := exists_mem_reps F0 _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
    obtain ⟨c, hc, hrc⟩ := hcov r hr
    exact ⟨c, hc, by simpa [key, hrc] using (congrFun hkey c).symm⟩
  · refine hfinish 1 false rs hC (by omega) hlen
      (fun w hw => (Finset.mem_filter.1 (reps_subset _ _ (hrs w hw))).2) fun y hy => ?_
    obtain ⟨c, hc, hkey⟩ := exists_mem_reps F1 _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
    obtain ⟨r, hr, hrc⟩ := hcov c hc
    exact ⟨r, hr, by simpa [key, place_swap, hrc] using (congrFun hkey r).symm⟩

/-- **[ChukhinKulikovMihajlinSmal2026], Theorem 1.5, depth.** For every partial Boolean function
`f` on `n` bits, `D(f) ≤ D(Agr₂(f)) + ⌈log₂ n⌉ + 1`. -/
theorem partialFormulaDepth_le_agreement_two (f : BitString n → Option Bool) :
    partialFormulaDepth f ≤ partialFormulaDepth (agreement 2 f) + Nat.clog 2 n + 1 := by
  have hle1 (b : Bool) (h : Fintype.card {x // f x = some b} ≤ 1) :
      partialFormulaDepth f ≤ Nat.clog 2 n := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
    · rw [partialFormulaDepth_eq_zero_of_isEmpty
        (by cases b <;> [right; left] <;> exact Fintype.card_eq_zero_iff.1 h0)]
      exact bot_le
    · obtain ⟨⟨v, hv⟩, huniq⟩ := Fintype.card_eq_one_iff.1 h1
      refine (partialFormulaDepth_le (F := negIf (!b) (minterm v)) fun x c hx => ?_).trans
        (ENat.natCast_le_natCast.2
          ((depthWith_negIf (!b) (minterm v)).le.trans (depthWith_minterm_le v)))
      rw [eval_negIf, eval_minterm]
      rcases eq_or_ne c b with rfl | hcb
      · have hxv : x = v := congrArg Subtype.val (huniq ⟨x, hx⟩)
        cases c <;> simp [hxv]
      · have hxv : x ≠ v := fun h => hcb (Option.some.inj ((h ▸ hx).symm.trans hv))
        cases b <;> cases c <;> simp_all
  by_cases hT : 2 ≤ Fintype.card {x // f x = some true}
  · by_cases hF : 2 ≤ Fintype.card {x // f x = some false}
    · obtain ⟨H, hH, hd⟩ := exists_computesPartial_depthWith_eq (agreement 2 f)
      obtain ⟨G, hG, hGd, -⟩ := exists_computesPartial_of_agreement_two hT hF hH
      calc partialFormulaDepth f ≤ (G.depthWith binaryCost : ℕ∞) := partialFormulaDepth_le hG
        _ ≤ ((H.depthWith binaryCost + Nat.clog 2 n + 1 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.2 hGd
        _ = partialFormulaDepth (agreement 2 f) + Nat.clog 2 n + 1 := by
          push_cast
          rw [hd]
    · exact (hle1 false (by omega)).trans (le_trans le_add_self le_self_add)
  · exact (hle1 true (by omega)).trans (le_trans le_add_self le_self_add)

/-- **[ChukhinKulikovMihajlinSmal2026], Theorem 1.5, size.** If `|f⁻¹(0)|, |f⁻¹(1)| ≥ 2`,
then `L(f) ≤ 2 n L(Agr₂(f))`. -/
theorem partialFormulaSize_le_agreement_two
    (hT : 2 ≤ Fintype.card {x // f x = some true}) (hF : 2 ≤ Fintype.card {x // f x = some false}) :
    partialFormulaSize f ≤ (2 * n : ℕ) * partialFormulaSize (agreement 2 f) := by
  obtain ⟨H, hH, hL⟩ := exists_computesPartial_leafSize_eq (agreement 2 f)
  obtain ⟨G, hG, -, hGL⟩ := exists_computesPartial_of_agreement_two hT hF hH
  calc partialFormulaSize f ≤ (G.leafSize : ℕ∞) := partialFormulaSize_le hG
    _ ≤ ((2 * n * H.leafSize : ℕ) : ℕ∞) := ENat.natCast_le_natCast.2 hGL
    _ = (2 * n : ℕ) * partialFormulaSize (agreement 2 f) := by
      rw [Nat.cast_mul, hL]

/-- Non-vacuity witness at `n = 2`: the first-bit function has two inputs on each side, giving
`L(f) ≤ 4 · L(Agr₂(f))`. -/
private example :
    let f : BitString 2 → Option Bool := fun x => some (x 0)
    partialFormulaSize f ≤ 4 * partialFormulaSize (agreement 2 f) := by
  simpa using partialFormulaSize_le_agreement_two (f := fun x : BitString 2 => some (x 0))
    (by decide) (by decide)

end Boolean

end Cslib.Circuits
