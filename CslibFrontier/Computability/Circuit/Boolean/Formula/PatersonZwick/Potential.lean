/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.Clean

/-!
# Weighted-twig potential and cleaner composition for `Γ = 25 / 16` shrinkage

Defines the twig counter `tw` and the clean-room rational two-weight twig potential
`μ(F) = 7 * L(F) + 2 * tw(F)` (after
[Paterson and Zwick, Section 2, Theorem 2.1 and Corollary 2.3][PatersonZwick1993], where single
twig weight `α = √3 - 1` reaches `Γ ≥ (5 - √3) / 2`, with multi-weight extensions to larger
subtrees in Section 5), proves the tight sandwich `7 * L ≤ μ ≤ 8 * L`, monotonicity of `tw` and
`μ` under cleaning and single-variable restriction, and cleaner composition laws for binary gates.

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.tw`, `Cslib.Circuits.Boolean.PatersonZwick.twExt`: twig
  counts on NNF and extended formulas.
* `Cslib.Circuits.Boolean.PatersonZwick.mu`, `Cslib.Circuits.Boolean.PatersonZwick.muExt`:
  rational two-weight twig potential `7 * L + 2 * tw`.
* `Cslib.Circuits.Boolean.PatersonZwick.clCore`: cleaned core helper.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.seven_mul_le_mu_le_eight_mul`: `7 * L ≤ μ ≤ 8 * L`.
* `Cslib.Circuits.Boolean.PatersonZwick.muExt_cleanExt_le`,
  `Cslib.Circuits.Boolean.PatersonZwick.muExt_cleanRestrict1_le`: cleaning and clean restriction
  do not increase `μ`.

## Implementation notes

The twig count `tw` and potential `μ = 7 * L + 2 * tw` are invariant under De Morgan duality
(`tw_nnfDual`, `mu_nnfDual`, `muExt_extDual`), so disjunction monotonicity (`twExt_mkOr_le`,
`twExt_fixOr_le`) and disjunction composition (`fixOr_clCore_eq_cleanExt`, `cleanRestrict1_or`)
reduce directly to the conjunction cases. Fuel invariance of `cleanFuel` (`cleanFuel_eq_cleanExt`)
allows `cleanExt` to commute with `mkAnd`/`mkOr` via `fixAnd`/`fixOr` over `clCore`.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

variable {n : Nat}

/-! ## Leaf predicates, twig count `tw`, and weighted-twig potential `mu` -/

/-- Boolean test for literal leaves (`.var` or `.nvar`). -/
@[expose] def isLeaf : NnfFormula n → Bool
  | .var _ => true
  | .nvar _ => true
  | .and _ _ => false
  | .or _ _ => false

theorem isLeaf_iff_leafVar? (F : NnfFormula n) :
    isLeaf F = (leafVar? F).isSome := by
  cases F <;> rfl

theorem isLeaf_of_leafVar? {F : NnfFormula n} {a : Fin n} (h : leafVar? F = some a) :
    isLeaf F = true := by
  rw [isLeaf_iff_leafVar?, h]
  rfl

theorem leafCount_eq_one_iff_isLeaf (F : NnfFormula n) :
    F.leafCount = 1 ↔ isLeaf F = true := by
  cases F with
  | var _ | nvar _ => simp [NnfFormula.leafCount, isLeaf]
  | and l r | or l r =>
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount, isLeaf]
    exact ⟨by omega, nofun⟩

theorem two_le_leafCount_iff_not_isLeaf (F : NnfFormula n) :
    2 ≤ F.leafCount ↔ isLeaf F = false := by
  have := nnfFormula_leafCount_pos F
  have h1 := leafCount_eq_one_iff_isLeaf F
  cases h : isLeaf F <;> simp [h] at h1 ⊢ <;> omega

/-- Number of twigs (binary gates whose two children are both literal leaves) in `F`. -/
@[expose] def tw : NnfFormula n → Nat
  | .var _ => 0
  | .nvar _ => 0
  | .and l r => if isLeaf l && isLeaf r then 1 else tw l + tw r
  | .or l r => if isLeaf l && isLeaf r then 1 else tw l + tw r

/-- Twig count extended to `ExtFormula n` (`0` on constants). -/
@[expose] def twExt : ExtFormula n → Nat
  | .const _ => 0
  | .core F => tw F

/-- Clean-room rational two-weight twig potential `μ(F) = 7 * L(F) + 2 * tw(F)` (leaf weight `7`,
twig weight `16`, after [Paterson and Zwick, Section 2][PatersonZwick1993]). -/
@[expose] def mu (F : NnfFormula n) : Nat :=
  7 * F.leafCount + 2 * tw F

/-- Extended potential `μ_ext(E)` (`0` on constants). -/
@[expose] def muExt : ExtFormula n → Nat
  | .const _ => 0
  | .core F => mu F

private theorem isLeaf_nnfDual (F : NnfFormula n) :
    isLeaf (nnfDual F) = isLeaf F := by
  cases F <;> rfl

private theorem tw_nnfDual (F : NnfFormula n) : tw (nnfDual F) = tw F := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp only [nnfDual, tw, isLeaf_nnfDual, ihl, ihr]

private theorem twExt_extDual (E : ExtFormula n) : twExt (extDual E) = twExt E := by
  cases E with
  | const _ => rfl
  | core F => exact tw_nnfDual F

theorem mu_nnfDual (F : NnfFormula n) : mu (nnfDual F) = mu F := by
  simp only [mu, leafCount_nnfDual, tw_nnfDual]

theorem muExt_extDual (E : ExtFormula n) : muExt (extDual E) = muExt E := by
  cases E <;> simp only [extDual, muExt, mu_nnfDual]

theorem muExt_eq_seven_add_two_tw (E : ExtFormula n) :
    muExt E = 7 * E.leafCount + 2 * twExt E := by
  cases E <;> rfl

theorem tw_pos_of_two_le_leafCount :
    ∀ F : NnfFormula n, 2 ≤ F.leafCount → 1 ≤ tw F
  | .var _, h | .nvar _, h => by simp [NnfFormula.leafCount] at h
  | .and l r, _ | .or l r, _ => by
    simp only [tw]
    split_ifs with hlr
    · exact Nat.le_refl 1
    · rcases Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr hlr) with hl | hr
      · exact Nat.le_trans (tw_pos_of_two_le_leafCount l
          ((two_le_leafCount_iff_not_isLeaf l).mpr hl)) (Nat.le_add_right ..)
      · exact Nat.le_trans (tw_pos_of_two_le_leafCount r
          ((two_le_leafCount_iff_not_isLeaf r).mpr hr)) (Nat.le_add_left ..)

theorem two_mul_tw_le_leafCount :
    ∀ F : NnfFormula n, 2 * tw F ≤ F.leafCount
  | .var _ | .nvar _ => by simp [tw, NnfFormula.leafCount]
  | .and l r | .or l r => by
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    have := two_mul_tw_le_leafCount l
    have := two_mul_tw_le_leafCount r
    simp only [tw, NnfFormula.leafCount]
    split_ifs <;> omega

/-- Tight potential sandwich `7 * E.leafCount ≤ muExt E ≤ 8 * E.leafCount`. -/
theorem seven_mul_le_mu_le_eight_mul (E : ExtFormula n) :
    7 * E.leafCount ≤ muExt E ∧ muExt E ≤ 8 * E.leafCount := by
  rw [muExt_eq_seven_add_two_tw]
  cases E with
  | const _ => simp [ExtFormula.leafCount, twExt]
  | core F =>
    have := two_mul_tw_le_leafCount F
    simp only [ExtFormula.leafCount, twExt]
    omega

theorem seven_le_mu (F : NnfFormula n) : 7 ≤ mu F := by
  have := nnfFormula_leafCount_pos F
  unfold mu
  omega

theorem mu_ge_16_of_two_le {F : NnfFormula n} (h : 2 ≤ F.leafCount) : 16 ≤ mu F := by
  have := tw_pos_of_two_le_leafCount F h
  unfold mu
  omega

theorem tw_eq_zero_of_isLeaf {F : NnfFormula n} (h : isLeaf F = true) : tw F = 0 := by
  cases F <;> simp [isLeaf] at h <;> rfl

theorem mu_leaf {F : NnfFormula n} (h : isLeaf F = true) : mu F = 7 := by
  rw [mu, (leafCount_eq_one_iff_isLeaf F).mpr h, tw_eq_zero_of_isLeaf h]

theorem mu_twig {l r : NnfFormula n} (hl : isLeaf l = true) (hr : isLeaf r = true) :
    mu (.and l r) = 16 ∧ mu (.or l r) = 16 := by
  simp [mu, tw, hl, hr, NnfFormula.leafCount, (leafCount_eq_one_iff_isLeaf l).mpr hl,
    (leafCount_eq_one_iff_isLeaf r).mpr hr]

private theorem tw_and_eq_max (l r : NnfFormula n) :
    tw (.and l r) = max 1 (tw l + tw r) := by
  simp only [tw]
  split_ifs with hlr
  · obtain ⟨hl, hr⟩ := Bool.and_eq_true _ _ |>.mp hlr
    simp [tw_eq_zero_of_isLeaf hl, tw_eq_zero_of_isLeaf hr]
  · rcases Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr hlr) with hl | hr
    · have := tw_pos_of_two_le_leafCount l ((two_le_leafCount_iff_not_isLeaf l).mpr hl)
      omega
    · have := tw_pos_of_two_le_leafCount r ((two_le_leafCount_iff_not_isLeaf r).mpr hr)
      omega

private theorem twExt_mkAnd_le (l r : NnfFormula n) (el er : ExtFormula n)
    (hl : twExt el ≤ tw l) (hr : twExt er ≤ tw r) :
    twExt (mkAnd el er) ≤ tw (.and l r) := by
  rw [tw_and_eq_max]
  cases el with
  | const ca => cases ca <;>
      [exact Nat.zero_le _; exact hr.trans ((Nat.le_add_left ..).trans (Nat.le_max_right ..))]
  | core l' =>
    cases er with
    | const cb => cases cb <;>
        [exact Nat.zero_le _; exact hl.trans ((Nat.le_add_right ..).trans (Nat.le_max_right ..))]
    | core r' =>
      change tw (.and l' r') ≤ _
      rw [tw_and_eq_max]
      exact Nat.max_le.mpr ⟨Nat.le_max_left ..,
        (Nat.add_le_add hl hr).trans (Nat.le_max_right ..)⟩

private theorem twExt_mkOr_le (l r : NnfFormula n) (el er : ExtFormula n)
    (hl : twExt el ≤ tw l) (hr : twExt er ≤ tw r) :
    twExt (mkOr el er) ≤ tw (.or l r) := by
  rw [← extDual_involutive el, ← extDual_involutive er, mkOr_extDual, twExt_extDual,
    ← tw_nnfDual (.or l r)]
  exact twExt_mkAnd_le (nnfDual l) (nnfDual r) (extDual el) (extDual er)
    (by simpa only [twExt_extDual, tw_nnfDual] using hl)
    (by simpa only [twExt_extDual, tw_nnfDual] using hr)

theorem twExt_restrict1_le (i : Fin n) (b : Bool) :
    ∀ F : NnfFormula n, twExt (restrict1 i b F) ≤ tw F
  | .var j | .nvar j => by
    by_cases hji : j = i
    · subst hji
      simp [twExt]
    · rw [restrict1_of_not_occurs i b _ (by simp [occurs, hji])]
      exact Nat.le_refl _
  | .and l r =>
    restrict1_and i b l r ▸
      twExt_mkAnd_le l r _ _ (twExt_restrict1_le i b l) (twExt_restrict1_le i b r)
  | .or l r =>
    restrict1_or i b l r ▸
      twExt_mkOr_le l r _ _ (twExt_restrict1_le i b l) (twExt_restrict1_le i b r)

private theorem twExt_extApply_le (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (E : ExtFormula n) (hE : E.leafCount ≤ f) : twExt (extApply cl E) ≤ twExt E := by
  cases E with
  | const _ => exact Nat.le_refl 0
  | core G => exact hcl G hE

private theorem twExt_fixAndCore_le (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f) :
    twExt (fixAndCore cl l r) ≤ tw (.and l r) := by
  unfold fixAndCore
  split
  · rename_i a v _
    split_ifs
    · exact twExt_mkAnd_le l r (.core l) _ (Nat.le_refl _)
        ((twExt_extApply_le cl f hcl _ ((restrict1_leafCount_le a v r).trans hrf)).trans
          (twExt_restrict1_le a v r))
    · exact Nat.le_refl _
  · split
    · rename_i a v _
      split_ifs
      · exact twExt_mkAnd_le l r _ (.core r)
          ((twExt_extApply_le cl f hcl _ ((restrict1_leafCount_le a v l).trans hlf)).trans
            (twExt_restrict1_le a v l)) (Nat.le_refl _)
      · exact Nat.le_refl _
    · exact Nat.le_refl _

private theorem twExt_fixAnd_le (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n)
    (hel_tw : twExt el ≤ tw l) (hel_leaf : el.leafCount ≤ l.leafCount)
    (her_tw : twExt er ≤ tw r) (her_leaf : er.leafCount ≤ r.leafCount) :
    twExt (fixAnd cl el er) ≤ tw (.and l r) := by
  cases el with
  | const ca => exact twExt_mkAnd_le l r (.const ca) er hel_tw her_tw
  | core l' =>
    cases er with
    | const cb => exact twExt_mkAnd_le l r (.core l') (.const cb) hel_tw her_tw
    | core r' =>
      exact (twExt_fixAndCore_le cl f hcl l' r' (hel_leaf.trans hlf) (her_leaf.trans hrf)).trans
        (twExt_mkAnd_le l r (.core l') (.core r') hel_tw her_tw)

private theorem twExt_fixOr_le (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n)
    (hel_tw : twExt el ≤ tw l) (hel_leaf : el.leafCount ≤ l.leafCount)
    (her_tw : twExt er ≤ tw r) (her_leaf : er.leafCount ≤ r.leafCount) :
    twExt (fixOr cl el er) ≤ tw (.or l r) := by
  have hcl' : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (dualCl cl G) ≤ tw G :=
    fun G hG => by
      simpa only [dualCl, twExt_extDual, tw_nnfDual] using
        hcl (nnfDual G) (by rwa [leafCount_nnfDual])
  rw [fixOr_eq_extDual_fixAnd, twExt_extDual, ← tw_nnfDual (.or l r)]
  exact twExt_fixAnd_le (dualCl cl) f hcl' (nnfDual l) (nnfDual r)
    (by rwa [leafCount_nnfDual]) (by rwa [leafCount_nnfDual]) (extDual el) (extDual er)
    (by simpa only [twExt_extDual, tw_nnfDual] using hel_tw)
    (by simpa only [leafCount_extDual, leafCount_nnfDual] using hel_leaf)
    (by simpa only [twExt_extDual, tw_nnfDual] using her_tw)
    (by simpa only [leafCount_extDual, leafCount_nnfDual] using her_leaf)

private theorem twExt_cleanFuel_le :
    ∀ (f : Nat) (G : NnfFormula n), G.leafCount ≤ f → twExt (cleanFuel f G) ≤ tw G
  | 0, G, hG => absurd (nnfFormula_leafCount_pos G) (by omega)
  | _ + 1, .var _, _ | _ + 1, .nvar _, _ => Nat.le_refl 0
  | f + 1, .and l r, hG | f + 1, .or l r, hG => by
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount] at hG
    first
    | exact twExt_fixAnd_le (cleanFuel f) f (twExt_cleanFuel_le f) l r (by omega) (by omega) _ _
        (twExt_cleanFuel_le f l (by omega)) (cleanFuel_leafCount_le f l (by omega))
        (twExt_cleanFuel_le f r (by omega)) (cleanFuel_leafCount_le f r (by omega))
    | exact twExt_fixOr_le (cleanFuel f) f (twExt_cleanFuel_le f) l r (by omega) (by omega) _ _
        (twExt_cleanFuel_le f l (by omega)) (cleanFuel_leafCount_le f l (by omega))
        (twExt_cleanFuel_le f r (by omega)) (cleanFuel_leafCount_le f r (by omega))

/-- Cleaning does not increase twig count `twExt`. -/
theorem twExt_cleanExt_le (E : ExtFormula n) :
    twExt (cleanExt E) ≤ twExt E := by
  cases E with
  | const _ => exact Nat.le_refl 0
  | core G => exact twExt_cleanFuel_le G.leafCount G (Nat.le_refl _)

/-- Cleaning does not increase potential `muExt`. -/
theorem muExt_cleanExt_le (E : ExtFormula n) :
    muExt (cleanExt E) ≤ muExt E := by
  rw [muExt_eq_seven_add_two_tw, muExt_eq_seven_add_two_tw]
  have hL : (cleanExt E).leafCount ≤ E.leafCount := (cleanExt_spec E).leafCount_le
  have htw : twExt (cleanExt E) ≤ twExt E := twExt_cleanExt_le E
  omega

private theorem twExt_restrictExt_le (i : Fin n) (b : Bool) (E : ExtFormula n) :
    twExt (restrictExt i b E) ≤ twExt E := by
  cases E with
  | const _ => exact Nat.le_refl 0
  | core G => exact twExt_restrict1_le i b G

private theorem muExt_restrictExt_le (i : Fin n) (b : Bool) (E : ExtFormula n) :
    muExt (restrictExt i b E) ≤ muExt E := by
  rw [muExt_eq_seven_add_two_tw, muExt_eq_seven_add_two_tw]
  have hL : (restrictExt i b E).leafCount ≤ E.leafCount := restrictExt_leafCount_le i b E
  have htw : twExt (restrictExt i b E) ≤ twExt E := twExt_restrictExt_le i b E
  omega

/-- Single-variable clean restriction does not increase potential `muExt`. -/
theorem muExt_cleanRestrict1_le (i : Fin n) (b : Bool) (E : ExtFormula n) :
    muExt (cleanRestrict1 i b E) ≤ muExt E :=
  Nat.le_trans (muExt_cleanExt_le (restrictExt i b E)) (muExt_restrictExt_le i b E)

/-! ## Cleaner fuel invariance and binary-gate restriction identities -/

theorem restrict1_leafCount_lt_of_occurs (i : Fin n) (b : Bool) :
    ∀ F : NnfFormula n, occurs i F = true → (restrict1 i b F).leafCount < F.leafCount
  | .var j, h | .nvar j, h => by
    obtain rfl : j = i := of_decide_eq_true h
    simp [ExtFormula.leafCount, NnfFormula.leafCount]
  | .and l r, h | .or l r, h => by
    refine Nat.lt_of_le_of_lt (m := (restrict1 i b l).leafCount + (restrict1 i b r).leafCount) ?_ ?_
    · first
      | exact restrict1_and i b l r ▸ mkAnd_leafCount_le _ _
      | exact restrict1_or i b l r ▸ mkOr_leafCount_le _ _
    · have := restrict1_leafCount_le i b l
      have := restrict1_leafCount_le i b r
      simp only [occurs, Bool.or_eq_true] at h
      rcases h with h | h
      · have := restrict1_leafCount_lt_of_occurs i b l h
        simp only [NnfFormula.leafCount]
        omega
      · have := restrict1_leafCount_lt_of_occurs i b r h
        simp only [NnfFormula.leafCount]
        omega

private theorem fixAndCore_congr_cl {cl1 cl2 : NnfFormula n → ExtFormula n}
    (f : Nat) {l r : NnfFormula n} (hl : l.leafCount ≤ f) (hr : r.leafCount ≤ f)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → cl1 G = cl2 G) :
    fixAndCore cl1 l r = fixAndCore cl2 l r := by
  have hext (E : ExtFormula n) (hE : E.leafCount ≤ f) : extApply cl1 E = extApply cl2 E := by
    cases E with
    | const _ => rfl
    | core G => exact hcl G hE
  unfold fixAndCore
  split
  · rename_i a v _
    split_ifs
    · exact congrArg (mkAnd (.core l)) (hext _ ((restrict1_leafCount_le a v r).trans hr))
    · rfl
  · split
    · rename_i a v _
      split_ifs
      · exact congrArg (mkAnd · (.core r)) (hext _ ((restrict1_leafCount_le a v l).trans hl))
      · rfl
    · rfl

private theorem fixOrCore_congr_cl {cl1 cl2 : NnfFormula n → ExtFormula n}
    (f : Nat) {l r : NnfFormula n} (hl : l.leafCount ≤ f) (hr : r.leafCount ≤ f)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → cl1 G = cl2 G) :
    fixOrCore cl1 l r = fixOrCore cl2 l r := by
  rw [fixOrCore_eq_extDual_fixAndCore, fixOrCore_eq_extDual_fixAndCore]
  congr 1
  exact fixAndCore_congr_cl f (by rwa [leafCount_nnfDual]) (by rwa [leafCount_nnfDual])
    fun G hG => congrArg extDual (hcl (nnfDual G) (by rwa [leafCount_nnfDual]))

private theorem cleanFuel_eq_cleanFuel :
    ∀ (f1 f2 : Nat) (G : NnfFormula n), G.leafCount ≤ f1 → G.leafCount ≤ f2 →
      cleanFuel f1 G = cleanFuel f2 G
  | 0, _, G, h1, _ | _, 0, G, _, h1 => absurd (nnfFormula_leafCount_pos G) (by omega)
  | _ + 1, _ + 1, .var _, _, _ | _ + 1, _ + 1, .nvar _, _, _ => rfl
  | f1 + 1, f2 + 1, .and l r, h1, h2 | f1 + 1, f2 + 1, .or l r, h1, h2 => by
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount] at h1 h2
    simp only [cleanFuel, cleanFuel_eq_cleanFuel f1 f2 l (by omega) (by omega),
      cleanFuel_eq_cleanFuel f1 f2 r (by omega) (by omega)]
    cases hcl : cleanFuel f2 l with
    | const _ => rfl
    | core l' =>
      cases hcr : cleanFuel f2 r with
      | const _ => rfl
      | core r' =>
        have hl' : l'.leafCount ≤ l.leafCount := by
          simpa only [hcl, ExtFormula.leafCount] using cleanFuel_leafCount_le f2 l (by omega)
        have hr' : r'.leafCount ≤ r.leafCount := by
          simpa only [hcr, ExtFormula.leafCount] using cleanFuel_leafCount_le f2 r (by omega)
        first
        | exact fixAndCore_congr_cl (min f1 f2) (by omega) (by omega)
            fun G hG => cleanFuel_eq_cleanFuel f1 f2 G (by omega) (by omega)
        | exact fixOrCore_congr_cl (min f1 f2) (by omega) (by omega)
            fun G hG => cleanFuel_eq_cleanFuel f1 f2 G (by omega) (by omega)

private theorem cleanFuel_eq_cleanExt (f : Nat) (G : NnfFormula n)
    (hf : G.leafCount ≤ f) :
    cleanFuel f G = cleanExt (.core G) :=
  cleanFuel_eq_cleanFuel f G.leafCount G hf (Nat.le_refl _)

/-- Core cleaner function for `ExtFormula` construction. -/
def clCore (G : NnfFormula n) : ExtFormula n := cleanExt (.core G)

@[scoped simp] theorem extApply_clCore (E : ExtFormula n) :
    extApply (clCore (n := n)) E = cleanExt E := by
  cases E <;> rfl

theorem fixOr_clCore_extDual (El Er : ExtFormula n) :
    fixOr (clCore (n := n)) (extDual El) (extDual Er) =
      extDual (fixAnd (clCore (n := n)) El Er) := by
  have hdual : dualCl (clCore (n := n)) = clCore := by
    funext G
    change extDual (cleanExt (extDual (.core G))) = cleanExt (.core G)
    rw [cleanExt_extDual, extDual_involutive]
  rw [fixOr_eq_extDual_fixAnd, hdual, extDual_involutive, extDual_involutive]

private theorem cleanExt_and_of_isClean {l r : NnfFormula n}
    (hl : cleanExt (.core l) = .core l) (hr : cleanExt (.core r) = .core r) (hsib : SibOK l r) :
    cleanExt (.core (.and l r)) = .core (.and l r) := by
  have := nnfFormula_leafCount_pos l
  have := nnfFormula_leafCount_pos r
  set f := l.leafCount + r.leafCount - 1
  change cleanFuel (l.leafCount + r.leafCount) (.and l r) = .core (.and l r)
  rw [show l.leafCount + r.leafCount = f + 1 by omega, cleanFuel,
    cleanFuel_eq_cleanExt f l (by omega), cleanFuel_eq_cleanExt f r (by omega), hl, hr]
  simp only [fixAnd, fixAndCore]
  split
  · rename_i a v hsl
    simp [hsib.left_not_occurs a (leafVar?_of_leafSat? hsl)]
  · split
    · rename_i a v hsr
      simp [hsib.right_not_occurs a (leafVar?_of_leafSat? hsr)]
    · rfl

theorem cleanExt_of_isClean (G : NnfFormula n) (hc : IsClean G) :
    cleanExt (.core G) = .core G := by
  induction hc with
  | var _ | nvar _ => rfl
  | and _ _ hsib ihl ihr => exact cleanExt_and_of_isClean ihl ihr hsib
  | @or l r _ _ hsib ihl ihr =>
    have hl : cleanExt (.core (nnfDual l)) = .core (nnfDual l) := by
      simpa only [extDual, ihl] using cleanExt_extDual (.core l)
    have hr : cleanExt (.core (nnfDual r)) = .core (nnfDual r) := by
      simpa only [extDual, ihr] using cleanExt_extDual (.core r)
    have h := congrArg extDual (cleanExt_and_of_isClean hl hr hsib.nnfDual)
    have hdual : cleanExt (.core (.and (nnfDual l) (nnfDual r))) =
        extDual (cleanExt (.core (.or l r))) := cleanExt_extDual (.core (.or l r))
    rw [hdual, extDual_involutive] at h
    simpa only [extDual, nnfDual, nnfDual_involutive] using h

private theorem fixAnd_clCore_eq_cleanExt (El Er : ExtFormula n) :
    fixAnd (clCore (n := n)) (cleanExt El) (cleanExt Er) =
      cleanExt (mkAnd El Er) := by
  cases El with
  | const ca => cases ca <;> rfl
  | core l0 =>
    cases Er with
    | const cb =>
      cases cb <;>
        (simp only [cleanExt, mkAnd, fixAnd]
         cases cleanFuel l0.leafCount l0 with
         | const b => cases b <;> rfl
         | core _ => rfl)
    | core r0 =>
      have := nnfFormula_leafCount_pos l0
      have := nnfFormula_leafCount_pos r0
      set f := l0.leafCount + r0.leafCount - 1
      change _ = cleanFuel (l0.leafCount + r0.leafCount) (.and l0 r0)
      rw [show l0.leafCount + r0.leafCount = f + 1 by omega, cleanFuel,
        cleanFuel_eq_cleanExt f l0 (by omega), cleanFuel_eq_cleanExt f r0 (by omega)]
      cases hcl : cleanExt (.core l0) with
      | const ca => cases ca <;> rfl
      | core l' =>
        cases hcr : cleanExt (.core r0) with
        | const cb => cases cb <;> rfl
        | core r' =>
          have hl' : l'.leafCount ≤ l0.leafCount := by
            simpa only [hcl, ExtFormula.leafCount] using (cleanExt_spec (.core l0)).leafCount_le
          have hr' : r'.leafCount ≤ r0.leafCount := by
            simpa only [hcr, ExtFormula.leafCount] using (cleanExt_spec (.core r0)).leafCount_le
          exact fixAndCore_congr_cl f (by omega) (by omega)
            fun G hG => (cleanFuel_eq_cleanExt f G hG).symm

private theorem fixOr_clCore_eq_cleanExt (El Er : ExtFormula n) :
    fixOr (clCore (n := n)) (cleanExt El) (cleanExt Er) =
      cleanExt (mkOr El Er) := by
  have h := congrArg extDual (fixAnd_clCore_eq_cleanExt (extDual El) (extDual Er))
  rw [← fixOr_clCore_extDual, ← cleanExt_extDual, ← cleanExt_extDual,
    extDual_involutive, extDual_involutive, ← cleanExt_extDual, ← mkOr_extDual,
    extDual_involutive, extDual_involutive] at h
  exact h

theorem cleanRestrict1_and (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    cleanRestrict1 i b (.core (.and l r)) =
      fixAnd (clCore (n := n)) (cleanRestrict1 i b (.core l)) (cleanRestrict1 i b (.core r)) := by
  simp only [cleanRestrict1, restrictExt, restrict1_and, fixAnd_clCore_eq_cleanExt]

theorem cleanRestrict1_or (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    cleanRestrict1 i b (.core (.or l r)) =
      fixOr (clCore (n := n)) (cleanRestrict1 i b (.core l)) (cleanRestrict1 i b (.core r)) := by
  simp only [cleanRestrict1, restrictExt, restrict1_or, fixOr_clCore_eq_cleanExt]

end Cslib.Circuits.Boolean.PatersonZwick
