/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.ThetaGap
import CslibFrontier.Foundations.Data.List.SumBounds

/-!
# Small-formula base cases for `Γ = 25 / 16` weighted-twig shrinkage

Exact one-step shrinkage and `kLe1` defect budgets on small clean formulas under the clean-room
rational two-weight twig potential `μ = 7 * L + 2 * tw` (`Γ = 25 / 16`, after
[Paterson and Zwick, Section 2][PatersonZwick1993]): twigs (`L = 2`), three-leaf formulas
(`L = 3`), and two-variable XOR/XNOR formulas (`L = 4`, `isXnor2Bool`).

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.litOpp`,
  `Cslib.Circuits.Boolean.PatersonZwick.isComplementaryTwigPair`,
  `Cslib.Circuits.Boolean.PatersonZwick.isXnor2Bool`: syntactic recognizers for two-variable
  XOR/XNOR formulas.
* `Cslib.Circuits.Boolean.PatersonZwick.TwoVarCollapse`,
  `Cslib.Circuits.Boolean.PatersonZwick.IsBad2Var`: defect specification shared by twigs and
  two-variable XOR/XNOR formulas.
* `Cslib.Circuits.Boolean.PatersonZwick.ThreeLeafStats`,
  `Cslib.Circuits.Boolean.PatersonZwick.Xnor2Stats`: structured shrinkage and collapse
  specifications for 3-leaf and 2-variable 4-leaf XOR/XNOR formulas.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.twig_stats`,
  `Cslib.Circuits.Boolean.PatersonZwick.three_leaf_stats`,
  `Cslib.Circuits.Boolean.PatersonZwick.xnor2_stats`: exact shrinkage and defect bounds for
  2-leaf, 3-leaf, and 2-variable 4-leaf formulas.

## Implementation notes

Each small-case class is supported on a small variable set `S ⊆ V` (size 2 for twigs and
`isXnor2Bool`, size 3 for 3-leaf formulas). Sums over `V` are split into `S` and the constant
off-support contribution via `sum_map_add_length_mul_eq`, avoiding subtraction on `ℕ`. Small-case
conclusions are packaged in `Prop`-valued structures (`TwoVarCollapse`, `IsBad2Var`,
`ThreeLeafStats`, `Xnor2Stats`) so inductive steps in `OneStep.lean` project named fields.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

variable {n : Nat}

/-! ## Small-case specifications: Twigs (`L=2`), `L=3`, and 2-var `XNOR/XOR` (`L=4`) -/

private theorem sum_map_add_length_mul_eq {α : Type} {V S : List α}
    (hV : V.Nodup) (hS : S.Nodup) (hsub : S ⊆ V) (c : ℕ) (f : α → ℕ)
    (hconst : ∀ x ∈ V, x ∉ S → f x = c) :
    (V.map f).sum + S.length * c = V.length * c + (S.map f).sum := by
  classical
  induction S generalizing V with
  | nil => simp [List.sum_map_eq_length_mul fun x hx => hconst x hx (by simp)]
  | cons a S ih =>
    obtain ⟨haS, hS'⟩ := List.nodup_cons.mp hS
    have hperm : V.Perm (a :: V.erase a) := List.perm_cons_erase (hsub (List.mem_cons_self ..))
    have hih := ih (hV.erase a) hS'
      (fun y hy => hV.mem_erase_iff.mpr ⟨fun h => haS (h ▸ hy), hsub (List.mem_cons_of_mem a hy)⟩)
      (fun x hx hxS =>
        hconst x (hV.mem_erase_iff.mp hx).2 (by simp [(hV.mem_erase_iff.mp hx).1, hxS]))
    rw [(hperm.map f).sum_eq, hperm.length_eq]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at *
    omega

/-- Decomposition of any 2-leaf `NnfFormula` into a binary gate over two literal leaves. -/
theorem exists_twig_decomp {F : NnfFormula n} (hL : F.leafCount = 2) :
    ∃ op : Bool, ∃ l1 l2 : NnfFormula n,
      (if op then NnfFormula.and l1 l2 else NnfFormula.or l1 l2) = F ∧
      isLeaf l1 = true ∧ isLeaf l2 = true := by
  cases F with
  | var _ | nvar _ => simp [NnfFormula.leafCount] at hL
  | and l1 l2 | or l1 l2 =>
    have := nnfFormula_leafCount_pos l1
    have := nnfFormula_leafCount_pos l2
    simp only [NnfFormula.leafCount] at hL
    have h1 := (leafCount_eq_one_iff_isLeaf l1).mp (by omega)
    have h2 := (leafCount_eq_one_iff_isLeaf l2).mp (by omega)
    first | exact ⟨true, l1, l2, rfl, h1, h2⟩ | exact ⟨false, l1, l2, rfl, h1, h2⟩

/-- Exact restriction of a clean 2-leaf conjunction. -/
theorem cleanRestrict1_twig_and {u v : NnfFormula n} {a b : Fin n} {vu vv : Bool}
    (hu : leafSat? u = some (a, vu)) (hv : leafSat? v = some (b, vv)) (hab : a ≠ b) :
    (∀ val, cleanRestrict1 a val (.core (.and u v)) =
      if val = vu then .core v else .const false) ∧
    (∀ val, cleanRestrict1 b val (.core (.and u v)) =
      if val = vv then .core u else .const false) := by
  refine ⟨fun val => ?_, fun val => ?_⟩
  · rw [cleanRestrict1_and, cleanRestrict1_of_leafVar?_ne val (leafVar?_of_leafSat? hv) hab]
    rcases leafSat?_some hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases val <;>
      simp [cleanRestrict1, restrictExt, cleanExt, fixAnd, mkAnd]
  · rw [cleanRestrict1_and, cleanRestrict1_of_leafVar?_ne val (leafVar?_of_leafSat? hu) hab.symm]
    rcases leafSat?_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases val <;>
      simp [cleanRestrict1, restrictExt, cleanExt, fixAnd, mkAnd]

/-- Exact restriction of a clean 2-leaf disjunction. -/
theorem cleanRestrict1_twig_or {u v : NnfFormula n} {a b : Fin n} {vu vv : Bool}
    (hu : leafSat? u = some (a, vu)) (hv : leafSat? v = some (b, vv)) (hab : a ≠ b) :
    (∀ val, cleanRestrict1 a val (.core (.or u v)) =
      if val = vu then .const true else .core v) ∧
    (∀ val, cleanRestrict1 b val (.core (.or u v)) =
      if val = vv then .const true else .core u) := by
  obtain ⟨ha, hb⟩ := cleanRestrict1_twig_and
    (by simp [leafSat?_nnfDual, hu] : leafSat? (nnfDual u) = some (a, !vu))
    (by simp [leafSat?_nnfDual, hv] : leafSat? (nnfDual v) = some (b, !vv)) hab
  have hdual : extDual (.core (NnfFormula.and (nnfDual u) (nnfDual v))) = .core (.or u v) := by
    simp [extDual, nnfDual]
  refine ⟨fun val => ?_, fun val => ?_⟩
  · rw [← hdual, cleanRestrict1_extDual, ha val]
    cases val <;> cases vu <;> simp [extDual]
  · rw [← hdual, cleanRestrict1_extDual, hb val]
    cases val <;> cases vv <;> simp [extDual]

/-- Exact restriction of a clean 2-leaf gate (`op = true` for `.and`, `false` for `.or`). -/
private theorem cleanRestrict1_twig_gate (op : Bool) {u v : NnfFormula n} {a b : Fin n}
    {vu vv : Bool}
    (hu : leafSat? u = some (a, vu)) (hv : leafSat? v = some (b, vv)) (hab : a ≠ b) :
    (∀ val, cleanRestrict1 a val (.core (if op then u.and v else u.or v)) =
      if val = vu then (if op then .core v else .const true)
      else (if op then .const false else .core v)) ∧
    (∀ val, cleanRestrict1 b val (.core (if op then u.and v else u.or v)) =
      if val = vv then (if op then .core u else .const true)
      else (if op then .const false else .core u)) := by
  cases op
  · simpa only [Bool.false_eq_true, ↓reduceIte] using cleanRestrict1_twig_or hu hv hab
  · simpa only [↓reduceIte] using cleanRestrict1_twig_and hu hv hab

/-- Full decomposition of a clean 2-leaf twig into its gate polarity, distinct literal children,
exact variable support, and single-variable clean restrictions. -/
theorem exists_clean_twig_decomp {F : NnfFormula n} (hc : IsClean F) (hL : F.leafCount = 2) :
    ∃ (op : Bool) (l1 l2 : NnfFormula n) (a b : Fin n) (va vb : Bool),
      (if op then l1.and l2 else l1.or l2) = F ∧
      leafSat? l1 = some (a, va) ∧ leafSat? l2 = some (b, vb) ∧ a ≠ b ∧
      (∀ u, occurs u F = true ↔ u = a ∨ u = b) ∧
      (∀ val, cleanRestrict1 a val (.core F) =
        if val = va then (if op then .core l2 else .const true)
        else (if op then .const false else .core l2)) ∧
      (∀ val, cleanRestrict1 b val (.core F) =
        if val = vb then (if op then .core l1 else .const true)
        else (if op then .const false else .core l1)) := by
  obtain ⟨op, l1, l2, rfl, hl1, hl2⟩ := exists_twig_decomp hL
  obtain ⟨a, hlv1⟩ := Option.isSome_iff_exists.mp (isLeaf_iff_leafVar? l1 ▸ hl1)
  obtain ⟨b, hlv2⟩ := Option.isSome_iff_exists.mp (isLeaf_iff_leafVar? l2 ▸ hl2)
  obtain ⟨va, ha⟩ := exists_leafSat?_of_leafVar? hlv1
  obtain ⟨vb, hb⟩ := exists_leafSat?_of_leafVar? hlv2
  have hsib : SibOK l1 l2 := by cases op <;> cases hc <;> assumption
  have hab : a ≠ b := fun e => by
    simpa only [e, leafVar?_occurs hlv2, decide_true, Bool.true_eq_false] using
      hsib.left_not_occurs a hlv1
  have hocc (u : Fin n) :
      occurs u (if op then l1.and l2 else l1.or l2) = true ↔ u = a ∨ u = b := by
    cases op <;> simp only [Bool.false_eq_true, ↓reduceIte, occurs, leafVar?_occurs hlv1,
      leafVar?_occurs hlv2, Bool.or_eq_true, decide_eq_true_eq] <;>
      exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
  obtain ⟨hra, hrb⟩ := cleanRestrict1_twig_gate op ha hb hab
  exact ⟨op, l1, l2, a, b, va, vb, rfl, ha, hb, hab, hocc, hra, hrb⟩

/-- Opposite literals on the same variable. -/
@[expose] def litOpp : NnfFormula n → NnfFormula n → Bool
  | .var i, .nvar j => decide (i = j)
  | .nvar i, .var j => decide (i = j)
  | _, _ => false

theorem litOpp_some {u v : NnfFormula n} (h : litOpp u v = true) :
    ∃ a : Fin n, (u = .var a ∧ v = .nvar a) ∨ (u = .nvar a ∧ v = .var a) := by
  cases u <;> cases v <;> simp_all [litOpp]

theorem litOpp_false_eq {u v : NnfFormula n} {a : Fin n}
    (hu : leafVar? u = some a) (hv : leafVar? v = some a) (hn : litOpp u v = false) :
    u = v := by
  rcases leafVar?_some hu with rfl | rfl <;> rcases leafVar?_some hv with rfl | rfl <;>
    simp_all [litOpp]

/-- Two twigs are complementary on their 2 variables. -/
@[expose] def isComplementaryTwigPair (l1 l2 r1 r2 : NnfFormula n) : Bool :=
  (litOpp l1 r1 && litOpp l2 r2) || (litOpp l1 r2 && litOpp l2 r1)

/-- Syntactic characterization of the unique `L = 4` 2-variable extremal family (`XNOR`/`XOR`). -/
@[expose] def isXnor2Bool : NnfFormula n → Bool
  | .or (.and l1 l2) (.and r1 r2) =>
    match leafVar? l1, leafVar? l2 with
    | some a, some b => decide (a ≠ b) && isComplementaryTwigPair l1 l2 r1 r2
    | _, _ => false
  | .and (.or l1 l2) (.or r1 r2) =>
    match leafVar? l1, leafVar? l2 with
    | some a, some b => decide (a ≠ b) && isComplementaryTwigPair l1 l2 r1 r2
    | _, _ => false
  | _ => false

/-- Two-variable collapse witness for a formula supported on `{a, b} ⊆ V`. -/
structure TwoVarCollapse (V : List (Fin n)) (F : NnfFormula n) (a b : Fin n) : Prop where
  /-- The two variables are distinct. -/
  ne : a ≠ b
  /-- Variable `a` lies in `V`. -/
  mem_left : a ∈ V
  /-- Variable `b` lies in `V`. -/
  mem_right : b ∈ V
  /-- The variables occurring in `F` are exactly `a` and `b`. -/
  occurs_iff : ∀ u, occurs u F = true ↔ u = a ∨ u = b
  /-- Every single-variable restriction of `a` collapses `F` to `≤ 1` leaf. -/
  isLe1_left : ∀ val, isLe1 (cleanRestrict1 a val (.core F)) = 1
  /-- Every single-variable restriction of `b` collapses `F` to `≤ 1` leaf. -/
  isLe1_right : ∀ val, isLe1 (cleanRestrict1 b val (.core F)) = 1
  /-- Some restriction of `a` collapses `F` to a literal on `b`. -/
  exists_lit_left : ∃ val lr, cleanRestrict1 a val (.core F) = .core lr ∧ leafVar? lr = some b
  /-- Some restriction of `b` collapses `F` to a literal on `a`. -/
  exists_lit_right : ∃ val ll, cleanRestrict1 b val (.core F) = .core ll ∧ leafVar? ll = some a

/-- Swap the two variables of a `TwoVarCollapse` witness. -/
theorem TwoVarCollapse.symm {V : List (Fin n)} {F : NnfFormula n} {a b : Fin n}
    (h : TwoVarCollapse V F a b) : TwoVarCollapse V F b a where
  ne := h.ne.symm
  mem_left := h.mem_right
  mem_right := h.mem_left
  occurs_iff u := (h.occurs_iff u).trans Or.comm
  isLe1_left := h.isLe1_right
  isLe1_right := h.isLe1_left
  exists_lit_left := h.exists_lit_right
  exists_lit_right := h.exists_lit_left

/-- Shared interface for the two negative-`Ω` 2-variable classes (`L = 2` twigs and `L = 4`
XNOR/XOR). -/
structure IsBad2Var (V : List (Fin n)) (F : NnfFormula n) : Prop where
  /-- Unadjusted one-step shrinkage inequality holds without slack. -/
  mu_le : 8 * muSum1 V (.core F) + 25 * mu F ≤ 16 * V.length * mu F
  /-- Slack-adjusted one-step inequality holds with defect at most `64`. -/
  omega_le : 8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤
    16 * V.length * mu F + 64
  /-- `F` is either a 2-leaf twig or a 4-leaf 2-variable XOR/XNOR formula. -/
  shape : F.leafCount = 2 ∨ isXnor2Bool F = true
  /-- Existence of a 2-variable collapse witness in `V`. -/
  exists_vars : ∃ a b : Fin n, TwoVarCollapse V F a b

/-- One-step shrinkage and three-variable collapse specification for clean 3-leaf formulas. -/
structure ThreeLeafStats (V : List (Fin n)) (F : NnfFormula n) : Prop where
  /-- Unadjusted one-step shrinkage has at least `33` surplus. -/
  mu_surplus : 8 * muSum1 V (.core F) + 25 * mu F + 33 ≤ 16 * V.length * mu F
  /-- Slack-adjusted one-step inequality holds with defect at most `15`. -/
  omega_le : 8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤
    16 * V.length * mu F + 15
  /-- Three distinct variables in `V` each admit a `≤ 1`-leaf clean restriction. -/
  three_vars : ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ V ∧ b ∈ V ∧ c ∈ V ∧
    (∃ β, isLe1 (cleanRestrict1 a β (.core F)) = 1) ∧
    (∃ β, isLe1 (cleanRestrict1 b β (.core F)) = 1) ∧
    (∃ β, isLe1 (cleanRestrict1 c β (.core F)) = 1)

/-- Full restriction specification for clean 2-variable 4-leaf XOR/XNOR formulas. -/
structure Xnor2Stats (V : List (Fin n)) (F : NnfFormula n) : Prop where
  /-- Shared 2-variable defect specification. -/
  bad2Var : IsBad2Var V F
  /-- Both assignments of each variable collapse `F` to a literal on the other variable. -/
  exists_both_vars : ∃ a b : Fin n, a ≠ b ∧ a ∈ V ∧ b ∈ V ∧
    (∀ u, occurs u F = true ↔ u = a ∨ u = b) ∧
    (∀ val, ∃ lr, cleanRestrict1 a val (.core F) = .core lr ∧ leafVar? lr = some b) ∧
    (∀ val, ∃ ll, cleanRestrict1 b val (.core F) = .core ll ∧ leafVar? ll = some a)

private theorem mkIsBad2Var {V : List (Fin n)} (hnd : V.Nodup)
    {F : NnfFormula n} (hc : IsClean F) (h2 : 2 ≤ F.leafCount)
    (hshape : F.leafCount = 2 ∨ isXnor2Bool F = true)
    {a b : Fin n} (hvars : TwoVarCollapse V F a b) {sa sb : Nat}
    (hsa : muExt (cleanRestrict1 a false (.core F)) +
      muExt (cleanRestrict1 a true (.core F)) = sa)
    (hsb : muExt (cleanRestrict1 b false (.core F)) +
      muExt (cleanRestrict1 b true (.core F)) = sb)
    (hle : 8 * (sa + sb) ≤ 7 * mu F) :
    IsBad2Var V F := by
  have hnd2 : ([a, b] : List (Fin n)).Nodup := by simp [hvars.ne]
  have hsub2 : [a, b] ⊆ V := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hvars.mem_left
    · exact hvars.mem_right
  have hnot_ab : ∀ i, i ∉ ([a, b] : List (Fin n)) → occurs i F = false := fun i hi =>
    Bool.eq_false_iff.mpr fun ho => hi (by simp [(hvars.occurs_iff i).mp ho])
  have hsum_mu := sum_map_add_length_mul_eq hnd hnd2 hsub2 (2 * mu F)
    (fun i => muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F)))
    (fun i _ hi => by
      simp only [cleanRestrict1_of_not_occurs i _ F hc (hnot_ab i hi), muExt]
      omega)
  have hsum_k := sum_map_add_length_mul_eq hnd hnd2 hsub2 0
    (fun i => isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F)))
    (fun i _ hi => by
      simp only [cleanRestrict1_of_not_occurs i _ F hc (hnot_ab i hi), isLe1_of_two_le h2,
        Nat.add_zero])
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hsa, hsb, hvars.isLe1_left, hvars.isLe1_right,
    Nat.add_zero] at hsum_mu hsum_k
  change muSum1 V (.core F) + _ = _ at hsum_mu
  change kLe1 V (.core F) + _ = _ at hsum_k
  have hdist : 16 * V.length * mu F = 8 * (V.length * (2 * mu F)) := by
    rw [show (16 : Nat) = 8 * 2 from rfl]
    ac_rfl
  exact ⟨by omega, by omega, hshape, ⟨a, b, hvars⟩⟩

private theorem twig_var_restrict_stats (op v : Bool) {F other : NnfFormula n} {u w : Fin n}
    (hlv : leafVar? other = some w)
    (hr : ∀ val, cleanRestrict1 u val (.core F) =
      if val = v then (if op then .core other else .const true)
      else (if op then .const false else .core other)) :
    (∀ val, isLe1 (cleanRestrict1 u val (.core F)) = 1) ∧
    (∃ val lr, cleanRestrict1 u val (.core F) = .core lr ∧ leafVar? lr = some w) ∧
    muExt (cleanRestrict1 u false (.core F)) + muExt (cleanRestrict1 u true (.core F)) = 7 := by
  have hleaf := isLeaf_of_leafVar? hlv
  refine ⟨fun val => ?_, ⟨if op then v else !v, other, ?_, hlv⟩, ?_⟩
  · rw [hr val]
    cases op <;> split_ifs <;> simp only [isLe1_const, isLe1_of_leaf hleaf]
  · rw [hr]
    cases op <;> cases v <;> rfl
  · rw [hr false, hr true]
    cases op <;> cases v <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, muExt,
      mu_leaf hleaf, Nat.zero_add, Nat.add_zero]

/-- One-step shrinkage and `kLe1` defect specification for clean twigs (`L = 2`, `μ = 16`). -/
theorem twig_stats (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (hc : IsClean F) (hsupp : SupportedOn V (.core F)) (hL : F.leafCount = 2) :
    IsBad2Var V F := by
  obtain ⟨op, l1, l2, a, b, vu, vv, rfl, hu, hv, hab, hocc_iff, hra, hrb⟩ :=
    exists_clean_twig_decomp hc hL
  have hlv1 := leafVar?_of_leafSat? hu
  have hlv2 := leafVar?_of_leafSat? hv
  have hmu : mu (if op then l1.and l2 else l1.or l2) = 16 := by
    have htw := mu_twig (isLeaf_of_leafVar? hlv1) (isLeaf_of_leafVar? hlv2)
    cases op <;> simp only [Bool.false_eq_true, ↓reduceIte, htw.1, htw.2]
  obtain ⟨hle1a, hwa, hmua⟩ := twig_var_restrict_stats op vu hlv2 hra
  obtain ⟨hle1b, hwb, hmub⟩ := twig_var_restrict_stats op vv hlv1 hrb
  exact mkIsBad2Var hnd hc (by omega) (Or.inl hL)
    ⟨hab, hsupp a ((hocc_iff a).mpr (Or.inl rfl)), hsupp b ((hocc_iff b).mpr (Or.inr rfl)),
      hocc_iff, hle1a, hle1b, hwa, hwb⟩
    hmua hmub (by omega)

/-- Three-leaf binary gate attaching literal `lit` on the left (`isLeft = true`) or right
(`isLeft = false`) of a 2-leaf twig `twig`, with top gate `.and` (`op = true`) or `.or`
(`op = false`). -/
private def mkThreeLeaf (isLeft op : Bool) (lit twig : NnfFormula n) : NnfFormula n :=
  if isLeft then (if op then lit.and twig else lit.or twig)
  else (if op then twig.and lit else twig.or lit)

/-- Gate-level cleaner combiner matching `mkThreeLeaf`. -/
private def fixThreeLeaf (isLeft op : Bool) (El Et : ExtFormula n) : ExtFormula n :=
  if op then (if isLeft then fixAnd clCore El Et else fixAnd clCore Et El)
  else (if isLeft then fixOr clCore El Et else fixOr clCore Et El)

private theorem occurs_mkThreeLeaf (isLeft op : Bool) (lit twig : NnfFormula n) (u : Fin n) :
    occurs u (mkThreeLeaf isLeft op lit twig) = (occurs u lit || occurs u twig) := by
  cases isLeft <;> cases op <;>
    simp only [mkThreeLeaf, Bool.false_eq_true, ↓reduceIte, occurs, Bool.or_comm]

private theorem cleanRestrict1_threeLeaf_step (isLeft op : Bool)
    (lit twig : NnfFormula n) (u : Fin n) (val : Bool) :
    cleanRestrict1 u val (.core (mkThreeLeaf isLeft op lit twig)) =
      fixThreeLeaf isLeft op
        (cleanRestrict1 u val (.core lit)) (cleanRestrict1 u val (.core twig)) := by
  cases isLeft <;> cases op <;>
    simp only [mkThreeLeaf, fixThreeLeaf, Bool.false_eq_true, ↓reduceIte,
      cleanRestrict1_and, cleanRestrict1_or]

/-- Restriction on the literal child's variable `a` collapses a clean 3-leaf formula to `≤ 1` leaf
for one assignment and leaves a 2-leaf twig for the opposite assignment. -/
private theorem three_leaf_var_le1_a (isLeft op : Bool) (lit twig : NnfFormula n)
    (a : Fin n) (hlit : leafVar? lit = some a) (htwig : twig.leafCount = 2) (hct : IsClean twig)
    (hsib : occurs a twig = false) :
    ∃ β, isLe1 (cleanRestrict1 a β (.core (mkThreeLeaf isLeft op lit twig))) = 1 ∧
      isLe1 (cleanRestrict1 a (!β) (.core (mkThreeLeaf isLeft op lit twig))) = 0 := by
  have ht0 (val : Bool) := cleanRestrict1_of_not_occurs a val _ hct hsib
  obtain ⟨v, hv⟩ := exists_leafSat?_of_leafVar? hlit
  refine ⟨if op then !v else v, ?_, ?_⟩ <;>
    rw [cleanRestrict1_threeLeaf_step, ht0] <;>
    rcases leafSat?_some hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases op <;> cases isLeft <;>
    simp [fixThreeLeaf, cleanRestrict1, restrictExt, cleanExt, fixAnd, fixOr, mkAnd, mkOr,
      isLe1_of_two_le (by omega : 2 ≤ twig.leafCount)]

private theorem isLe1_fixGate_lit_ne (isLeft op : Bool) (lit x : NnfFormula n)
    (a d : Fin n) (hlit : leafVar? lit = some a) (hxd : leafVar? x = some d) (had : a ≠ d) :
    isLe1 (fixThreeLeaf isLeft op (.core lit) (.core x)) = 0 := by
  have hlx := (leafCount_eq_one_iff_isLeaf lit).mpr (isLeaf_of_leafVar? hlit)
  have hdx := (leafCount_eq_one_iff_isLeaf x).mpr (isLeaf_of_leafVar? hxd)
  obtain ⟨vl, hsl⟩ := exists_leafSat?_of_leafVar? hlit
  obtain ⟨vd, hsd⟩ := exists_leafSat?_of_leafVar? hxd
  cases isLeft <;> cases op <;>
    simp only [fixThreeLeaf, Bool.false_eq_true, ↓reduceIte, fixAnd, fixAndCore, fixOr, fixOrCore,
      hsl, hsd, leafVar?_occurs hxd, leafVar?_occurs hlit, had, had.symm, decide_false] <;>
    exact isLe1_of_two_le (by simp [NnfFormula.leafCount, hlx, hdx])

private theorem isLe1_fixGate_lit_const (isLeft op : Bool) (lit : NnfFormula n)
    (hll : isLeaf lit = true) (cb : Bool) :
    isLe1 (fixThreeLeaf isLeft op (.core lit) (.const cb)) = 1 := by
  cases isLeft <;> cases op <;> cases cb <;>
    simp [fixThreeLeaf, fixAnd, fixOr, mkAnd, mkOr, isLe1_of_leaf hll]

private theorem three_leaf_var_le1_twig_var (isLeft op opt : Bool)
    (lit twig other : NnfFormula n) (a u e : Fin n) (vu : Bool)
    (hlit : leafVar? lit = some a) (hau : a ≠ u) (hae : a ≠ e) (he : leafVar? other = some e)
    (hru : ∀ val, cleanRestrict1 u val (.core twig) =
      if val = vu then (if opt then .core other else .const true)
      else (if opt then .const false else .core other)) :
    ∃ β, isLe1 (cleanRestrict1 u β (.core (mkThreeLeaf isLeft op lit twig))) = 1 ∧
      isLe1 (cleanRestrict1 u (!β) (.core (mkThreeLeaf isLeft op lit twig))) = 0 := by
  have hll := isLeaf_of_leafVar? hlit
  have hlit_not (val : Bool) := cleanRestrict1_of_leafVar?_ne val hlit hau.symm
  refine ⟨if opt then !vu else vu, ?_, ?_⟩
  · rw [cleanRestrict1_threeLeaf_step, hlit_not, hru]
    cases opt <;> cases vu <;> exact isLe1_fixGate_lit_const isLeft op lit hll _
  · rw [cleanRestrict1_threeLeaf_step, hlit_not, hru]
    cases opt <;> cases vu <;> exact isLe1_fixGate_lit_ne isLeft op lit other a e hlit he hae

/-- `kLe1 = 3` when a clean leaf on `a` meets a clean twig on `{b, c}` on either the left
(`isLeft = true`) or right (`isLeft = false`) side. -/
private theorem three_leaf_var_le1_aux (V : List (Fin n)) (hnd : V.Nodup)
    (isLeft op : Bool) (lit twig : NnfFormula n) (a : Fin n) (hlit : leafVar? lit = some a)
    (htwig : twig.leafCount = 2) (hct : IsClean twig) (hsib : occurs a twig = false)
    (hcleanF : IsClean (mkThreeLeaf isLeft op lit twig))
    (hL3 : (mkThreeLeaf isLeft op lit twig).leafCount = 3)
    (haV : a ∈ V) (hsuppt : SupportedOn V (.core twig)) :
    ∃ b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ∈ V ∧ c ∈ V ∧
      kLe1 V (.core (mkThreeLeaf isLeft op lit twig)) = 3 ∧
      (∃ β, isLe1 (cleanRestrict1 a β (.core (mkThreeLeaf isLeft op lit twig))) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 b β (.core (mkThreeLeaf isLeft op lit twig))) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 c β (.core (mkThreeLeaf isLeft op lit twig))) = 1) := by
  set F := mkThreeLeaf isLeft op lit twig
  have hk_a := three_leaf_var_le1_a isLeft op lit twig a hlit htwig hct hsib
  obtain ⟨opt, t1, t2, b, c, vb, vc, rfl, hb, hc, hbc, hocc_t, hrb, hrc⟩ :=
    exists_clean_twig_decomp hct htwig
  have hab : a ≠ b := fun e => Bool.noConfusion (hsib ▸ (hocc_t a).mpr (Or.inl e))
  have hac : a ≠ c := fun e => Bool.noConfusion (hsib ▸ (hocc_t a).mpr (Or.inr e))
  have hbV : b ∈ V := hsuppt b ((hocc_t b).mpr (Or.inl rfl))
  have hcV : c ∈ V := hsuppt c ((hocc_t c).mpr (Or.inr rfl))
  have hk_b := three_leaf_var_le1_twig_var isLeft op opt lit _ t2 a b c vb hlit hab hac
    (leafVar?_of_leafSat? hc) hrb
  have hk_c := three_leaf_var_le1_twig_var isLeft op opt lit _ t1 a c b vc hlit hac hab
    (leafVar?_of_leafSat? hb) hrc
  have hsum_of_pair (u : Fin n)
      (h : ∃ β, isLe1 (cleanRestrict1 u β (.core F)) = 1 ∧
        isLe1 (cleanRestrict1 u (!β) (.core F)) = 0) :
      isLe1 (cleanRestrict1 u false (.core F)) + isLe1 (cleanRestrict1 u true (.core F)) = 1 := by
    obtain ⟨β, h1, h0⟩ := h
    cases β <;> simp only [Bool.not_false, Bool.not_true] at h0 <;> omega
  have hnd3 : ([a, b, c] : List (Fin n)).Nodup := by simp [hab, hac, hbc]
  have hsub3 : [a, b, c] ⊆ V := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hk3 := sum_map_add_length_mul_eq hnd hnd3 hsub3 0
    (fun i => isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F)))
    (fun i _ hiabc => by
      have hne : occurs i F = false := by
        have ht0 : occurs i (if opt then t1.and t2 else t1.or t2) = false :=
          Bool.eq_false_iff.mpr fun ho => hiabc (by simp [(hocc_t i).mp ho])
        rw [occurs_mkThreeLeaf, leafVar?_occurs hlit,
          decide_eq_false (fun h => hiabc (by simp [h])), ht0, Bool.false_or]
      simp only [cleanRestrict1_of_not_occurs i _ _ hcleanF hne,
        isLe1_of_two_le (by omega : 2 ≤ F.leafCount), Nat.add_zero])
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hsum_of_pair a hk_a, hsum_of_pair b hk_b,
    hsum_of_pair c hk_c] at hk3
  change kLe1 V (.core F) + _ = _ at hk3
  exact ⟨b, c, hab, hac, hbc, hbV, hcV, by omega,
    ⟨hk_a.choose, hk_a.choose_spec.1⟩,
    ⟨hk_b.choose, hk_b.choose_spec.1⟩, ⟨hk_c.choose, hk_c.choose_spec.1⟩⟩

private theorem exists_three_leaf_decomp {F : NnfFormula n} (hL : F.leafCount = 3) :
    ∃ (isLeft op : Bool) (lit twig : NnfFormula n),
      mkThreeLeaf isLeft op lit twig = F ∧ lit.leafCount = 1 ∧ twig.leafCount = 2 := by
  cases F with
  | var _ | nvar _ => simp [NnfFormula.leafCount] at hL
  | and l r | or l r =>
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount] at hL
    rcases (by omega : (l.leafCount = 1 ∧ r.leafCount = 2) ∨ (l.leafCount = 2 ∧ r.leafCount = 1))
      with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · first | exact ⟨true, true, l, r, rfl, hl, hr⟩ | exact ⟨true, false, l, r, rfl, hl, hr⟩
    · first | exact ⟨false, true, r, l, rfl, hr, hl⟩ | exact ⟨false, false, r, l, rfl, hr, hl⟩

/-- One-step shrinkage and `kLe1` defect specification for clean three-leaf formulas (`L = 3`):
potential surplus `≥ 33`, slack-adjusted defect `≤ 15`, and three distinct variables in `V`
admitting `≤ 1`-leaf restrictions. -/
theorem three_leaf_stats (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (hc : IsClean F) (hsupp : SupportedOn V (.core F)) (hL : F.leafCount = 3) :
    ThreeLeafStats V F := by
  obtain ⟨isLeft, op, lit, twig, rfl, hlit1, htwig2⟩ := exists_three_leaf_decomp hL
  set G := mkThreeLeaf isLeft op lit twig
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    (isLeaf_iff_leafVar? lit ▸ (leafCount_eq_one_iff_isLeaf lit).mp hlit1)
  have ⟨hct, hsib⟩ : IsClean twig ∧ occurs a twig = false := by
    cases isLeft <;> cases op <;> simp only [G, mkThreeLeaf, Bool.false_eq_true, ↓reduceIte] at hc
    · cases hc with | or hl _ hs => exact ⟨hl, hs.right_not_occurs a ha⟩
    · cases hc with | and hl _ hs => exact ⟨hl, hs.right_not_occurs a ha⟩
    · cases hc with | or _ hr hs => exact ⟨hr, hs.left_not_occurs a ha⟩
    · cases hc with | and _ hr hs => exact ⟨hr, hs.left_not_occurs a ha⟩
  have hsuppt : SupportedOn V (.core twig) := fun u hu =>
    hsupp u (by simp only [extOccurs, G, occurs_mkThreeLeaf, show occurs u twig = true from hu,
      Bool.or_true])
  have haV : a ∈ V := hsupp a (by
    simp only [extOccurs, G, occurs_mkThreeLeaf, leafVar?_occurs ha, decide_true, Bool.true_or])
  have hOmt := (twig_stats V hnd twig hct hsuppt htwig2).omega_le
  have hmut : mu twig = 16 := by
    have := two_mul_tw_le_leafCount twig
    have := tw_pos_of_two_le_leafCount twig (by omega)
    unfold mu
    omega
  have hOmF : 8 * muSum1 V (.core G) + 25 * mu G + 16 * kLe1 V (.core G) ≤
      16 * V.length * mu G + 15 := by
    have hstep : 8 * muSum1 V (.core G) + 25 * mu G + 16 * kLe1 V (.core G) + 8 * mu twig ≤
        16 * V.length * mu G + 64 + 79 := by
      cases isLeft
      · have hs := one_leaf_step_R V hnd twig lit a (by omega) ha hct hsib haV 64 hOmt
        cases op <;> [exact hs.2; exact hs.1]
      · have hs := one_leaf_step_L V hnd lit twig a ha (by omega) hct hsib haV 64 hOmt
        cases op <;> [exact hs.2; exact hs.1]
    omega
  obtain ⟨b, c, hab, hac, hbc, hbV, hcV, hk3, hba, hbb, hbc_w⟩ :=
    three_leaf_var_le1_aux V hnd isLeft op lit twig a ha htwig2 hct hsib hc hL haV hsuppt
  change kLe1 V (.core G) = 3 at hk3
  exact ⟨by omega, hOmF, ⟨a, b, c, hab, hac, hbc, haV, hbV, hcV, hba, hbb, hbc_w⟩⟩

private theorem leafCount_one_of_litOpp {u v : NnfFormula n} (h : litOpp u v = true) :
    isLeaf u = true ∧ isLeaf v = true := by
  obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := litOpp_some h <;> exact ⟨rfl, rfl⟩

private theorem leafSat?_litOpp {u v : NnfFormula n} {a : Fin n} {vu : Bool}
    (h : litOpp u v = true) (hu : leafSat? u = some (a, vu)) :
    leafSat? v = some (a, !vu) := by
  rcases litOpp_some h with ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [leafSat?, Option.some.injEq, Prod.mk.injEq] at hu ⊢ <;>
    exact ⟨hu.1, by cases vu <;> simp_all⟩

/-- Four-leaf two-level formula matching the `isXnor2Bool` shape (`opOut = true` for CNF,
`opOut = false` for DNF). -/
private def mkXnor2 (opOut : Bool) (l1 l2 r1 r2 : NnfFormula n) : NnfFormula n :=
  if opOut then .and (.or l1 l2) (.or r1 r2) else .or (.and l1 l2) (.and r1 r2)

private theorem isXnor2Bool_decomp {F : NnfFormula n} (h : isXnor2Bool F = true) :
    ∃ (opOut : Bool) (l1 l2 r1 r2 : NnfFormula n) (a b : Fin n),
      F = mkXnor2 opOut l1 l2 r1 r2 ∧
      leafVar? l1 = some a ∧ leafVar? l2 = some b ∧ a ≠ b ∧
      isComplementaryTwigPair l1 l2 r1 r2 = true := by
  have hstep (l1 l2 r1 r2 : NnfFormula n)
      (hb : (match leafVar? l1, leafVar? l2 with
        | some a, some b => decide (a ≠ b) && isComplementaryTwigPair l1 l2 r1 r2
        | _, _ => false) = true) :
      ∃ a b, leafVar? l1 = some a ∧ leafVar? l2 = some b ∧ a ≠ b ∧
        isComplementaryTwigPair l1 l2 r1 r2 = true := by
    cases hl1 : leafVar? l1 <;> cases hl2 : leafVar? l2 <;> simp_all
  match F, h with
  | .or (.and l1 l2) (.and r1 r2), h =>
    obtain ⟨a, b, hl1, hl2, hab, hp⟩ := hstep l1 l2 r1 r2 h
    exact ⟨false, l1, l2, r1, r2, a, b, rfl, hl1, hl2, hab, hp⟩
  | .and (.or l1 l2) (.or r1 r2), h =>
    obtain ⟨a, b, hl1, hl2, hab, hp⟩ := hstep l1 l2 r1 r2 h
    exact ⟨true, l1, l2, r1, r2, a, b, rfl, hl1, hl2, hab, hp⟩

private theorem isXnor2Bool_leaves {l1 l2 r1 r2 : NnfFormula n} {a b : Fin n}
    (hl1 : leafVar? l1 = some a) (hl2 : leafVar? l2 = some b)
    (hpair : isComplementaryTwigPair l1 l2 r1 r2 = true) :
    isLeaf l1 = true ∧ isLeaf l2 = true ∧ isLeaf r1 = true ∧ isLeaf r2 = true := by
  simp only [isComplementaryTwigPair, Bool.or_eq_true, Bool.and_eq_true] at hpair
  rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · exact ⟨isLeaf_of_leafVar? hl1, isLeaf_of_leafVar? hl2,
      (leafCount_one_of_litOpp hp1).2, (leafCount_one_of_litOpp hp2).2⟩
  · exact ⟨isLeaf_of_leafVar? hl1, isLeaf_of_leafVar? hl2,
      (leafCount_one_of_litOpp hp2).2, (leafCount_one_of_litOpp hp1).2⟩

theorem mu_of_isXnor2Bool {F : NnfFormula n} (h : isXnor2Bool F = true) :
    mu F = 32 := by
  obtain ⟨opOut, l1, l2, r1, r2, _, _, rfl, hl1, hl2, _, hpair⟩ := isXnor2Bool_decomp h
  obtain ⟨h1f, h2f, h3f, h4f⟩ := isXnor2Bool_leaves hl1 hl2 hpair
  have h1c := (leafCount_eq_one_iff_isLeaf l1).mpr h1f
  have h2c := (leafCount_eq_one_iff_isLeaf l2).mpr h2f
  have h3c := (leafCount_eq_one_iff_isLeaf r1).mpr h3f
  have h4c := (leafCount_eq_one_iff_isLeaf r2).mpr h4f
  cases opOut <;>
    simp [mkXnor2, mu, tw, NnfFormula.leafCount, h1f, h2f, h3f, h4f, h1c, h2c, h3c, h4c,
      show isLeaf (l1.and l2) = false from rfl, show isLeaf (r1.and r2) = false from rfl,
      show isLeaf (l1.or l2) = false from rfl, show isLeaf (r1.or r2) = false from rfl]

theorem leafCount_of_isXnor2Bool {F : NnfFormula n} (h : isXnor2Bool F = true) :
    F.leafCount = 4 := by
  obtain ⟨opOut, l1, l2, r1, r2, _, _, rfl, hl1, hl2, _, hpair⟩ := isXnor2Bool_decomp h
  obtain ⟨h1f, h2f, h3f, h4f⟩ := isXnor2Bool_leaves hl1 hl2 hpair
  cases opOut <;> simp [mkXnor2, NnfFormula.leafCount, (leafCount_eq_one_iff_isLeaf _).mpr h1f,
    (leafCount_eq_one_iff_isLeaf _).mpr h2f, (leafCount_eq_one_iff_isLeaf _).mpr h3f,
    (leafCount_eq_one_iff_isLeaf _).mpr h4f]

private theorem xnor2_gate_restrict (opOut v : Bool) (y : Fin n)
    (ly ry : NnfFormula n) (hly : leafVar? ly = some y) (hry : leafVar? ry = some y)
    (EL ER : ExtFormula n) (val : Bool)
    (hL : EL = if val = v then (if !opOut then .core ly else .const true)
               else (if !opOut then .const false else .core ly))
    (hR : ER = if val = !v then (if !opOut then .core ry else .const true)
               else (if !opOut then .const false else .core ry)) :
    ∃ lr, (if opOut then fixAnd clCore EL ER else fixOr clCore EL ER) = .core lr ∧
      leafVar? lr = some y := by
  subst hL hR
  cases opOut <;> cases v <;> cases val
  all_goals first
    | exact ⟨ly, rfl, hly⟩
    | exact ⟨ry, rfl, hry⟩

private theorem xnor2_branch_spec (opOut : Bool)
    (l1 l2 r1 r2 ra rb : NnfFormula n) (a b : Fin n) (v1 v2 : Bool)
    (hl1 : leafVar? l1 = some a) (hl2 : leafVar? l2 = some b) (hab : a ≠ b)
    (hsl1 : leafSat? l1 = some (a, v1)) (hsl2 : leafSat? l2 = some (b, v2))
    (hsra : leafSat? ra = some (a, !v1)) (hsrb : leafSat? rb = some (b, !v2))
    (hr_eq : (r1 = ra ∧ r2 = rb) ∨ (r1 = rb ∧ r2 = ra)) :
    (∀ u, occurs u (mkXnor2 opOut l1 l2 r1 r2) = true ↔ u = a ∨ u = b) ∧
    (∀ val, ∃ lr, cleanRestrict1 a val (.core (mkXnor2 opOut l1 l2 r1 r2)) = .core lr ∧
      leafVar? lr = some b) ∧
    (∀ val, ∃ ll, cleanRestrict1 b val (.core (mkXnor2 opOut l1 l2 r1 r2)) = .core ll ∧
      leafVar? ll = some a) := by
  set F := mkXnor2 opOut l1 l2 r1 r2
  set tL := if !opOut then l1.and l2 else l1.or l2
  set tR := if !opOut then r1.and r2 else r1.or r2
  have hrva := leafVar?_of_leafSat? hsra
  have hrvb := leafVar?_of_leafSat? hsrb
  have hL := cleanRestrict1_twig_gate (!opOut) hsl1 hsl2 hab
  have hR : (∀ val, cleanRestrict1 a val (.core tR) =
      if val = !v1 then (if !opOut then .core rb else .const true)
      else (if !opOut then .const false else .core rb)) ∧
    (∀ val, cleanRestrict1 b val (.core tR) =
      if val = !v2 then (if !opOut then .core ra else .const true)
      else (if !opOut then .const false else .core ra)) := by
    rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cleanRestrict1_twig_gate (!opOut) hsra hsrb hab
    · exact (cleanRestrict1_twig_gate (!opOut) hsrb hsra hab.symm).symm
  have hoccF (u : Fin n) : occurs u F = true ↔ u = a ∨ u = b := by
    have hFocc : occurs u F = ((occurs u l1 || occurs u l2) || (occurs u r1 || occurs u r2)) := by
      cases opOut <;> rfl
    rw [hFocc, leafVar?_occurs hl1 u, leafVar?_occurs hl2 u]
    rcases hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [leafVar?_occurs hrva u, leafVar?_occurs hrvb u, Bool.or_eq_true,
        decide_eq_true_eq] <;>
      exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp, by rintro (rfl | rfl) <;> simp⟩
  have hgate (x : Fin n) (val : Bool) : cleanRestrict1 x val (.core F) =
      if opOut then
        fixAnd clCore (cleanRestrict1 x val (.core tL)) (cleanRestrict1 x val (.core tR))
      else fixOr clCore (cleanRestrict1 x val (.core tL)) (cleanRestrict1 x val (.core tR)) := by
    cases opOut <;>
      simp only [F, tL, tR, mkXnor2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        cleanRestrict1_or, cleanRestrict1_and]
  exact ⟨hoccF,
    fun val => hgate a val ▸ xnor2_gate_restrict opOut v1 b l2 rb hl2 hrvb _ _ val
      (hL.1 val) (hR.1 val),
    fun val => hgate b val ▸ xnor2_gate_restrict opOut v2 a l1 ra hl1 hrva _ _ val
      (hL.2 val) (hR.2 val)⟩

/-- One-step shrinkage and `kLe1` defect specification for clean two-variable four-leaf XOR/XNOR
formulas (`isXnor2Bool F = true`, `L = 4`, `μ = 32`), together with single-literal restriction
witnesses under both assignments of each variable. -/
theorem xnor2_stats (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (hc : IsClean F) (hsupp : SupportedOn V (.core F)) (hx : isXnor2Bool F = true) :
    Xnor2Stats V F := by
  obtain ⟨opOut, l1, l2, r1, r2, a, b, rfl, hl1, hl2, hab, hpair⟩ := isXnor2Bool_decomp hx
  set F := mkXnor2 opOut l1 l2 r1 r2
  obtain ⟨v1, hsl1⟩ := exists_leafSat?_of_leafVar? hl1
  obtain ⟨v2, hsl2⟩ := exists_leafSat?_of_leafVar? hl2
  simp only [isComplementaryTwigPair, Bool.or_eq_true, Bool.and_eq_true] at hpair
  obtain ⟨hocc_iff, hwa, hwb⟩ :
      (∀ u, occurs u F = true ↔ u = a ∨ u = b) ∧
      (∀ val, ∃ lr, cleanRestrict1 a val (.core F) = .core lr ∧ leafVar? lr = some b) ∧
      (∀ val, ∃ ll, cleanRestrict1 b val (.core F) = .core ll ∧ leafVar? ll = some a) := by
    rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact xnor2_branch_spec opOut l1 l2 r1 r2 r1 r2 a b v1 v2 hl1 hl2 hab hsl1 hsl2
        (leafSat?_litOpp hp1 hsl1) (leafSat?_litOpp hp2 hsl2) (Or.inl ⟨rfl, rfl⟩)
    · exact xnor2_branch_spec opOut l1 l2 r1 r2 r2 r1 a b v1 v2 hl1 hl2 hab hsl1 hsl2
        (leafSat?_litOpp hp1 hsl1) (leafSat?_litOpp hp2 hsl2) (Or.inr ⟨rfl, rfl⟩)
  have hvar (u v : Fin n)
      (hwu : ∀ val, ∃ w, cleanRestrict1 u val (.core F) = .core w ∧ leafVar? w = some v) :
      (∀ val, isLe1 (cleanRestrict1 u val (.core F)) = 1) ∧
      muExt (cleanRestrict1 u false (.core F)) + muExt (cleanRestrict1 u true (.core F)) = 14 := by
    refine ⟨fun val => ?_, ?_⟩
    · obtain ⟨w, hw, hvw⟩ := hwu val
      exact hw ▸ isLe1_of_leaf (isLeaf_of_leafVar? hvw)
    · obtain ⟨wf, hwf, hvwf⟩ := hwu false
      obtain ⟨wt, hwt, hvwt⟩ := hwu true
      rw [hwf, hwt, muExt, muExt, mu_leaf (isLeaf_of_leafVar? hvwf),
        mu_leaf (isLeaf_of_leafVar? hvwt)]
  obtain ⟨hle1a, hmua⟩ := hvar a b hwa
  obtain ⟨hle1b, hmub⟩ := hvar b a hwb
  have haV : a ∈ V := hsupp a ((hocc_iff a).mpr (Or.inl rfl))
  have hbV : b ∈ V := hsupp b ((hocc_iff b).mpr (Or.inr rfl))
  have hmuF : mu F = 32 := mu_of_isXnor2Bool hx
  have h4 : F.leafCount = 4 := leafCount_of_isXnor2Bool hx
  exact ⟨mkIsBad2Var hnd hc (by omega) (Or.inr hx)
      ⟨hab, haV, hbV, hocc_iff, hle1a, hle1b, ⟨false, hwa false⟩, ⟨false, hwb false⟩⟩
      hmua hmub (by omega),
    ⟨a, b, hab, haV, hbV, hocc_iff, hwa, hwb⟩⟩

end Cslib.Circuits.Boolean.PatersonZwick
