/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson

/-!
# Formula depth and size of partial functions

A *partial* Boolean function `f : BitString n → Option Bool` is `none` outside its domain. A De
Morgan formula computes it (`Formula.ComputesPartial`) when it agrees with `f` wherever `f` is
defined. `partialFormulaDepth f : ℕ∞` is the least depth of such a formula, with negations and
constants free, and `partialFormulaSize f : ℕ∞` is the least input-leaf count (`Formula.leafSize`).
More generally, `sepFormulaDepth X Y : ℕ∞` and `sepFormulaSize X Y : ℕ∞` measure the least depth
and leaf size of a De Morgan formula separating `X` from `Y` (`Formula.Separates`), evaluating to
`⊤` when `X` and `Y` overlap (`¬ Disjoint X Y`). For a total function, `partialFormulaDepth` and
`partialFormulaSize` agree with `formulaDepth` (`partialFormulaDepth_some`) and `formulaSize`
(`partialFormulaSize_some`).

The Karchmer–Wigderson game of `f` (`kwRelation f`) gives Alice an input in `f⁻¹(1)` and Bob one
in `f⁻¹(0)`, as elements of the subtypes, and asks for a coordinate where they differ. The
Karchmer–Wigderson theorem holds for arbitrary promise pairs (`sepFormulaDepth_eq_ecomplexity`,
with both sides `⊤` when `X` and `Y` overlap) and for partial functions
(`partialFormulaDepth_eq_ecomplexity`) [KarchmerWigderson1990]; this is the form used by
[ChukhinKulikovMihajlinSmal2026], Definition 3.1 and Theorem 3.2 (printed p. 7; PDF p. 8), whose
`KW_f` gives Alice the input in `f⁻¹(0)` instead; the two games differ by exchanging the players.

## Main definitions

* `Cslib.Circuits.Formula.Separates`: a formula evaluates to `true` on `X` and `false` on `Y`.
* `Cslib.Circuits.Formula.ComputesPartial`: a formula agrees with a partial function on its
  domain.
* `Cslib.Circuits.Boolean.sepFormulaDepth`, `Cslib.Circuits.Boolean.sepFormulaSize`: least depth
  and leaf size (in `ℕ∞`, `⊤` on overlapping sets) of a formula separating `X` from `Y`.
* `Cslib.Circuits.Boolean.partialFormulaDepth`: the formula depth of a partial function, in `ℕ∞`.
* `Cslib.Circuits.Boolean.partialFormulaSize`: the least leaf size of a formula computing a
  partial function, in `ℕ∞`.
* `Cslib.Circuits.Boolean.kwRelation`: the Karchmer–Wigderson game of a partial function.

## Main results

* `Cslib.Circuits.Boolean.sepFormulaDepth_eq_top_iff`,
  `Cslib.Circuits.Boolean.sepFormulaSize_eq_top_iff`: separating depth and leaf size are `⊤`
  exactly when `X` and `Y` overlap.
* `Cslib.Circuits.Boolean.sepFormulaDepth_eq_ecomplexity`: Karchmer–Wigderson theorem for
  arbitrary pairs `(X, Y)` of input sets, including overlapping pairs (`⊤ = ⊤`).
* `Cslib.Circuits.Boolean.partialFormulaDepth_some`: on total functions it is `formulaDepth`.
* `Cslib.Circuits.Boolean.partialFormulaSize_some`: on total functions it is `formulaSize`.
* `Cslib.Circuits.Boolean.exists_computesPartial_const_of_isEmpty`: a constant formula computes a
  function that is nowhere `true` or nowhere `false`.
* `Cslib.Circuits.Boolean.partialFormulaDepth_eq_ecomplexity`: the Karchmer–Wigderson theorem
  for partial functions.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
-/

public section

namespace Cslib.Circuits

open Boolean Cslib.Communication

variable {n : ℕ}

/-- A De Morgan formula separates `X` from `Y` when it evaluates to `true` on `X` and `false` on
`Y`. No formula separates overlapping sets (`¬ Disjoint X Y`). -/
@[expose] def Formula.Separates (F : Formula signature n) (X Y : Set (BitString n)) : Prop :=
  (∀ x ∈ X, F.eval interpretation x = true) ∧ (∀ y ∈ Y, F.eval interpretation y = false)

/-- A De Morgan formula computes the partial function `f` when it agrees with `f` wherever `f` is
defined. -/
@[expose] def Formula.ComputesPartial (F : Formula signature n) (f : BitString n → Option Bool) :
    Prop :=
  ∀ x b, f x = some b → F.eval interpretation x = b

namespace Boolean

variable {f : BitString n → Option Bool}

/-- Computing a partial function `f` is equivalent to separating `f⁻¹(1)` from `f⁻¹(0)`. -/
theorem _root_.Cslib.Circuits.Formula.computesPartial_iff_separates {F : Formula signature n} :
    F.ComputesPartial f ↔ F.Separates {x | f x = some true} {y | f y = some false} := by
  constructor
  · intro h
    exact ⟨fun x hx => h x true hx, fun y hy => h y false hy⟩
  · rintro ⟨hT, hF⟩ x (_ | _) hx
    · exact hF x hx
    · exact hT x hx

/-- A De Morgan formula separates `X` from `Y` if and only if `X` and `Y` are disjoint. -/
theorem exists_separates_iff_disjoint {X Y : Set (BitString n)} :
    (∃ F : Formula signature n, F.Separates X Y) ↔ Disjoint X Y := by
  constructor
  · rintro ⟨F, hT, hF⟩
    exact Set.disjoint_left.2 fun x hxX hxY =>
      Bool.noConfusion ((hT x hxX).symm.trans (hF x hxY))
  · intro hXY
    classical
    obtain ⟨F, hF⟩ := Formula.exists_computes fun x : BitString n => decide (x ∈ X)
    refine ⟨F, fun x hx => ?_, fun y hy => ?_⟩
    · simpa [hx] using hF x
    · have hyX : y ∉ X := Set.disjoint_right.1 hXY hy
      simpa [hyX] using hF y

/-- The least depth of a De Morgan formula separating `X` from `Y`, with negations and constants
free, or `⊤` when `X` and `Y` overlap (`¬ Disjoint X Y`). -/
noncomputable def sepFormulaDepth (X Y : Set (BitString n)) : ℕ∞ :=
  ⨅ F : {F : Formula signature n // F.Separates X Y}, (F.val.depthWith binaryCost : ℕ∞)

/-- The separating formula depth is at most the depth of every formula separating `X` from `Y`. -/
theorem sepFormulaDepth_le {X Y : Set (BitString n)} {F : Formula signature n}
    (hF : F.Separates X Y) : sepFormulaDepth X Y ≤ F.depthWith binaryCost :=
  iInf_le_of_le ⟨F, hF⟩ le_rfl

/-- Lower bounds on `sepFormulaDepth X Y` are lower bounds on the depth of every separating
formula, including when `X` and `Y` overlap (`sepFormulaDepth X Y = ⊤`). -/
theorem le_sepFormulaDepth_iff {X Y : Set (BitString n)} {k : ℕ∞} :
    k ≤ sepFormulaDepth X Y ↔ ∀ F : Formula signature n, F.Separates X Y →
      k ≤ F.depthWith binaryCost := by
  simp only [sepFormulaDepth, le_iInf_iff, Subtype.forall]

/-- Separating formula depth is finite if and only if `X` and `Y` are disjoint. -/
theorem sepFormulaDepth_ne_top_iff {X Y : Set (BitString n)} :
    sepFormulaDepth X Y ≠ ⊤ ↔ Disjoint X Y := by
  rw [sepFormulaDepth, ENat.iInf_natCast_ne_top, nonempty_subtype, exists_separates_iff_disjoint]

/-- Separating formula depth is `⊤` if and only if `X` and `Y` overlap (`¬ Disjoint X Y`). -/
theorem sepFormulaDepth_eq_top_iff {X Y : Set (BitString n)} :
    sepFormulaDepth X Y = ⊤ ↔ ¬ Disjoint X Y := by
  rw [← not_iff_not, not_not]
  exact sepFormulaDepth_ne_top_iff

/-- **The Karchmer–Wigderson theorem for promise pairs `(X, Y)`.** The least depth of a De Morgan
formula separating `X` from `Y` equals the communication complexity of `DiffersAt` on `X × Y`,
including overlapping pairs (`⊤ = ⊤`). -/
theorem sepFormulaDepth_eq_ecomplexity [NeZero n] (X Y : Set (BitString n)) :
    sepFormulaDepth X Y = Communication.Protocol.ecomplexity DiffersAt X Y := by
  refine le_antisymm (Communication.Protocol.le_ecomplexity_iff.2 fun p hp => ?_) ?_
  · refine (sepFormulaDepth_le (F := p.kwFormula X Y)
      ⟨fun x hx => Communication.Protocol.eval_kwFormula_of_mem_left hp hx,
       fun y hy => Communication.Protocol.eval_kwFormula_of_mem_right hp hy⟩).trans ?_
    exact ENat.natCast_le_natCast.2 (p.depthWith_kwFormula_le X Y)
  · refine le_sepFormulaDepth_iff.2 fun F hF => ?_
    refine (Communication.Protocol.ecomplexity_le_depth (p := F.kwProtocol true)
      fun x hx y hy => F.differsAt_run_kwProtocol true (hF.1 x hx) (hF.2 y hy)).trans ?_
    exact ENat.natCast_le_natCast.2 (F.depth_kwProtocol_le true)

/-- The least leaf size of a De Morgan formula separating `X` from `Y`, or `⊤` when `X` and `Y`
overlap (`¬ Disjoint X Y`). -/
noncomputable def sepFormulaSize (X Y : Set (BitString n)) : ℕ∞ :=
  ⨅ F : {F : Formula signature n // F.Separates X Y}, (F.val.leafSize : ℕ∞)

/-- The separating formula leaf size is at most the leaf size of every separating formula. -/
theorem sepFormulaSize_le {X Y : Set (BitString n)} {F : Formula signature n}
    (hF : F.Separates X Y) : sepFormulaSize X Y ≤ F.leafSize :=
  iInf_le_of_le ⟨F, hF⟩ le_rfl

/-- Lower bounds on `sepFormulaSize X Y` are lower bounds on the leaf size of every separating
formula, including when `X` and `Y` overlap (`sepFormulaSize X Y = ⊤`). -/
theorem le_sepFormulaSize_iff {X Y : Set (BitString n)} {k : ℕ∞} :
    k ≤ sepFormulaSize X Y ↔ ∀ F : Formula signature n, F.Separates X Y → k ≤ F.leafSize := by
  simp only [sepFormulaSize, le_iInf_iff, Subtype.forall]

/-- Separating formula leaf size is finite if and only if `X` and `Y` are disjoint. -/
theorem sepFormulaSize_ne_top_iff {X Y : Set (BitString n)} :
    sepFormulaSize X Y ≠ ⊤ ↔ Disjoint X Y := by
  rw [sepFormulaSize, ENat.iInf_natCast_ne_top, nonempty_subtype, exists_separates_iff_disjoint]

/-- Separating formula leaf size is `⊤` if and only if `X` and `Y` overlap (`¬ Disjoint X Y`). -/
theorem sepFormulaSize_eq_top_iff {X Y : Set (BitString n)} :
    sepFormulaSize X Y = ⊤ ↔ ¬ Disjoint X Y := by
  rw [← not_iff_not, not_not]
  exact sepFormulaSize_ne_top_iff

/-- A formula computing a total function computes it as a partial function. -/
theorem _root_.Cslib.Circuits.Formula.Computes.computesPartial {F : Formula signature n}
    {g : BooleanFunction n} (hF : F.Computes interpretation g) :
    F.ComputesPartial fun x => some (g x) :=
  fun x _ h => (hF x).trans (Option.some_injective _ h)

/-- Every partial function has a De Morgan formula: one for any total extension. -/
theorem exists_computesPartial (f : BitString n → Option Bool) :
    ∃ F : Formula signature n, F.ComputesPartial f := by
  obtain ⟨F, hF⟩ := Formula.exists_computes fun x => (f x).getD false
  exact ⟨F, fun x b h => by simp [hF x, h]⟩

/-- The least depth of a De Morgan formula computing the partial function `f`, with negations and
constants free, in `ℕ∞`. -/
noncomputable def partialFormulaDepth (f : BitString n → Option Bool) : ℕ∞ :=
  ⨅ F : {F : Formula signature n // F.ComputesPartial f}, (F.val.depthWith binaryCost : ℕ∞)

/-- The partial formula depth is at most the depth of every formula computing the function. -/
theorem partialFormulaDepth_le {F : Formula signature n} (hF : F.ComputesPartial f) :
    partialFormulaDepth f ≤ F.depthWith binaryCost :=
  iInf_le_of_le ⟨F, hF⟩ le_rfl

/-- Lower bounds on `partialFormulaDepth f` are lower bounds on the depth of every formula
computing `f`. -/
theorem le_partialFormulaDepth_iff {k : ℕ∞} :
    k ≤ partialFormulaDepth f ↔ ∀ F : Formula signature n, F.ComputesPartial f →
      k ≤ F.depthWith binaryCost := by
  simp only [partialFormulaDepth, le_iInf_iff, Subtype.forall]

/-- `partialFormulaDepth f` coincides with `sepFormulaDepth` on `f⁻¹(1)` and `f⁻¹(0)`. -/
theorem partialFormulaDepth_eq_sepFormulaDepth (f : BitString n → Option Bool) :
    partialFormulaDepth f = sepFormulaDepth {x | f x = some true} {y | f y = some false} :=
  le_antisymm
    (le_sepFormulaDepth_iff.2 fun _ hF =>
      partialFormulaDepth_le (Formula.computesPartial_iff_separates.2 hF))
    (le_partialFormulaDepth_iff.2 fun _ hF =>
      sepFormulaDepth_le (Formula.computesPartial_iff_separates.1 hF))

/-- Every partial function has finite formula depth. -/
theorem partialFormulaDepth_ne_top (f : BitString n → Option Bool) :
    partialFormulaDepth f ≠ ⊤ := by
  rw [partialFormulaDepth, ENat.iInf_natCast_ne_top, nonempty_subtype]
  exact exists_computesPartial f

/-- Some formula attains the partial formula depth. -/
theorem exists_computesPartial_depthWith_eq (f : BitString n → Option Bool) :
    ∃ F : Formula signature n, F.ComputesPartial f ∧
      (F.depthWith binaryCost : ℕ∞) = partialFormulaDepth f := by
  have : Nonempty {F : Formula signature n // F.ComputesPartial f} :=
    nonempty_subtype.2 (exists_computesPartial f)
  obtain ⟨⟨F, hF⟩, hd⟩ := ENat.exists_eq_iInf
    fun F : {F : Formula signature n // F.ComputesPartial f} => (F.val.depthWith binaryCost : ℕ∞)
  exact ⟨F, hF, hd⟩

/-- On a total function, the partial formula depth is the formula depth. -/
theorem partialFormulaDepth_some (g : BooleanFunction n) :
    partialFormulaDepth (fun x => some (g x)) = formulaDepth g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hd⟩ := exists_computes_depthWith_eq_formulaDepth g
    exact (partialFormulaDepth_le hF.computesPartial).trans_eq (congrArg Nat.cast hd)
  · exact le_partialFormulaDepth_iff.2 fun _ hF =>
      ENat.natCast_le_natCast.2 (formulaDepth_le fun x => hF x _ rfl)

/-- The least leaf size of a De Morgan formula computing the partial function `f`, the source's
`L(f)`, in `ℕ∞`. -/
noncomputable def partialFormulaSize (f : BitString n → Option Bool) : ℕ∞ :=
  ⨅ F : {F : Formula signature n // F.ComputesPartial f}, (F.val.leafSize : ℕ∞)

/-- The partial formula size is at most the leaf size of every formula computing the function. -/
theorem partialFormulaSize_le {F : Formula signature n} (hF : F.ComputesPartial f) :
    partialFormulaSize f ≤ F.leafSize :=
  iInf_le_of_le ⟨F, hF⟩ le_rfl

/-- Lower bounds on `partialFormulaSize f` are lower bounds on the leaf size of every formula
computing `f`. -/
theorem le_partialFormulaSize_iff {k : ℕ∞} :
    k ≤ partialFormulaSize f ↔ ∀ F : Formula signature n, F.ComputesPartial f → k ≤ F.leafSize := by
  simp only [partialFormulaSize, le_iInf_iff, Subtype.forall]

/-- `partialFormulaSize f` coincides with `sepFormulaSize` on `f⁻¹(1)` and `f⁻¹(0)`. -/
theorem partialFormulaSize_eq_sepFormulaSize (f : BitString n → Option Bool) :
    partialFormulaSize f = sepFormulaSize {x | f x = some true} {y | f y = some false} :=
  le_antisymm
    (le_sepFormulaSize_iff.2 fun _ hF =>
      partialFormulaSize_le (Formula.computesPartial_iff_separates.2 hF))
    (le_partialFormulaSize_iff.2 fun _ hF =>
      sepFormulaSize_le (Formula.computesPartial_iff_separates.1 hF))

/-- Every partial function has finite formula leaf size. -/
theorem partialFormulaSize_ne_top (f : BitString n → Option Bool) :
    partialFormulaSize f ≠ ⊤ := by
  rw [partialFormulaSize, ENat.iInf_natCast_ne_top, nonempty_subtype]
  exact exists_computesPartial f

/-- Some formula attains the partial formula size. -/
theorem exists_computesPartial_leafSize_eq (f : BitString n → Option Bool) :
    ∃ F : Formula signature n, F.ComputesPartial f ∧
      (F.leafSize : ℕ∞) = partialFormulaSize f := by
  have : Nonempty {F : Formula signature n // F.ComputesPartial f} :=
    nonempty_subtype.2 (exists_computesPartial f)
  obtain ⟨⟨F, hF⟩, hL⟩ := ENat.exists_eq_iInf
    fun F : {F : Formula signature n // F.ComputesPartial f} => (F.val.leafSize : ℕ∞)
  exact ⟨F, hF, hL⟩

/-- On a total function, the partial formula size is the formula size. -/
theorem partialFormulaSize_some (g : BooleanFunction n) :
    partialFormulaSize (fun x => some (g x)) = formulaSize g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq g
    exact (partialFormulaSize_le hF.computesPartial).trans_eq (congrArg Nat.cast hL)
  · exact le_partialFormulaSize_iff.2 fun _ hF =>
      ENat.natCast_le_natCast.2 (formulaSize_le fun x => hF x _ rfl)

/-- The Karchmer–Wigderson game of a partial function: Alice holds an input in `f⁻¹(1)`, Bob one
in `f⁻¹(0)`, and they must name a coordinate where the two differ. -/
@[expose] def kwRelation (f : BitString n → Option Bool) :
    {x // f x = some true} → {y // f y = some false} → Fin n → Prop :=
  fun x y i => DiffersAt x.val y.val i

/-- The Karchmer–Wigderson game of a partial function is total. -/
theorem kwRelation_total (x : {x // f x = some true}) (y : {y // f y = some false}) :
    ∃ i, kwRelation f x y i := by
  have hne : x.val ≠ y.val := fun hxy => by simpa [hxy, y.property] using x.property
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i, hi⟩

/-- A formula computing `f` gives a protocol for its Karchmer–Wigderson game with at most as many
bits as the formula has AND and OR gates on a path. -/
theorem exists_kwProtocol_of_computesPartial [NeZero n] {F : Formula signature n}
    (hF : F.ComputesPartial f) :
    ∃ p : Communication.Protocol {x // f x = some true} {y // f y = some false} (Fin n),
      p.Solves (kwRelation f) Set.univ Set.univ ∧ p.depth ≤ F.depthWith binaryCost :=
  ⟨(F.kwProtocol true).comap Subtype.val Subtype.val, fun x _ y _ => by
    simpa [kwRelation] using
      F.differsAt_run_kwProtocol true (hF _ _ x.property) (hF _ _ y.property),
    by simpa using F.depth_kwProtocol_le true⟩

/-- If `f` is nowhere `true`, or nowhere `false`, a constant formula computes it. -/
theorem exists_computesPartial_const_of_isEmpty
    (h : IsEmpty {x // f x = some true} ∨ IsEmpty {y // f y = some false}) :
    ∃ F : Formula signature n, F.ComputesPartial f ∧ F.depthWith binaryCost = 0 := by
  rcases h with h | h
  · refine ⟨.const false, fun x b hx => ?_, by simp⟩
    cases b
    · simp
    · exact (h.false ⟨x, hx⟩).elim
  · refine ⟨.const true, fun x b hx => ?_, by simp⟩
    cases b
    · exact (h.false ⟨x, hx⟩).elim
    · simp

/-- If `f` is nowhere `true`, or nowhere `false`, its partial formula depth is zero. -/
theorem partialFormulaDepth_eq_zero_of_isEmpty
    (h : IsEmpty {x // f x = some true} ∨ IsEmpty {y // f y = some false}) :
    partialFormulaDepth f = 0 :=
  let ⟨_, hF, hd⟩ := exists_computesPartial_const_of_isEmpty h
  le_antisymm ((partialFormulaDepth_le hF).trans_eq (by simp [hd])) bot_le

open scoped Classical in
/-- A protocol for the Karchmer–Wigderson game of `f` gives a formula computing `f` with at most
as many AND and OR gates on a path as the protocol sends bits: `Protocol.kwFormula` of the
protocol run on `f⁻¹(1) × f⁻¹(0)`, or a constant when one side is empty. -/
theorem exists_computesPartial_of_solves
    {p : Communication.Protocol {x // f x = some true} {y // f y = some false} (Fin n)}
    (hp : p.Solves (kwRelation f) Set.univ Set.univ) :
    ∃ F : Formula signature n, F.ComputesPartial f ∧ F.depthWith binaryCost ≤ p.depth := by
  by_cases h : IsEmpty {x // f x = some true} ∨ IsEmpty {y // f y = some false}
  · obtain ⟨F, hF, hd⟩ := exists_computesPartial_const_of_isEmpty h
    exact ⟨F, hF, hd.trans_le (Nat.zero_le _)⟩
  simp only [not_or, not_isEmpty_iff] at h
  obtain ⟨hA, hB⟩ := h
  obtain ⟨x₀⟩ := hA
  obtain ⟨y₀⟩ := hB
  let a : BitString n → {x // f x = some true} := fun x => if h : f x = some true then ⟨x, h⟩
    else x₀
  let b : BitString n → {y // f y = some false} := fun y => if h : f y = some false then ⟨y, h⟩
    else y₀
  set q : KWProtocol (Fin n) := p.comap a b
  have hq : q.Solves DiffersAt {x | f x = some true} {y | f y = some false} := by
    intro x hx y hy
    have := hp (a x) trivial (b y) trivial
    simp only [Set.mem_ofPred_eq] at hx hy
    simpa [q, a, b, hx, hy, kwRelation] using this
  refine ⟨q.kwFormula {x | f x = some true} {y | f y = some false}, fun x c h => ?_,
    by simpa [q] using q.depthWith_kwFormula_le _ _⟩
  cases c
  · exact Communication.Protocol.eval_kwFormula_of_mem_right hq h
  · exact Communication.Protocol.eval_kwFormula_of_mem_left hq h

/-- **The Karchmer–Wigderson theorem for partial functions.** The least depth of a De Morgan
formula computing a partial function of at least one bit, with negations free, is the
communication complexity of its Karchmer–Wigderson game. -/
theorem partialFormulaDepth_eq_ecomplexity [NeZero n] (f : BitString n → Option Bool) :
    partialFormulaDepth f =
      Communication.Protocol.ecomplexity (kwRelation f) Set.univ Set.univ := by
  refine le_antisymm (Communication.Protocol.le_ecomplexity_iff.2 fun p hp => ?_) ?_
  · obtain ⟨F, hF, hd⟩ := exists_computesPartial_of_solves hp
    exact (partialFormulaDepth_le hF).trans (ENat.natCast_le_natCast.2 hd)
  · obtain ⟨F, hF, hd⟩ := exists_computesPartial_depthWith_eq f
    obtain ⟨p, hp, hpd⟩ := exists_kwProtocol_of_computesPartial hF
    exact (Communication.Protocol.ecomplexity_le_depth hp).trans
      ((ENat.natCast_le_natCast.2 hpd).trans hd.le)

end Boolean

end Cslib.Circuits
