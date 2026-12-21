/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import CslibFrontier.Computability.Languages.Code.Dependence
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.Code.DependenceLattice

/-!
# A dependence system with decidable support and undecidable independence

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 9.1, p. 577] (attributed to
their reference [114]) show that there is an `n`-dependence system `D` such that membership in `D`
is decidable for every set with fewer than `n` elements, while it is undecidable whether a given
regular language is `D`-independent.

The proof works over the alphabet `X = {0, 1, ¢, $, @}`. For a PCP instance
`(U, V) = ((u₀, …, u_{n-1}), (v₀, …, v_{n-1}))` over `{0, 1}`, the system `D_{U,V}` is the
smallest `4`-dependence system on `X*` containing the sets
`{ū_{i₀}$ū_{i₁}$⋯$ū_{i_{k-1}}, @v̄_{j₀}$v̄_{j₁}$⋯$v̄_{j_{k-1}}, u₀¢v₀$u₁¢v₁$⋯$u_{n-1}¢v_{n-1}}`
for every match `ū_{i₀}⋯ū_{i_{k-1}} = v̄_{j₀}⋯v̄_{j_{k-1}}` of the instance (`k ≥ 1`, each pair
`(ū_{i_l}, v̄_{j_l})` a domino of the instance), and
`L_{U,V} = ({0,1}*$)*{0,1}* ∪ @({0,1}*$)*{0,1}* ∪ {u₀¢v₀$⋯$u_{n-1}¢v_{n-1}}`.
`L_{U,V}` is regular, and it is `D_{U,V}`-dependent iff the instance has a solution.

Here the PCP alphabet `{0, 1}` is an arbitrary type `α` of letters, and `X = α ⊕ Mark`. The
instance word `u₀¢v₀$⋯` determines the instance, so the union of the systems `D_{U,V}` over all
instances is a single `4`-dependence system `pcpDependence` with the same dependent
`L_{U,V}`; this gives one `D` for all inputs, as in the statement of Theorem 9.1.

This module proves Theorem 9.1(a) and the PCP-indexed step of the proof of Theorem 9.1(b). It
does not prove Theorem 9.1(b) as stated, which takes a regular language as input: that would need
an effective presentation of regular languages and a computable map from a PCP instance to a
description of `L_{U,V}`, which are not formalized.

## Main definitions

* `Cslib.Language.PCPDependence.pcpGenerators`: the generating sets of `D_{U,V}`, for all
  instances.
* `Cslib.Language.PCPDependence.pcpDependence`: the sets containing a generating set.
* `Cslib.Language.PCPDependence.pcpLanguage`: the language `L_{U,V}` of a PCP instance.

## Main results

* `Cslib.Language.PCPDependence.isLeast_pcpDependence`: `pcpDependence` is the smallest
  `4`-dependence system containing `pcpGenerators`.
* `Cslib.Language.PCPDependence.computablePred_mem_pcpDependence`: membership of a finite set in
  `pcpDependence` is decidable (for all finite sets, in particular those with fewer than `4`
  elements), Theorem 9.1(a).
* `Cslib.Language.PCPDependence.isRegular_pcpLanguage`: `L_{U,V}` is regular.
* `Cslib.Language.PCPDependence.pcpLanguage_mem_pcpDependence_iff`: `L_{U,V}` is dependent iff
  the instance is solvable.
* `Cslib.Language.PCPDependence.not_computablePred_pcpLanguage_notMem_pcpDependence`: no
  computable predicate on PCP instances decides whether `L_{U,V}` is `pcpDependence`-independent,
  the PCP-indexed step of the proof of Theorem 9.1(b).
* `Cslib.Language.PCPDependence.exists_isNDependenceSystem_computablePred_not_computablePred`:
  Theorem 9.1(a) and the PCP-indexed step of (b), packaged with `n = 4`.

**Scope.** The ambient set is `X*` (`List (α ⊕ Mark)`), as in the proof; the statement of
Theorem 9.1 says `X⁺`, but the generating sets and `L_{U,V}` of the proof may contain the empty
word. Regular languages are not given through an encoded presentation (no `Primcodable` type of
automata or regular expressions is available); undecidability is stated for the computable family
`P ↦ L_P` of regular languages, which any effective presentation of `L_P` would compute from `P`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language.PCPDependence

open Cslib.PostCorrespondence

/-- The marker letters `¢`, `$` and `@` of the construction. -/
inductive Mark
  | cent
  | dollar
  | atSign
  deriving DecidableEq

/-- `Mark` is in bijection with `Fin 3`. -/
def Mark.equivFin : Mark ≃ Fin 3 where
  toFun
    | .cent => 0
    | .dollar => 1
    | .atSign => 2
  invFun
    | 0 => .cent
    | 1 => .dollar
    | 2 => .atSign
  left_inv m := by cases m <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Mark := Primcodable.ofEquiv _ Mark.equivFin

variable {α : Type*}

/-- The word `w₀$w₁$⋯$w_{k-1}` over `α ⊕ Mark` of a list of words over `α`. -/
def dollarWord (ws : List (List α)) : List (α ⊕ Mark) :=
  [.inr .dollar].intercalate (ws.map (List.map .inl))

/-- The block `u¢v` of a domino `(u, v)`. -/
def dominoBlock (d : Domino α) : List (α ⊕ Mark) :=
  d.top.map .inl ++ .inr .cent :: d.bottom.map .inl

/-- The instance word `u₀¢v₀$u₁¢v₁$⋯$u_{n-1}¢v_{n-1}` of a PCP instance. -/
def instanceWord (P : List (Domino α)) : List (α ⊕ Mark) :=
  [.inr .dollar].intercalate (P.map dominoBlock)

/-- The generating sets `{ū_{i₀}$⋯$ū_{i_{k-1}}, @v̄_{j₀}$⋯$v̄_{j_{k-1}}, u₀¢v₀$⋯$u_{n-1}¢v_{n-1}}`
of the systems `D_{U,V}` [JurgensenKonstantinidis1997, proof of Theorem 9.1], for all instances
`P`: the dominoes `ds` form a nonempty sequence of dominoes of `P` with equal top and bottom
concatenations. -/
def pcpGenerators : Set (Set (List (α ⊕ Mark))) :=
  {G | ∃ (P ds : List (Domino α)), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧ tops ds = bottoms ds ∧
    G = {dollarWord (ds.map Domino.top), .inr .atSign :: dollarWord (ds.map Domino.bottom),
      instanceWord P}}

/-- The union of the systems `D_{U,V}` over all PCP instances: the sets containing a generating
set (`isLeast_pcpDependence`). -/
def pcpDependence : Set (Set (List (α ⊕ Mark))) :=
  {L | ∃ G ∈ pcpGenerators, G ⊆ L}

/-- The language `L_{U,V} = ({0,1}*$)*{0,1}* ∪ @({0,1}*$)*{0,1}* ∪ {u₀¢v₀$⋯$u_{n-1}¢v_{n-1}}`
of a PCP instance [JurgensenKonstantinidis1997, proof of Theorem 9.1]. The words of
`({0,1}*$)*{0,1}*` are the words over `{0, 1, $}`. -/
def pcpLanguage (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  {w | ∀ x ∈ w, x.isLeft ∨ x = .inr .dollar} ∪
    {w | ∃ w', w = .inr .atSign :: w' ∧ ∀ x ∈ w', x.isLeft ∨ x = .inr .dollar} ∪
    {instanceWord P}

/-! ### The dependence system -/

private theorem encard_insert_lt_four (a b c : List (α ⊕ Mark)) :
    ({a, b, c} : Set (List (α ⊕ Mark))).encard < 4 :=
  calc _ ≤ ({b, c} : Set (List (α ⊕ Mark))).encard + 1 := Set.encard_insert_le _ _
    _ ≤ ({c} : Set (List (α ⊕ Mark))).encard + 1 + 1 := by
      gcongr
      exact Set.encard_insert_le _ _
    _ < 4 := by
      rw [Set.encard_singleton]
      norm_num

/-- `pcpDependence` is the smallest `4`-dependence system containing the generating sets
[JurgensenKonstantinidis1997, proof of Theorem 9.1]. -/
theorem isLeast_pcpDependence :
    IsLeast {D | IsNDependenceSystem 4 D ∧ pcpGenerators ⊆ D} (pcpDependence (α := α)) := by
  have h : (pcpDependence (α := α)) =
      ((upperClosure (pcpGenerators (α := α)) : UpperSet _) : Set (Set (List (α ⊕ Mark)))) := by
    ext L
    simp [pcpDependence, mem_upperClosure]
  refine ⟨⟨h ▸ isNDependenceSystem_upperClosure fun G hG => ?_, fun G hG => ⟨G, hG, subset_rfl⟩⟩,
    fun D ⟨hD, hgen⟩ L ⟨G, hG, hGL⟩ => hD.isDependenceSystem.mem_of_subset (hgen hG) hGL⟩
  obtain ⟨P, ds, -, -, -, rfl⟩ := hG
  exact ⟨Set.insert_nonempty _ _, encard_insert_lt_four _ _ _⟩

/-! ### Parsing -/

private theorem intercalate_eq_tail_flatMap {β : Type*} (s : β) :
    ∀ ls : List (List β), [s].intercalate ls = (ls.flatMap (s :: ·)).tail
  | [] => rfl
  | [l] => by simp
  | l :: l' :: ls => by
    rw [List.intercalate_cons_cons, intercalate_eq_tail_flatMap s (l' :: ls)]
    simp

private theorem splitOn_eq_foldr {β : Type*} [BEq β] (a : β) (l : List β) :
    l.splitOn a = l.foldr (fun x acc => bif x == a then [] :: acc else
      acc.modifyHead (x :: ·)) [[]] := by
  induction l with
  | nil => exact List.splitOn_nil a
  | cons x l ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead, List.foldr_cons, ← ih]
    cases x == a <;> rfl

private theorem primrec_splitOn {β : Type*} [Primcodable β] [BEq β] [LawfulBEq β] (a : β) :
    Primrec fun l : List β => l.splitOn a := by
  classical
  have hbeq : Primrec fun p : List β × β × List (List β) => p.2.1 == a :=
    (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const a)).of_eq fun p =>
      Bool.eq_iff_iff.mpr (by simp)
  refine (Primrec.list_foldr (h := fun _ p => bif p.1 == a then [] :: p.2 else
    p.2.modifyHead (p.1 :: ·)) Primrec.id (Primrec.const [[]]) ?_).of_eq
    fun l => (splitOn_eq_foldr a l).symm
  exact (Primrec.cond hbeq
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.snd.comp Primrec.snd))
    ((Primrec.list_modifyHead' Primrec.list_cons).comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd))).to₂

private theorem primrec_intercalate {β : Type*} [Primcodable β] (s : β) :
    Primrec fun ls : List (List β) => [s].intercalate ls :=
  (Primrec.list_tail.comp (Primrec.list_flatMap Primrec.id
    (Primrec.list_cons.comp (Primrec.const s) Primrec.snd).to₂)).of_eq
    fun ls => (intercalate_eq_tail_flatMap s ls).symm

/-- The letters of `α` in a word over `α ⊕ Mark`. -/
private def decodeWord (w : List (α ⊕ Mark)) : List α := w.filterMap Sum.getLeft?

private theorem decodeWord_map_inl (u : List α) : decodeWord (u.map .inl) = u := by
  induction u <;> simp_all [decodeWord]

private theorem forall_mem_dollarWord (ws : List (List α)) :
    ∀ x ∈ dollarWord ws, x.isLeft ∨ x = .inr .dollar := by
  intro x hx
  rcases Cslib.ForMathlib.List.mem_intercalate_singleton hx with rfl | ⟨l, hl, hx⟩
  · exact Or.inr rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact Or.inl rfl

private theorem dollar_notMem_dominoBlock (d : Domino α) :
    (.inr .dollar : α ⊕ Mark) ∉ dominoBlock d := by
  simp [dominoBlock]

private theorem cent_mem_instanceWord {P : List (Domino α)} (hP : P ≠ []) :
    (.inr .cent : α ⊕ Mark) ∈ instanceWord P := by
  obtain ⟨d, P, rfl⟩ := List.exists_cons_of_ne_nil hP
  cases P <;> simp [instanceWord, dominoBlock]

section Decode

variable [DecidableEq α]

/-- The domino `(u, v)` of a block `u¢v`. -/
private def decodeBlock (b : List (α ⊕ Mark)) : Domino α :=
  ⟨decodeWord ((b.splitOn (.inr .cent)).getD 0 []),
    decodeWord ((b.splitOn (.inr .cent)).getD 1 [])⟩

private theorem decodeBlock_dominoBlock (d : Domino α) : decodeBlock (dominoBlock d) = d := by
  have h : ∀ u : List α, (.inr .cent : α ⊕ Mark) ∉ u.map Sum.inl := by simp
  simp [decodeBlock, dominoBlock, List.splitOn_append_cons_self_of_not_mem (h _),
    List.splitOn_eq_singleton (h _), decodeWord_map_inl]

/-- The instance of an instance word. -/
private def decodeInstance (w : List (α ⊕ Mark)) : List (Domino α) :=
  (w.splitOn (.inr .dollar)).map decodeBlock

private theorem decodeInstance_instanceWord {P : List (Domino α)} (hP : P ≠ []) :
    decodeInstance (instanceWord P) = P := by
  rw [decodeInstance, instanceWord, List.splitOn_intercalate _ (fun l hl => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hl
    exact dollar_notMem_dominoBlock d) (by simpa using hP), List.map_map]
  exact (List.map_congr_left fun d _ => decodeBlock_dominoBlock d).trans P.map_id

/-- The dominoes of the words `ū_{i₀}$⋯$ū_{i_{k-1}}` and `@v̄_{j₀}$⋯$v̄_{j_{k-1}}`. -/
private def decodeDominoes (a b : List (α ⊕ Mark)) : List (Domino α) :=
  (List.range (a.splitOn (.inr .dollar)).length).map fun i =>
    ⟨decodeWord ((a.splitOn (.inr .dollar)).getD i []),
      decodeWord ((b.tail.splitOn (.inr .dollar)).getD i [])⟩

private theorem splitOn_dollarWord {ws : List (List α)} (hws : ws ≠ []) :
    (dollarWord ws).splitOn (.inr .dollar) = ws.map (List.map .inl) :=
  List.splitOn_intercalate _ (fun l hl => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hl
    simp) (by simpa using hws)

private theorem decodeDominoes_dollarWord {ds : List (Domino α)} (hds : ds ≠ []) :
    decodeDominoes (dollarWord (ds.map Domino.top))
      (.inr .atSign :: dollarWord (ds.map Domino.bottom)) = ds := by
  rw [decodeDominoes, List.tail_cons, splitOn_dollarWord (by simpa using hds),
    splitOn_dollarWord (by simpa using hds)]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, decodeWord_map_inl]

/-- The membership condition of the generating sets, read off the three words. -/
private def CheckGen (a b c : List (α ⊕ Mark)) : Prop :=
  decodeDominoes a b ≠ [] ∧ (∀ d ∈ decodeDominoes a b, d ∈ decodeInstance c) ∧
    tops (decodeDominoes a b) = bottoms (decodeDominoes a b) ∧
    a = dollarWord ((decodeDominoes a b).map Domino.top) ∧
    b = .inr .atSign :: dollarWord ((decodeDominoes a b).map Domino.bottom) ∧
    c = instanceWord (decodeInstance c)

end Decode

/-- The instance word determines the instance. -/
private theorem instanceWord_injective : Function.Injective (instanceWord (α := α)) := by
  classical
  intro P Q h
  by_cases hP : P = []
  · subst hP
    by_contra hQ
    have := cent_mem_instanceWord (Ne.symm hQ)
    rw [← h] at this
    simp [instanceWord] at this
  by_cases hQ : Q = []
  · subst hQ
    have := cent_mem_instanceWord hP
    rw [h] at this
    simp [instanceWord] at this
  rw [← decodeInstance_instanceWord hP, h, decodeInstance_instanceWord hQ]

/-! ### Dependence of `L_{U,V}` -/

private theorem cent_notMem_of_mem_pcpLanguage_of_ne {P : List (Domino α)}
    {w : List (α ⊕ Mark)} (hw : w ∈ pcpLanguage P) (hne : w ≠ instanceWord P) :
    .inr .cent ∉ w := by
  rcases hw with (hw | ⟨w', rfl, hw⟩) | hw
  · exact fun h => by simpa using hw _ h
  · rintro (_ | ⟨_, h⟩)
    simpa using hw _ h
  · exact absurd hw hne

/-- **[JurgensenKonstantinidis1997, proof of Theorem 9.1]** `L_{U,V}` is
`pcpDependence`-dependent iff the instance has a solution. -/
theorem pcpLanguage_mem_pcpDependence_iff (P : List (Domino α)) :
    pcpLanguage P ∈ pcpDependence ↔ Solvable P := by
  constructor
  · rintro ⟨G, ⟨Q, ds, hne, hQ, heq, rfl⟩, hG⟩
    have hQne : Q ≠ [] := fun h => by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds hne
      simpa [h] using hQ d hd
    have hmem : instanceWord Q ∈ pcpLanguage P := hG (by simp)
    have hQP : Q = P := instanceWord_injective <| by
      by_contra h
      exact cent_notMem_of_mem_pcpLanguage_of_ne hmem h (cent_mem_instanceWord hQne)
    exact ⟨ds, hne, hQP ▸ hQ, heq⟩
  · rintro ⟨ds, hne, hP, heq⟩
    refine ⟨_, ⟨P, ds, hne, hP, heq, rfl⟩, ?_⟩
    rintro w (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (forall_mem_dollarWord _))
    · exact Or.inl (Or.inr ⟨_, rfl, forall_mem_dollarWord _⟩)
    · exact Or.inr rfl

/-- **[JurgensenKonstantinidis1997, proof of Theorem 9.1(b)]** (PCP-indexed step). No
computable predicate on PCP instances over an alphabet with two distinct letters decides whether
the regular language `L_{U,V}` (`isRegular_pcpLanguage`) is `pcpDependence`-independent. The
input is the PCP instance, not an encoded regular language as in Theorem 9.1(b). -/
theorem not_computablePred_pcpLanguage_notMem_pcpDependence [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => pcpLanguage P ∉ pcpDependence := fun h =>
  not_computablePred_solvable hab
    (h.not.of_eq fun P => by rw [not_not, pcpLanguage_mem_pcpDependence_iff])

/-! ### Decidability of the support -/

private theorem setOf_mem_mem_pcpDependence_iff (l : List (List (α ⊕ Mark))) :
    {w | w ∈ l} ∈ pcpDependence ↔ ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, ∃ (P ds : List (Domino α)),
      ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧ tops ds = bottoms ds ∧
      a = dollarWord (ds.map Domino.top) ∧
      b = .inr .atSign :: dollarWord (ds.map Domino.bottom) ∧ c = instanceWord P := by
  constructor
  · rintro ⟨G, ⟨P, ds, hne, hP, heq, rfl⟩, hG⟩
    exact ⟨_, hG (by simp), _, hG (by simp), _, hG (by simp), P, ds, hne, hP, heq, rfl, rfl, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, P, ds, hne, hP, heq, rfl, rfl, rfl⟩
    exact ⟨_, ⟨P, ds, hne, hP, heq, rfl⟩, by rintro w (rfl | rfl | rfl) <;> assumption⟩

private theorem exists_iff_checkGen [DecidableEq α] (a b c : List (α ⊕ Mark)) :
    (∃ (P ds : List (Domino α)), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧ tops ds = bottoms ds ∧
      a = dollarWord (ds.map Domino.top) ∧
      b = .inr .atSign :: dollarWord (ds.map Domino.bottom) ∧ c = instanceWord P) ↔
      CheckGen a b c := by
  constructor
  · rintro ⟨P, ds, hne, hP, heq, rfl, rfl, rfl⟩
    have hPne : P ≠ [] := fun h => by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds hne
      simpa [h] using hP d hd
    unfold CheckGen
    rw [decodeDominoes_dollarWord hne, decodeInstance_instanceWord hPne]
    exact ⟨hne, hP, heq, rfl, rfl, rfl⟩
  · exact fun h => ⟨_, _, h⟩

private theorem primrec_mapInl [Primcodable α] : Primrec (List.map (Sum.inl : α → α ⊕ Mark)) :=
  Primrec.list_map Primrec.id (Primrec.sumInl.comp Primrec.snd).to₂

private theorem primrec_decodeWord [Primcodable α] : Primrec (decodeWord (α := α)) :=
  Primrec.listFilterMap Primrec.id
    ((Primrec.sumCasesOn (g := fun _ a => some a) (h := fun _ _ => none) Primrec.snd
      (Primrec.option_some.comp Primrec.snd).to₂ (Primrec.const none).to₂).of_eq
      fun p => by cases p.2 <;> rfl : Primrec₂ fun (_ : List (α ⊕ Mark)) (x : α ⊕ Mark) =>
        x.getLeft?)

private theorem primrec_dollarWord [Primcodable α] : Primrec (dollarWord (α := α)) :=
  (primrec_intercalate _).comp (Primrec.list_map Primrec.id (primrec_mapInl.comp Primrec.snd).to₂)

private theorem primrec_instanceWord [Primcodable α] : Primrec (instanceWord (α := α)) :=
  (primrec_intercalate _).comp (Primrec.list_map Primrec.id
    ((Primrec.list_append.comp (primrec_mapInl.comp (Domino.primrec_top.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.const _)
        (primrec_mapInl.comp (Domino.primrec_bottom.comp Primrec.snd))))).to₂)

private theorem primrec_decodeInstance [Primcodable α] [DecidableEq α] :
    Primrec (decodeInstance (α := α)) :=
  Primrec.list_map (primrec_splitOn _) (Domino.primrec₂_mk.comp
    (primrec_decodeWord.comp ((Primrec.list_getD []).comp
      ((primrec_splitOn _).comp Primrec.snd) (Primrec.const 0)))
    (primrec_decodeWord.comp ((Primrec.list_getD []).comp
      ((primrec_splitOn _).comp Primrec.snd) (Primrec.const 1)))).to₂

private theorem primrec₂_decodeDominoes [Primcodable α] [DecidableEq α] :
    Primrec₂ (decodeDominoes (α := α)) := by
  have hs := primrec_splitOn (.inr .dollar : α ⊕ Mark)
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp (hs.comp Primrec.fst)))
    (Domino.primrec₂_mk.comp
      (primrec_decodeWord.comp ((Primrec.list_getD []).comp
        (hs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (primrec_decodeWord.comp ((Primrec.list_getD []).comp
        (hs.comp (Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd))).to₂

private theorem primrecPred_checkGen [Primcodable α] [DecidableEq α] :
    PrimrecPred fun t : List (α ⊕ Mark) × List (α ⊕ Mark) × List (α ⊕ Mark) =>
      CheckGen t.1 t.2.1 t.2.2 := by
  have hds : Primrec fun t : List (α ⊕ Mark) × List (α ⊕ Mark) × List (α ⊕ Mark) =>
      decodeDominoes t.1 t.2.1 :=
    primrec₂_decodeDominoes.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hP : Primrec fun t : List (α ⊕ Mark) × List (α ⊕ Mark) × List (α ⊕ Mark) =>
      decodeInstance t.2.2 :=
    primrec_decodeInstance.comp (Primrec.snd.comp Primrec.snd)
  have hmem : PrimrecRel fun (d : Domino α) (P : List (Domino α)) => d ∈ P :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.snd Primrec.fst).of_eq fun _ => by
      simp
  refine (Primrec.eq.comp hds (Primrec.const [])).not.and <|
    ((PrimrecRel.forall_mem_list hmem).comp hds hP).and <|
    (Primrec.eq.comp (primrec_tops.comp hds) (primrec_bottoms.comp hds)).and <|
    (Primrec.eq.comp Primrec.fst (primrec_dollarWord.comp
      (Primrec.list_map hds (Domino.primrec_top.comp Primrec.snd).to₂))).and <|
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_cons.comp (Primrec.const _)
      (primrec_dollarWord.comp
        (Primrec.list_map hds (Domino.primrec_bottom.comp Primrec.snd).to₂)))).and <|
    Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (primrec_instanceWord.comp hP)

/-- **Jürgensen–Konstantinidis, Theorem 9.1(a).** Membership of a finite set of words, given as a
list, in `pcpDependence` is decidable. This covers every set with fewer than `4` elements, and in
fact every finite set. -/
theorem computablePred_mem_pcpDependence [Primcodable α] :
    ComputablePred fun l : List (List (α ⊕ Mark)) => {w | w ∈ l} ∈ pcpDependence := by
  classical
  have h3 := PrimrecRel.exists_mem_list (R := fun c (y : List (α ⊕ Mark) × List (α ⊕ Mark)) =>
    CheckGen y.1 y.2 c) (primrecPred_checkGen.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair Primrec.fst)))
  have h2 := PrimrecRel.exists_mem_list
    (R := fun b (y : List (List (α ⊕ Mark)) × List (α ⊕ Mark)) => ∃ c ∈ y.1, CheckGen y.2 b c)
    (h3.comp (Primrec.fst.comp Primrec.snd) ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))
  have h1 := PrimrecRel.exists_mem_list
    (R := fun a (l : List (List (α ⊕ Mark))) => ∃ b ∈ l, ∃ c ∈ l, CheckGen a b c)
    (h2.comp Primrec.snd (Primrec.snd.pair Primrec.fst))
  refine ((h1.comp Primrec.id Primrec.id).computablePred).of_eq fun l => ?_
  simp only [id, setOf_mem_mem_pcpDependence_iff, exists_iff_checkGen]

/-! ### Regularity of `L_{U,V}` -/

/-- **[JurgensenKonstantinidis1997, proof of Theorem 9.1]** The language `L_{U,V}` is regular. -/
theorem isRegular_pcpLanguage (P : List (Domino α)) :
    Language.IsRegular (pcpLanguage P : Language (α ⊕ Mark)) := by
  let A : Language (α ⊕ Mark) := {w | ∀ x ∈ w, x.isLeft ∨ x = .inr .dollar}
  have : @Eq (Language (α ⊕ Mark)) (pcpLanguage P)
      (A + {[.inr .atSign]} * A + {instanceWord P}) := by
    ext w
    rw [Language.mem_add, Language.mem_add, Language.mem_mul]
    constructor
    · rintro ((h | ⟨w', rfl, h⟩) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨_, rfl, w', h, rfl⟩)
      · exact Or.inr h
    · rintro ((h | ⟨_, rfl, w', h, rfl⟩) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨w', rfl, h⟩)
      · exact Or.inr h
  have hA : A.IsRegular := IsRegular.setOf_forall_mem _
  rw [this]
  exact IsRegular.add (IsRegular.add hA (IsRegular.mul (IsRegular.char _) hA))
    (IsRegular.singleton _)

/-- **[JurgensenKonstantinidis1997, Theorem 9.1(a) and the PCP-indexed step of (b)]** There is
a `4`-dependence system `D` on the words over `α ⊕ Mark` such that membership of finite sets in
`D` is decidable, while no computable predicate on PCP instances decides `D`-independence of the
regular languages `L_{U,V}`. Theorem 9.1(b) itself, with an encoded regular language as input,
is not proved here. -/
theorem exists_isNDependenceSystem_computablePred_not_computablePred [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ∃ D : Set (Set (List (α ⊕ Mark))), IsNDependenceSystem 4 D ∧
      ComputablePred (fun l : List (List (α ⊕ Mark)) => {w | w ∈ l} ∈ D) ∧
      (∀ P : List (Domino α), Language.IsRegular (pcpLanguage P : Language (α ⊕ Mark))) ∧
      ¬ComputablePred fun P : List (Domino α) => pcpLanguage P ∉ D :=
  ⟨pcpDependence, isLeast_pcpDependence.1.1, computablePred_mem_pcpDependence,
    isRegular_pcpLanguage, not_computablePred_pcpLanguage_notMem_pcpDependence hab⟩

/-! ### Witnesses -/

/-- A solvable instance makes `L_{U,V}` dependent. -/
private example : pcpLanguage [⟨[true], [true]⟩] ∈ pcpDependence :=
  (pcpLanguage_mem_pcpDependence_iff _).mpr ⟨[⟨[true], [true]⟩], by simp, by simp, rfl⟩

/-- An unsolvable instance leaves `L_{U,V}` independent. -/
private example : pcpLanguage [⟨[true], []⟩] ∉ pcpDependence := fun h =>
  not_solvable_of_length_lt (by simp) ((pcpLanguage_mem_pcpDependence_iff _).mp h)

end Cslib.Language.PCPDependence
