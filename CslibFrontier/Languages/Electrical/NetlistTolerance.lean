/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Foundations.Data.List.SortedAssoc
import Mathlib.Data.List.GetD

/-!
# Tolerance declarations attached to a netlist, and their instances

A **tolerance declaration** (`Cslib.Electrical.Text.ToleranceDecl`) states, next to a parsed
netlist, which element values may vary and how: a list of parameters, each with a range
`[lo, hi]` and the elements it sets, each with a coefficient (`Cslib.Electrical.Text.Tolerance`).
The element named `n` with coefficient `k` in parameter `i` takes the value `k θᵢ` at the
parameter values `θ`. Listing several elements in one parameter makes them share one value
(a shared parameter, for example all parts of one group), and one element per parameter makes
the values independent.

* `ToleranceDecl.Admits D θ`: the values `θ` are in the declared ranges, one per parameter.
* `ToleranceDecl.substitute D θ P`: the netlist `P` with the values `k θᵢ` written into the
  declared elements. Nothing else changes: nodes, terminals, element kinds, probes and names
  are those of `P` (`substitute_probes`). `substitute` itself checks nothing: a declared name
  that names a source or a controlled source has that element's value changed too
  (`Element.withValue`), and parameters beyond the end of a short `θ` set nothing (`valueOf`).
  `Declared` and `Admits` rule both out.
* `ToleranceDecl.Declared D P θ₀`: the declaration is **attached** to `P`: each declared name
  names exactly one resistor, inductor or capacitor of `P`, no element is declared twice, the
  ranges and coefficients are positive, and `P` itself is the instance at the admitted nominal
  values `θ₀`. All of it is decidable, so a client checks it with `decide`.

Under `Declared`, an admitted instance gives every declared element the value `k θᵢ`, within
`[k lo, k hi]` (`ToleranceDecl.valueOf?_substitute`), and leaves every other element as in `P`
(`ToleranceDecl.substitute_branch_of_not_declared`). A requirement **fails over the declared
tolerances** when it fails on one admitted instance; the theorem is then about the declared
design, not about a separately written netlist. This is the counterexample form of robust
analysis (#7465, milestone 7): an untrusted search proposes `θ`, and the kernel checks
`Admits`, computes the instance and checks the violation on it.

## Main definitions

* `Cslib.Electrical.Element.value?`, `Cslib.Electrical.Element.withValue`.
* `Cslib.Electrical.Text.ParsedNetlist.valueOf?`.
* `Cslib.Electrical.Text.Tolerance`, `Cslib.Electrical.Text.ToleranceDecl`, its `valueOf`,
  `Setter`, `setterOf`, `admits`, `Admits`, `substitute` and `Declared`.

## Main results

* `ToleranceDecl.admits_iff`: the Boolean check of the ranges.
* `ToleranceDecl.valueOf?_substitute`, `ToleranceDecl.substitute_branch_of_not_declared`: the
  values of an instance, by element name.
-/

public section

namespace Cslib.Electrical

/-- The value of a resistor, capacitor or inductor, and `none` for the other elements. -/
@[expose] def Element.value? : Element → Option ℚ
  | .resistor R => some R
  | .capacitor C => some C
  | .inductor L => some L
  | _ => none

/-- The element with its value (`R`, `C`, `L`, `E`, `J`, `g` or `μ`) replaced by `v`. -/
@[expose] def Element.withValue (v : ℚ) : Element → Element
  | .resistor _ => .resistor v
  | .capacitor _ => .capacitor v
  | .inductor _ => .inductor v
  | .voltageSource _ input => .voltageSource v input
  | .currentSource _ input => .currentSource v input
  | .vccs _ cp cn => .vccs v cp cn
  | .vcvs _ cp cn => .vcvs v cp cn

/-- Changing the value of a resistor, capacitor or inductor gives it that value. -/
theorem Element.value?_withValue {e : Element} {v : ℚ} (h : e.value?.isSome) :
    (e.withValue v).value? = some v := by
  cases e <;> simp_all [value?, withValue]

/-- Setting the value of an element preserves its control nodes and input slot. -/
theorem Element.stamp_ports_withValue (e : Element) (v : ℚ) :
    (e.withValue v).stamp.cp = e.stamp.cp ∧ (e.withValue v).stamp.cn = e.stamp.cn ∧
      (e.withValue v).stamp.input = e.stamp.input := by
  cases e <;> exact ⟨rfl, rfl, rfl⟩

namespace Text

/-- The value of the resistor, capacitor or inductor named `n`, at the first branch of that
name; `none` if no branch has that name, if the branch is missing from a netlist with fewer
branches than names, or if it is another element. -/
@[expose] def ParsedNetlist.valueOf? (P : ParsedNetlist) (n : List Char) : Option ℚ :=
  (P.branchNames.idxOf? n).bind fun i => (P.netlist.branches[i]?).bind (·.elem.value?)

/-- **A declared parameter**: it ranges over `[lo, hi]`, and at the value `x` it sets the element
named `n` to `k x` for each `(n, k)` of `elems`. -/
structure Tolerance where
  /-- The elements the parameter sets, each with its coefficient. -/
  elems : List (List Char × ℚ)
  /-- The lower end of the range. -/
  lo : ℚ
  /-- The upper end of the range. -/
  hi : ℚ
  deriving @[expose] DecidableEq

/-- **A tolerance declaration**: one `Tolerance` per parameter. -/
abbrev ToleranceDecl := List Tolerance

namespace ToleranceDecl

/-- The value that the parameter values `θ` give to the element named `n`: `k θᵢ` for the first
parameter `i` that lists `n`, with coefficient `k`; `none` if no parameter lists `n`. A short
`θ` gives no values to the parameters after its end: if `θ` has `j` entries, only the first `j`
parameters set anything. -/
@[expose] def valueOf : ToleranceDecl → List ℚ → List Char → Option ℚ
  | t :: D, x :: θ, n =>
    match t.elems.lookup n with
    | some k => some (k * x)
    | none => valueOf D θ n
  | _, _, _ => none

/-- How a declaration sets an element: which parameter does it, and with which coefficient. -/
structure Setter where
  /-- The position of the parameter in the declaration. -/
  index : ℕ
  /-- The coefficient: the element gets this multiple of the value of the parameter. -/
  coeff : ℚ

/-- The parameter that sets the element named `n`, and its coefficient; `none` if no parameter lists
`n`. The first parameter that lists `n` counts, as for `valueOf`. -/
@[expose] def setterOf : ToleranceDecl → List Char → Option Setter
  | [], _ => none
  | t :: D, n =>
    match t.elems.lookup n with
    | some k => some ⟨0, k⟩
    | none => (setterOf D n).map fun s => { s with index := s.index + 1 }

/-- The position of the parameter that sets an element is a position in the declaration. -/
theorem lt_length_of_setterOf {D : ToleranceDecl} {n : List Char} {s : Setter}
    (h : D.setterOf n = some s) : s.index < D.length := by
  induction D generalizing s with
  | nil => simp [setterOf] at h
  | cons t D ih =>
    rw [setterOf] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp
    · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using ih hs'

/-- The value of an element is its coefficient times the value of the parameter that sets it. -/
theorem valueOf_eq_bind_setterOf (D : ToleranceDecl) (θ : List ℚ) (n : List Char) :
    D.valueOf θ n = (D.setterOf n).bind fun s => θ[s.index]?.map (s.coeff * ·) := by
  induction D generalizing θ with
  | nil => cases θ <;> rfl
  | cons t D ih =>
    cases θ with
    | nil =>
      rw [valueOf, setterOf]
      · split <;> simp
      · simp
    | cons x θ =>
      rw [valueOf, setterOf]
      split
      · simp
      · rw [ih]
        simp [Option.bind_map]

/-- The values `θ` are in the declared ranges, one per parameter. -/
@[expose] def Admits (D : ToleranceDecl) (θ : List ℚ) : Prop :=
  List.Forall₂ (fun t x => t.lo ≤ x ∧ x ≤ t.hi) D θ

/-- The Boolean check of `Admits`, which the kernel evaluates in client modules (Batteries'
`List.all₂` and its `List.Forall₂` instance are not exposed, so `decide +kernel` cannot unfold
them there). -/
@[expose] def admits : ToleranceDecl → List ℚ → Bool
  | [], [] => true
  | t :: D, x :: θ => decide (t.lo ≤ x ∧ x ≤ t.hi) && admits D θ
  | _, _ => false

/-- `admits` decides `Admits`. -/
theorem admits_iff {D : ToleranceDecl} {θ : List ℚ} : D.admits θ = true ↔ D.Admits θ := by
  induction D generalizing θ with
  | nil => cases θ <;> simp [admits, Admits]
  | cons t D ih =>
    cases θ with
    | nil => simp [admits, Admits]
    | cons x θ =>
      have h := @ih θ
      simp only [Admits] at h ⊢
      simp [admits, List.forall₂_cons, h]

instance (D : ToleranceDecl) (θ : List ℚ) : Decidable (D.Admits θ) :=
  decidable_of_iff _ admits_iff

/-- **The instance at the values `θ`**: `P` with the element named `n` set to `k θᵢ` for each
declared `(n, k)` of parameter `i`. `substitute` applies `Element.withValue` without checks, so
it would also change a source or controlled source; `Declared` excludes such names. -/
@[expose] def substitute (D : ToleranceDecl) (θ : List ℚ) (P : ParsedNetlist) : ParsedNetlist :=
  let bs := P.netlist.branches.mapIdx fun i b =>
    (P.branchNames[i]?.bind (D.valueOf θ)).elim b fun v => { b with elem := b.elem.withValue v }
  { P with netlist := { P.netlist with branches := bs } }

/-- The declared names, over all parameters. -/
@[expose] def names (D : ToleranceDecl) : List (List Char) :=
  D.flatMap fun t => t.elems.map Prod.fst

/-- **The declaration is attached to `P`, with nominal values `θ₀`**: every branch of `P` has a
name; no element is declared twice; every range is positive and every coefficient positive;
every declared name names exactly one branch of `P`, a resistor, capacitor or inductor; and `P`
is the instance at the admitted values `θ₀`. -/
@[expose] def Declared (D : ToleranceDecl) (P : ParsedNetlist) (θ₀ : List ℚ) : Prop :=
  P.netlist.branches.length = P.branchNames.length ∧ D.names.Nodup ∧
    (∀ t ∈ D, 0 < t.lo ∧ t.lo ≤ t.hi ∧ ∀ e ∈ t.elems,
      0 < e.2 ∧ P.branchNames.count e.1 = 1 ∧ (P.valueOf? e.1).isSome) ∧
    D.Admits θ₀ ∧ D.substitute θ₀ P = P

instance (D : ToleranceDecl) (P : ParsedNetlist) (θ₀ : List ℚ) : Decidable (D.Declared P θ₀) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The parts of a netlist that `substitute` keeps. -/
theorem substitute_probes (D : ToleranceDecl) (θ : List ℚ) (P : ParsedNetlist) :
    (D.substitute θ P).probes = P.probes ∧ (D.substitute θ P).nodeNames = P.nodeNames ∧
      (D.substitute θ P).branchNames = P.branchNames ∧
      (D.substitute θ P).netlist.nodes = P.netlist.nodes ∧
      (D.substitute θ P).netlist.inputs = P.netlist.inputs ∧
      (D.substitute θ P).netlist.branches.length = P.netlist.branches.length := by
  simp [substitute]

/-- The branches of an instance: branch `i` keeps its terminals and is changed only in its
value, to the declared value of its name if there is one. -/
private theorem substitute_branch (D : ToleranceDecl) (θ : List ℚ) (P : ParsedNetlist) {i : ℕ}
    (hi : i < P.netlist.branches.length) :
    (D.substitute θ P).netlist.branches[i]'(by simpa [substitute] using hi) =
      (P.branchNames[i]?.bind (D.valueOf θ)).elim P.netlist.branches[i]
        fun v => { P.netlist.branches[i] with elem := P.netlist.branches[i].elem.withValue v } := by
  simp [substitute]

/-- If an instance has a resistor, capacitor or inductor on a branch, so has the netlist. -/
theorem isSome_value?_of_substitute {D : ToleranceDecl} {θ : List ℚ} {P : ParsedNetlist} {b : ℕ}
    (h : ((D.substitute θ P).netlist.branch b).elem.value?.isSome) :
    (P.netlist.branch b).elem.value?.isSome := by
  have hl := (substitute_probes D θ P).2.2.2.2.2
  by_cases hb : b < P.netlist.branches.length
  swap
  · rw [Netlist.branch, List.getD_eq_default _ _ (by omega)] at h ⊢
    exact h
  have hb' := hl ▸ hb
  rw [Netlist.branch, List.getD_eq_getElem _ _ hb', substitute_branch D θ P hb] at h
  rw [Netlist.branch, List.getD_eq_getElem _ _ hb]
  cases h₁ : P.branchNames[b]?.bind (D.valueOf θ) <;>
    cases h₂ : P.netlist.branches[b].elem <;>
    simp_all [Element.value?, Element.withValue]

/-- A name that no parameter lists gets no value. -/
theorem valueOf_eq_none {D : ToleranceDecl} {θ : List ℚ} {n : List Char} (h : n ∉ D.names) :
    D.valueOf θ n = none := by
  induction D generalizing θ with
  | nil => cases θ <;> rfl
  | cons t D ih =>
    cases θ with
    | nil => rfl
    | cons x θ =>
      simp only [names, List.flatMap_cons, List.mem_append, not_or] at h
      have hl : t.elems.lookup n = none :=
        List.lookup_eq_none_of_forall_ne fun p hp he => h.1 (List.mem_map.2 ⟨p, hp, he⟩)
      simp only [valueOf, hl]
      exact ih h.2

/-- **The value of a declared name**: if `(n, k)` is listed by parameter `i` and no name is
declared twice, then `θ` gives `n` the value `k θᵢ`. -/
theorem valueOf_eq {D : ToleranceDecl} (hD : D.names.Nodup) {θ : List ℚ}
    {i : ℕ} (hi : i < D.length) (hiθ : i < θ.length) {n : List Char} {k : ℚ}
    (hn : (n, k) ∈ D[i].elems) : D.valueOf θ n = some (k * θ[i]) := by
  induction D generalizing θ i with
  | nil => simp at hi
  | cons t D ih =>
    cases θ with
    | nil => simp at hiθ
    | cons x θ =>
      simp only [names, List.flatMap_cons, List.nodup_append] at hD
      obtain ⟨ht, hD', hdis⟩ := hD
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hn ⊢
        simp only [valueOf, (List.lookup_eq_some_iff_mem ht).2 hn]
      | succ i =>
        simp only [List.getElem_cons_succ] at hn ⊢
        have hi' : i < D.length := by simpa using hi
        have hiθ' : i < θ.length := by simpa using hiθ
        have hnD : n ∈ names D := List.mem_flatMap.2 ⟨D[i]'hi', List.getElem_mem _,
          List.mem_map.2 ⟨(n, k), hn, rfl⟩⟩
        have hl : t.elems.lookup n = none := List.lookup_eq_none_of_forall_ne fun p hp he =>
          hdis _ (List.mem_map.2 ⟨p, hp, he⟩) _ hnD rfl
        simp only [valueOf, hl]
        exact ih hD' hi' hiθ' hn

/-- **The value of a declared element in an admitted instance**: under `Declared`, if parameter
`i` lists `(n, k)`, then in the instance at admitted values `θ` the element named `n` has the
value `k θᵢ`, which lies in `[k lo, k hi]`. -/
theorem valueOf?_substitute {D : ToleranceDecl} {P : ParsedNetlist} {θ₀ θ : List ℚ}
    (hD : D.Declared P θ₀) (hθ : D.Admits θ) {i : ℕ} (hi : i < D.length) {n : List Char}
    {k : ℚ} (hn : (n, k) ∈ D[i].elems) :
    ∃ h : i < θ.length, (D.substitute θ P).valueOf? n = some (k * θ[i]) ∧
      k * D[i].lo ≤ k * θ[i] ∧ k * θ[i] ≤ k * D[i].hi := by
  obtain ⟨hlen, hnd, hpos, -, -⟩ := hD
  have hθl : θ.length = D.length := hθ.length_eq.symm
  have hiθ : i < θ.length := hθl ▸ hi
  refine ⟨hiθ, ?_, ?_⟩
  · obtain ⟨-, -, he⟩ := hpos D[i] (List.getElem_mem _)
    obtain ⟨-, hc, hv⟩ := he (n, k) hn
    have hmem : n ∈ P.branchNames := List.count_pos_iff.1 (by simp only at hc; omega)
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hmem)
    obtain ⟨hjl, hjn, -⟩ := List.idxOf?_eq_some_iff.1 hj
    have hidx : j < P.netlist.branches.length := hlen ▸ hjl
    have hidx' : j < (D.substitute θ P).netlist.branches.length := by
      simpa [substitute] using hidx
    simp only [ParsedNetlist.valueOf?, (substitute_probes D θ P).2.2.1, hj, Option.bind_some]
      at hv ⊢
    rw [List.getElem?_eq_getElem hidx', Option.bind_some, substitute_branch D θ P hidx,
      List.getElem?_eq_getElem hjl, hjn, Option.bind_some, valueOf_eq hnd hi hiθ hn]
    rw [List.getElem?_eq_getElem hidx, Option.bind_some] at hv
    exact Element.value?_withValue hv
  · obtain ⟨hk, -, -⟩ := (hpos D[i] (List.getElem_mem _)).2.2 (n, k) hn
    have hr := hθ.get hi hiθ
    exact ⟨mul_le_mul_of_nonneg_left hr.1 hk.le, mul_le_mul_of_nonneg_left hr.2 hk.le⟩

/-- **Undeclared elements are unchanged**: a branch whose name no parameter lists is the same
branch in every instance. -/
theorem substitute_branch_of_not_declared (D : ToleranceDecl) (θ : List ℚ)
    (P : ParsedNetlist) {i : ℕ} (hi : i < P.netlist.branches.length)
    (hn : ∀ n ∈ P.branchNames[i]?, n ∉ D.names) :
    (D.substitute θ P).netlist.branches[i]'(by simpa [substitute] using hi) =
      P.netlist.branches[i] := by
  rw [substitute_branch D θ P hi]
  rcases h : P.branchNames[i]? with _ | n
  · rfl
  · simp only [Option.bind_some, valueOf_eq_none (hn n h), Option.elim]

end ToleranceDecl

end Text

end Cslib.Electrical
