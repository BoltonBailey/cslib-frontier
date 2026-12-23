/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate
public import CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete

/-!
# Structural invariants and helpers for propagation engine soundness

Literal-code decoding, stored-term representations (`Rep`), assignment well-formedness (`AsgOk`,
`AsgExt`, `AsgProgress`), forcing chains (`ChainFrom`), the engine state invariant (`InvCore`,
`SlackOk`, `SlackOkBut`, `Inv`), and propagation/loop postconditions (`PropOut`, `LitsPerm`) used by
the `Elaborate.Sound` proof modules.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Sound

open PBConstr

/-! ### Arrays and byte arrays -/

private theorem ByteArray.get!_eq (b : ByteArray) (i : ℕ) : b.get! i = b.data[i]! := by
  cases b
  rfl

private theorem ByteArray.data_set! (b : ByteArray) (i : ℕ) (v : UInt8) :
    (b.set! i v).data = b.data.set! i v := by
  cases b
  rfl

/-- A byte read after a write. -/
theorem byteArray_get!_set! (b : ByteArray) (i j : ℕ) (v : UInt8) :
    (b.set! i v).get! j = if i = j ∧ i < b.size then v else b.get! j := by
  simp only [ByteArray.get!_eq, ByteArray.data_set!, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    ← ByteArray.size_data]
  split_ifs <;> grind

attribute [scoped simp, scoped grind =] byteArray_get!_set!

/-- A byte read after writing two in-bounds indices (the second overwrites the first if equal). -/
theorem byteArray_get!_setPair (b : ByteArray) {i j : ℕ} (hi : i < b.size) (hj : j < b.size)
    (x y : UInt8) (m : ℕ) :
    ((b.set! i x).set! j y).get! m = if m = j then y else if m = i then x else b.get! m := by
  simp only [byteArray_get!_set!, ByteArray.size_set!]
  split_ifs <;> grind

/-- An array lookup after `Array.setIfInBounds` (covering `Array.set!` via
`Array.set!_eq_setIfInBounds`). -/
@[scoped simp, scoped grind =]
theorem getElem!_setIfInBounds {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α) :
    (a.setIfInBounds i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs <;> grind

attribute [scoped grind =] Array.set!_eq_setIfInBounds

/-- An array lookup after `Array.push`. -/
@[scoped simp, scoped grind =]
theorem getElem!_push {α : Type*} [Inhabited α] (a : Array α) (x : α) (i : ℕ) :
    (a.push x)[i]! = if i = a.size then x else a[i]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- An array lookup after `Array.modify`. -/
@[scoped simp, scoped grind =]
theorem getElem!_modify {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (f : α → α) :
    (a.modify i f)[j]! = if i = j ∧ i < a.size then f a[j]! else a[j]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

/-- An array lookup after `Array.swapIfInBounds`. -/
@[scoped grind =]
theorem getElem!_swapIfInBounds {α : Type*} [Inhabited α] (a : Array α) (i j k : ℕ) :
    (a.swapIfInBounds i j)[k]! =
      if i < a.size ∧ j < a.size then
        if k = i then a[j]! else if k = j then a[i]! else a[k]!
      else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size <;> by_cases hj : j < a.size
  · simp only [Array.swapIfInBounds_def, hi, hj, dite_true, Array.getElem?_swap, and_self,
      ↓reduceIte]
    split_ifs <;> grind
  all_goals simp only [Array.swapIfInBounds_def, hi, hj, dite_true, dite_false, and_false,
    false_and, ↓reduceIte]

/-! ### Literal codes -/

private theorem xor_one_mod_two (ℓ : ℕ) : (ℓ ^^^ 1) % 2 = (ℓ + 1) % 2 := by
  have := @Nat.xor_mod_two_eq_one ℓ 1
  grind

private theorem xor_one_ne (ℓ : ℕ) : ℓ ^^^ 1 ≠ ℓ := fun h => by
  have := xor_one_mod_two ℓ
  omega

/-- Flipping the polarity bit of a literal code preserves the `2 * n` variable bound. -/
@[scoped grind =]
theorem xor_one_lt {ℓ n : ℕ} : ℓ ^^^ 1 < 2 * n ↔ ℓ < 2 * n := by
  have : (ℓ ^^^ 1) / 2 = ℓ / 2 := by simp [Nat.xor_div_two]
  omega

/-- Codes on the same variable are equal or opposite. -/
private theorem code_eq_or_xor {ℓ m : ℕ} (h : ℓ / 2 = m / 2) : m = ℓ ∨ m = ℓ ^^^ 1 := by
  have : (ℓ ^^^ 1) / 2 = ℓ / 2 := by simp [Nat.xor_div_two]
  have := xor_one_mod_two ℓ
  omega

/-- The literal of a code: `2 i` is the `i`-th variable met, `2 i + 1` its negation. -/
@[expose] def dec (vars : Array ℕ) (ℓ : ℕ) : Literal ℕ := (vars[ℓ / 2]!, ℓ % 2 == 0)

private theorem dec_xor (vars : Array ℕ) (ℓ : ℕ) :
    dec vars (ℓ ^^^ 1) = Std.Internal.Sat.Literal.negate (dec vars ℓ) := by
  simp only [dec, Nat.xor_div_two, Nat.reduceDiv, Nat.xor_zero, Std.Internal.Sat.Literal.negate,
    xor_one_mod_two]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one ℓ with h | h <;> simp [h, Nat.add_mod]

/-- Decoding is injective on the codes of the variables met. -/
private theorem dec_inj {vars : Array ℕ} (hv : vars.toList.Nodup) {ℓ m : ℕ}
    (hℓ : ℓ < 2 * vars.size) (hm : m < 2 * vars.size) (h : dec vars ℓ = dec vars m) : ℓ = m := by
  simp only [dec, Prod.mk.injEq, getElem!_pos vars (ℓ / 2) (by omega),
    getElem!_pos vars (m / 2) (by omega)] at h
  have := (List.Nodup.getElem_inj_iff hv (i := ℓ / 2) (j := m / 2) (hi := by grind)
    (hj := by grind)).1 (by simpa using h.1)
  have : ℓ % 2 = m % 2 := by grind
  omega

/-- The literals of the first `k` entries of a trail of codes. -/
@[expose] def tlits (vars : Array ℕ) (trail : Array ℕ) (k : ℕ) : List (Literal ℕ) :=
  (trail.toList.take k).map (dec vars)

/-- Membership of a decoded literal in a decoded trail is membership of the code. -/
private theorem dec_mem_tlits {vars trail : Array ℕ} (hv : vars.toList.Nodup)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (k : ℕ) :
    dec vars ℓ ∈ tlits vars trail k ↔ ℓ ∈ trail.toList.take k := by
  refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨ℓ, h, rfl⟩⟩
  obtain ⟨m, hm, he⟩ := List.mem_map.1 h
  rwa [dec_inj hv hℓ (ht m (by simpa using List.mem_of_mem_take hm)) he.symm]

/-- Codes of the variables met decode the same once more variables are met. -/
theorem dec_ext {vars vars' : Array ℕ} (h : vars.toList <+: vars'.toList) {ℓ : ℕ}
    (hℓ : ℓ < 2 * vars.size) : dec vars' ℓ = dec vars ℓ := by
  have hi : ℓ / 2 < vars.size := by omega
  have hi' : ℓ / 2 < vars'.size := lt_of_lt_of_le hi (by simpa using h.length_le)
  simp only [dec]
  rw [getElem!_pos vars _ hi, getElem!_pos vars' _ hi']
  have := h.getElem (i := ℓ / 2) (by simpa using hi)
  exact congrArg (·, _) (by simpa using this.symm)

theorem tlits_ext {vars vars' trail : Array ℕ} (h : vars.toList <+: vars'.toList)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) (k : ℕ) : tlits vars' trail k = tlits vars trail k :=
  List.map_congr_left fun m hm => dec_ext h (ht m (by simpa using List.mem_of_mem_take hm))

theorem tlits_take_sub {vars trail : Array ℕ} {k : ℕ} :
    ∀ l ∈ tlits vars trail k, l ∈ tlits vars trail trail.size := fun _ hl => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  exact List.mem_map.2 ⟨m, by simpa [List.take_of_length_le] using List.mem_of_mem_take hm, rfl⟩

private theorem tlits_succ {vars trail : Array ℕ} {i : ℕ} (hi : i < trail.size) :
    tlits vars trail (i + 1) = tlits vars trail i ++ [dec vars trail[i]] := by
  simp [tlits, List.take_add_one, hi]

/-! ### The invariant -/

/-- The consecutive pairs of a list. -/
@[expose] def pairsL : List ℕ → List (ℕ × ℕ)
  | a :: b :: r => (a, b) :: pairsL r
  | _ => []

/-- A list of pairs, flattened. -/
@[expose] def flatL : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.1 :: p.2 :: flatL ps

/-- The total of the second components of the pairs naming `c`. -/
@[expose] def psum (c : ℕ) (P : List (ℕ × ℕ)) : ℕ := ((P.filter (·.1 == c)).map (·.2)).sum

/-- The total of the second components of the pairs of `os` naming `c`. -/
abbrev wsum (c : ℕ) (os : Array ℕ) : ℕ := psum c (pairsL os.toList)

theorem pairsL_drop (l : List ℕ) (i : ℕ) (h : i + 1 < l.length) :
    pairsL (l.drop i) = (l[i], l[i + 1]) :: pairsL (l.drop (i + 2)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  rfl

theorem pairsL_short {l : List ℕ} (h : l.length ≤ 1) : pairsL l = [] := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem flatL_append (A B : List (ℕ × ℕ)) : flatL (A ++ B) = flatL A ++ flatL B := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [flatL, ih]

@[scoped simp]
theorem pairsL_flatL (L : List (ℕ × ℕ)) : pairsL (flatL L) = L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [flatL, pairsL, ih]

@[scoped simp]
theorem length_flatL : ∀ B : List (ℕ × ℕ), (flatL B).length = 2 * B.length
  | [] => rfl
  | _ :: B => by
    simp [flatL, length_flatL B]
    omega

theorem flatL_even (L : List (ℕ × ℕ)) : (flatL L).length % 2 = 0 := by
  simp [length_flatL]

theorem pairsL_append : ∀ (A : List ℕ), A.length % 2 = 0 → ∀ B : List (ℕ × ℕ),
    pairsL (A ++ flatL B) = pairsL A ++ B
  | [], _, B => pairsL_flatL B
  | [_], h, _ => by simp at h
  | _ :: _ :: A, h, B => by
    simp only [List.length_cons] at h
    simpa [pairsL] using pairsL_append A (by omega) B

theorem flatL_pairsL : ∀ A : List ℕ, A.length % 2 = 0 → flatL (pairsL A) = A
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: A, h => by
    simp only [List.length_cons] at h
    simpa [pairsL, flatL] using flatL_pairsL A (by omega)

@[scoped simp]
theorem psum_append (c : ℕ) (A B : List (ℕ × ℕ)) :
    psum c (A ++ B) = psum c A + psum c B := by
  simp [psum, List.filter_append]

@[scoped simp]
theorem psum_single (c : ℕ) (p : ℕ × ℕ) :
    psum c [p] = if p.1 = c then p.2 else 0 := by
  by_cases h : p.1 = c <;> simp [psum, h]

/-- Dropping the pairs of dead constraints keeps the weight of a live one. -/
theorem wsum_filter {alive : ByteArray} {c : ℕ} (hc : alive.get! c ≠ 0)
    {os arr : Array ℕ}
    (harr : arr.toList = flatL ((pairsL os.toList).filter fun p => alive.get! p.1 != 0)) :
    wsum c arr = wsum c os := by
  simp only [wsum, psum, harr, pairsL_flatL, List.filter_filter]
  congr 2
  exact List.filter_congr fun p _ => by by_cases hp : p.1 = c <;> simp [hp, hc]

theorem wsum_append {os : Array ℕ} {A : List ℕ} {B : List (ℕ × ℕ)}
    (hos : os.toList = A ++ flatL B) (hA : A.length % 2 = 0) (c : ℕ) :
    wsum c os = psum c (pairsL A) + psum c B := by
  rw [wsum, hos, pairsL_append A hA B, psum_append]

/-- The terms of `c` with positive coefficients. -/
@[expose] def posTerms (c : PBConstr) : List (ℕ × Literal ℕ) := c.terms.filter (0 < ·.1)

/-- The terms the engine stores for the record `r`: coefficient and literal code by position. -/
@[expose] def stored (lits coeffs : Array ℕ) (r : CRec) : List (ℕ × ℕ) :=
  (List.range r.size).map fun k => (coeffs[r.start + k]!, lits[r.start + k]!)

/-- The codes at positions `[p, p + k)`. -/
def seg (L : Array ℕ) (p k : ℕ) : List ℕ :=
  (List.range k).map fun t => L[p + t]!

theorem seg_def (L : Array ℕ) (p k : ℕ) :
    seg L p k = (List.range k).map fun t => L[p + t]! := by
  rfl

theorem seg_zero (L : Array ℕ) (p : ℕ) : seg L p 0 = [] := by
  rfl

theorem seg_succ (L : Array ℕ) (p k : ℕ) :
    seg L p (k + 1) = seg L p k ++ [L[p + k]!] := by
  simp [seg, List.range_succ]

theorem mem_seg {L : Array ℕ} {p k t : ℕ} (ht : t < k) : L[p + t]! ∈ seg L p k :=
  List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩

/-- The literal codes the engine stores for the record `r`. -/
abbrev scodes (lits : Array ℕ) (r : CRec) : List ℕ := seg lits r.start r.size

/-- The stored literal codes are the second projections of the stored `(coeff, code)` pairs. -/
theorem scodes_eq_map_stored (lits coeffs : Array ℕ) (r : CRec) :
    scodes lits r = (stored lits coeffs r).map Prod.snd := by
  simp [scodes, seg, stored, List.map_map, Function.comp_def]

theorem mem_scodes {lits coeffs : Array ℕ} {r : CRec} {p : ℕ × ℕ}
    (hp : p ∈ stored lits coeffs r) : p.2 ∈ scodes lits r := by
  rw [scodes_eq_map_stored lits coeffs r]
  exact List.mem_map_of_mem hp

/-- The record `r` propagates through slack counters. -/
@[expose] def reg (r : CRec) : Bool := !r.clause && decide (0 < r.degree)

theorem reg_clause_false {r : CRec} (h : reg r = true) : r.clause = false := by
  simp only [reg, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

theorem reg_of_clause {r : CRec} (h : r.clause = true) : reg r = false := by
  simp [reg, h]

/-- A recorded conflict `cf` names a live constraint with negative slack on the full trail. -/
def ConflOk (vars : Array ℕ) (G : ℕ → Option PBConstr) (trail : Array ℕ)
    (cf : Option ℕ) : Prop :=
  ∀ k, cf = some k → ∃ pc, G k = some pc ∧ VeriPB.slack (tlits vars trail trail.size) pc < 0

theorem conflOk_iff {vars : Array ℕ} {G : ℕ → Option PBConstr} {trail : Array ℕ}
    {cf : Option ℕ} : ConflOk vars G trail cf ↔
      ∀ k, cf = some k → ∃ pc, G k = some pc ∧
        VeriPB.slack (tlits vars trail trail.size) pc < 0 := by rfl

theorem ConflOk.none {vars : Array ℕ} {G : ℕ → Option PBConstr} {trail : Array ℕ} :
    ConflOk vars G trail none := fun _ h => by cases h

theorem ConflOk.some {vars : Array ℕ} {G : ℕ → Option PBConstr} {trail : Array ℕ}
    {k : ℕ} {pc : PBConstr} (hG : G k = some pc)
    (hsl : VeriPB.slack (tlits vars trail trail.size) pc < 0) :
    ConflOk vars G trail (some k) := fun _ h => by
  cases h
  exact ⟨pc, hG, hsl⟩

/-- The assignment carried by a `Hot` loop result. -/
abbrev hotAsg (h : Hot) : Asg := ⟨h.value, h.reason, h.tpos, h.trail⟩

/-- Every occurrence list is either unchanged or compacted by dropping dead constraints. -/
def OccFiltered (alive : ByteArray) (occ occ' : Array (Array ℕ)) : Prop :=
  ∀ ℓ : ℕ, occ'[ℓ]! = occ[ℓ]! ∨
    occ'[ℓ]!.toList = flatL ((pairsL occ[ℓ]!.toList).filter fun p => alive.get! p.1 != 0)

theorem occFiltered_iff {alive : ByteArray} {occ occ' : Array (Array ℕ)} :
    OccFiltered alive occ occ' ↔ ∀ ℓ : ℕ, occ'[ℓ]! = occ[ℓ]! ∨
      occ'[ℓ]!.toList = flatL ((pairsL occ[ℓ]!.toList).filter fun p => alive.get! p.1 != 0) := by
  rfl

theorem OccFiltered.refl (alive : ByteArray) (occ : Array (Array ℕ)) :
    OccFiltered alive occ occ := fun _ => Or.inl rfl

/-- Filtering out the dead pairs twice is filtering once. -/
private theorem OccFiltered.trans {alive : ByteArray} {occ₀ occ₁ occ₂ : Array (Array ℕ)}
    (h1 : OccFiltered alive occ₀ occ₁) (h2 : OccFiltered alive occ₁ occ₂) :
    OccFiltered alive occ₀ occ₂ := fun ℓ => by
  rcases h2 ℓ with h2 | h2
  · exact h2 ▸ h1 ℓ
  · rcases h1 ℓ with h1 | h1
    · exact Or.inr (h1 ▸ h2)
    · refine Or.inr ?_
      rw [h2, h1, pairsL_flatL, List.filter_filter]
      exact congrArg flatL (List.filter_congr fun _ _ => by simp)

/-- The engine record `r`, with the term arrays, represents the constraint `pc`: the same degree
and the codes of its terms with positive coefficients; for a constraint propagating through its
slack, the same coefficients too; for a clause, a positive degree, two terms at least, and a
slack of the empty trail at least the true one. -/
structure Rep (vars lits coeffs : Array ℕ) (r : CRec) (pc : PBConstr) : Prop where
  degree : r.degree = pc.degree
  lt : ∀ ℓ ∈ scodes lits r, ℓ < 2 * vars.size
  codes : ((scodes lits r).map (dec vars)).Perm ((posTerms pc).map (·.2))
  terms : r.clause = false →
    ((stored lits coeffs r).map fun p => (p.1, dec vars p.2)).Perm (posTerms pc)
  clause : r.clause = true →
    0 < pc.degree ∧ 2 ≤ r.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ r.slack0

/-- A well-formed assignment over `n` variables: values agree with the trail, which assigns each
variable at most once, and the trail positions are recorded. -/
structure AsgOk (n : ℕ) (a : Asg) : Prop where
  value_size : a.value.size = 2 * n
  reason_size : a.reason.size = n
  tpos_size : a.tpos.size = n
  trail_lt : ∀ ℓ ∈ a.trail, ℓ < 2 * n
  nodup : (a.trail.toList.map (· / 2)).Nodup
  value_eq : ∀ ℓ, ℓ < 2 * n →
    a.value.get! ℓ = if ℓ ∈ a.trail then 1 else if ℓ ^^^ 1 ∈ a.trail then 2 else 0
  tpos_eq : ∀ k (hk : k < a.trail.size), a.tpos[a.trail[k] / 2]! = k

/-- A code and its negation are not both on the trail. -/
theorem not_both {n : ℕ} {a : Asg} (h : AsgOk n a) {m : ℕ} (hm : m ∈ a.trail)
    (hm' : m ^^^ 1 ∈ a.trail) : False := by
  have := List.inj_on_of_nodup_map h.nodup (Array.mem_def.1 hm) (Array.mem_def.1 hm')
    (by simp [Nat.xor_div_two])
  exact xor_one_ne m this.symm

/-- Every trail entry from `m` on is forced, on the entries before it, by its reason. -/
def ChainFrom (vars : Array ℕ) (G : ℕ → Option PBConstr) (m : ℕ) (a : Asg) : Prop :=
  ∀ k (hk : k < a.trail.size), m ≤ k → ∃ pc, G a.reason[a.trail[k] / 2]! = some pc ∧
    Forces (tlits vars a.trail k) pc (dec vars a.trail[k])

theorem chainFrom_iff {vars : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ} {a : Asg} :
    ChainFrom vars G m a ↔ ∀ k (hk : k < a.trail.size), m ≤ k →
      ∃ pc, G a.reason[a.trail[k] / 2]! = some pc ∧
        Forces (tlits vars a.trail k) pc (dec vars a.trail[k]) := by rfl

/-- `a'` extends the trail of `a`, keeping the reasons of its entries. -/
def AsgExt (a a' : Asg) : Prop :=
  a.trail.toList <+: a'.trail.toList ∧ ∀ ℓ ∈ a.trail, a'.reason[ℓ / 2]! = a.reason[ℓ / 2]!

theorem asgExt_iff {a a' : Asg} : AsgExt a a' ↔
    a.trail.toList <+: a'.trail.toList ∧ ∀ ℓ ∈ a.trail, a'.reason[ℓ / 2]! = a.reason[ℓ / 2]! := by
  rfl

/-- The structural invariant of the engine, relative to the constraints `G` of its live engine
indices. -/
structure InvCore (s : EState) (G : ℕ → Option PBConstr) : Prop where
  nodup : s.vars.toList.Nodup
  idx_some : ∀ x i, s.varIdx[x]? = some i → i < s.vars.size ∧ s.vars[i]! = x
  idx_mem : ∀ i, i < s.vars.size → s.varIdx[s.vars[i]!]? = some i
  asg : AsgOk s.vars.size s.asg
  watches_size : s.watches.size = 2 * s.vars.size
  occ_size : s.occ.size = 2 * s.vars.size
  qhead_le : s.qhead ≤ s.asg.trail.size
  cons_pos : 1 ≤ s.cons.size
  cpos_size : s.cpos.size = s.cons.size
  slack_size : s.slack.size = s.cons.size
  alive_size : s.cons.size ≤ s.alive.size
  rr_size : s.cons.size ≤ s.rootReason.size
  coeffs_size : s.coeffs.size = s.lits.size
  layout : ∀ c, 1 ≤ c → c < s.cons.size → s.cons[c]!.start = s.cpos[c]! ∧
    s.cons[c]!.start + s.cons[c]!.size =
      if c + 1 < s.cons.size then s.cpos[c + 1]! else s.lits.size
  alive0 : s.alive.get! 0 = 0
  live : ∀ c, (G c).isSome ↔ c < s.cons.size ∧ s.alive.get! c ≠ 0
  rep : ∀ c pc, G c = some pc → Rep s.vars s.lits s.coeffs s.cons[c]! pc
  occ_even : ∀ ℓ : ℕ, s.occ[ℓ]!.size % 2 = 0
  occ_name : ∀ ℓ : ℕ, ∀ p ∈ pairsL s.occ[ℓ]!.toList, p.1 < s.cons.size ∧
    (s.alive.get! p.1 ≠ 0 → reg s.cons[p.1]! = true)
  occ_exact : ∀ c pc, G c = some pc → reg s.cons[c]! = true → ∀ ℓ : ℕ,
    wsum c s.occ[ℓ]! = (((stored s.lits s.coeffs s.cons[c]!).filter (·.2 == ℓ)).map (·.1)).sum
  watch_name : ∀ ℓ : ℕ, ∀ c ∈ s.watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true
  watch_count : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
    s.watches[ℓ]!.count c ≤ [s.lits[s.cons[c]!.start]!, s.lits[s.cons[c]!.start + 1]!].count ℓ
  roots : ∀ i ∈ s.roots, i < s.cons.size ∧ (s.cons[i]!.clause = true ∨ 0 < s.cons[i]!.degree)

/-- The slack counter of every live constraint propagating through it is its slack on the
processed part of the trail. -/
def SlackOk (s : EState) (G : ℕ → Option PBConstr) : Prop :=
  ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc

theorem slackOk_iff {s : EState} {G : ℕ → Option PBConstr} :
    SlackOk s G ↔ ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc := by rfl

/-- `SlackOk` depends only on `vars`, `cons`, `asg`, `qhead`, and `slack`. -/
theorem SlackOk.of_eq {s s' : EState} {G : ℕ → Option PBConstr} (hs : SlackOk s G)
    (hv : s'.vars = s.vars := by rfl) (hc : s'.cons = s.cons := by rfl)
    (ha : s'.asg = s.asg := by rfl) (hq : s'.qhead = s.qhead := by rfl)
    (hsl : s'.slack = s.slack := by rfl) : SlackOk s' G :=
  fun c pc hG hr => hv ▸ ha ▸ hq ▸ hsl ▸ hs c pc hG (hc ▸ hr)

/-- The slack counters are right, except perhaps that of the record `i`. -/
def SlackOkBut (s : EState) (G : ℕ → Option PBConstr) (i : ℕ) : Prop :=
  ∀ c pc, G c = some pc → reg s.cons[c]! = true → c ≠ i →
    s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc

theorem slackOkBut_iff {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} :
    SlackOkBut s G i ↔ ∀ c pc, G c = some pc → reg s.cons[c]! = true → c ≠ i →
      s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc := by rfl

/-- A record `i` that does not propagate through its slack counter needs no right counter. -/
theorem SlackOkBut.of_not_reg {s : EState} {G : ℕ → Option PBConstr} {i : ℕ}
    (hs : SlackOkBut s G i) (hi : reg s.cons[i]! = false) : SlackOk s G :=
  fun _ _ hc hreg => hs _ _ hc hreg fun h => by simp [h, hi] at hreg

/-- Setting the slack counter of the record `i` to its slack makes all the counters right. -/
theorem SlackOkBut.set {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (hs : SlackOkBut s G i) (hG : G i = some pc) (hi : i < s.slack.size) :
    SlackOk { s with slack := s.slack.set! i (VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc) }
      G := fun c pc' hc hreg => by
  by_cases hci : c = i
  · subst hci
    cases hG.symm.trans hc
    exact Array.getElem!_set!_self _ _ _ hi
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hci)]
    exact hs c pc' hc hreg hci

/-- A live engine index names a record other than the dummy record `0`. -/
theorem InvCore.live_pos {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {c : ℕ} {pc : PBConstr} (hc : G c = some pc) : 1 ≤ c ∧ c < s.cons.size := by
  have hl := (h.live c).1 (by simp [hc])
  exact ⟨Nat.pos_of_ne_zero fun he => hl.2 (he ▸ h.alive0), hl.1⟩

/-- No constraint has the next engine index. -/
theorem InvCore.none_of_size {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) :
    G s.cons.size = none := by
  cases hg : G s.cons.size with
  | none => rfl
  | some _ => exact absurd ((h.live s.cons.size).1 (by simp [hg])).1 (Nat.lt_irrefl _)

/-- The invariant of the engine between its operations: the structural invariant, the slack
counters and, unless the root level is to be rebuilt, a root level whose entries are forced by
live reasons, marked as root reasons, and whose conflict, if any, is real. -/
structure Inv (s : EState) (G : ℕ → Option PBConstr) : Prop extends InvCore s G where
  slack : SlackOk s G
  rootLen : s.dirty = false → s.rootLen = s.asg.trail.size
  rr : s.dirty = false → ∀ k (hk : k < s.asg.trail.size),
    s.rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0
  chain : s.dirty = false → ChainFrom s.vars G 0 s.asg
  conflict : s.dirty = false → ConflOk s.vars G s.asg.trail s.rootConflict

/-- A state to be rebuilt needs only the structural invariant and the slack counters. -/
theorem Inv.of_dirty {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (hd : s.dirty = true) : Inv s G :=
  { h with
    slack := hs
    rootLen := by simp [hd]
    rr := by simp [hd]
    chain := by simp [hd]
    conflict := by simp [hd] }

/-! ### Slack through the stored terms -/

/-- Dropping the terms with a zero coefficient changes no sum of coefficients. -/
private theorem sum_posTerms (ts : List (ℕ × Literal ℕ)) (p : ℕ × Literal ℕ → Bool) :
    ((ts.filter p).map (·.1)).sum = (((ts.filter (0 < ·.1)).filter p).map (·.1)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h0 : 0 < t.1 <;> by_cases hp : p t <;> simp [h0, hp, ih]
    omega

theorem coeffSum_posTerms (c : PBConstr) : coeffSum (posTerms c) = coeffSum c.terms := by
  simpa [coeffSum, posTerms] using (sum_posTerms c.terms fun _ => true).symm

theorem slack_posTerms (ρ : List (Literal ℕ)) (pc : PBConstr) :
    VeriPB.slack ρ pc =
      (coeffSum ((posTerms pc).filter fun t => !falsified ρ t) : ℤ) - pc.degree := by
  unfold VeriPB.slack coeffSum posTerms
  rw [sum_posTerms]

/-- The slack of a constraint is at most the sum of its coefficients less its degree. -/
theorem slack_le_coeffSum (ρ : List (Literal ℕ)) (c : PBConstr) :
    VeriPB.slack ρ c ≤ (coeffSum c.terms : ℤ) - c.degree := by
  simpa [VeriPB.slack, falsified] using slack_anti (ρ := []) (ρ' := ρ) (by simp) c

/-- The trail falsifies the term on the code `ℓ` exactly when it holds `ℓ ^^^ 1`. -/
theorem falsified_dec {vars trail : Array ℕ} (hv : vars.toList.Nodup)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (k a : ℕ) :
    falsified (tlits vars trail k) (a, dec vars ℓ) = decide (ℓ ^^^ 1 ∈ trail.toList.take k) := by
  rw [falsified, ← dec_xor, Bool.eq_iff_iff]
  simpa [List.contains_iff_mem] using dec_mem_tlits hv ht (xor_one_lt.2 hℓ) k

/-! ### Assignments -/

theorem AsgExt.refl (a : Asg) : AsgExt a a := ⟨List.prefix_refl _, fun _ _ => rfl⟩

theorem AsgExt.trans {a b c : Asg} (h₁ : AsgExt a b) (h₂ : AsgExt b c) : AsgExt a c :=
  ⟨h₁.1.trans h₂.1, fun ℓ hℓ => by
    rw [h₂.2 ℓ (Array.mem_def.2 (h₁.1.subset (Array.mem_def.1 hℓ))), h₁.2 ℓ hℓ]⟩

theorem AsgExt.size_le {a b : Asg} (h : AsgExt a b) : a.trail.size ≤ b.trail.size := by
  simpa using h.1.length_le

/-- The entries of a trail prefix are those of the extended trail. -/
theorem ext_getElem {a b : Asg} (h : AsgExt a b) {k : ℕ} (hk : k < a.trail.size) :
    b.trail[k]'(Nat.lt_of_lt_of_le hk h.size_le) = a.trail[k] := by
  have := h.1.getElem (i := k) (by simpa using hk)
  simpa using this.symm

theorem AsgExt.take_eq {a b : Asg} (h : AsgExt a b) :
    b.trail.take a.trail.size = a.trail :=
  Array.toList_inj.1 (by simpa using (List.prefix_iff_eq_take.1 h.1).symm)

theorem ext_tlits {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) {k : ℕ}
    (hk : k ≤ a.trail.size) : tlits vars b.trail k = tlits vars a.trail k := by
  unfold tlits
  obtain ⟨t, ht⟩ := h.1
  rw [← ht, List.take_append_of_le_length (by simpa using hk)]

/-- The trail positions of an assignment hold distinct variables. -/
private theorem idx_unique {N : ℕ} {a : Asg} (h : AsgOk N a) {j k : ℕ}
    (hj : j < a.trail.size) (hk : k < a.trail.size) (he : a.trail[j] / 2 = a.trail[k] / 2) :
    j = k :=
  (List.Nodup.getElem_inj_iff h.nodup (hi := by simpa using hj) (hj := by simpa using hk)).1
    (by simpa using he)

theorem var_notin {N : ℕ} {a : Asg} (h : AsgOk N a) {i : ℕ} (hi : i < a.trail.size)
    {m : ℕ} (hm : m ∈ a.trail.toList.take i) : m / 2 ≠ a.trail[i] / 2 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hm
  simp only [Array.length_toList, Array.getElem_toList] at hj ⊢
  exact fun he => absurd (idx_unique h (by omega) hi he) (by omega)

/-- A code is on the first `q` entries of the trail exactly when its recorded position is
below `q`. -/
private theorem mem_take_iff {N : ℕ} {a : Asg} (h : AsgOk N a) {m : ℕ} (hm : m ∈ a.trail)
    (q : ℕ) : m ∈ a.trail.toList.take q ↔ a.tpos[m / 2]! < q := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hm
  rw [h.tpos_eq k hk, List.mem_take_iff_getElem]
  refine ⟨fun ⟨j, hj, he⟩ => ?_, fun hq => ⟨k, by grind, by simp⟩⟩
  simp only [Array.length_toList, Array.getElem_toList] at hj he
  have := idx_unique h (by omega) hk (congrArg (· / 2) he)
  omega

/-- A code is falsified by the processed part of the trail exactly when its value is false and
its variable was assigned before `q`. -/
theorem falseProc {N : ℕ} {a : Asg} (h : AsgOk N a) {ℓ : ℕ} (hℓ : ℓ < 2 * N) (q : ℕ) :
    (litVal a.value ℓ == 2 && decide (a.tpos[ℓ / 2]! < q)) =
      decide (ℓ ^^^ 1 ∈ a.trail.toList.take q) := by
  simp only [litVal, h.value_eq ℓ hℓ]
  by_cases hx : ℓ ^^^ 1 ∈ a.trail
  · have hn : ℓ ∉ a.trail := fun hl => not_both h hl hx
    have := mem_take_iff h hx q
    simp only [Nat.xor_div_two, Nat.reduceDiv, Nat.xor_zero] at this
    simp [hn, hx, this]
  · have : ℓ ^^^ 1 ∉ a.trail.toList.take q := fun h' => hx (by simpa using List.mem_of_mem_take h')
    by_cases hl : ℓ ∈ a.trail <;> simp [hl, hx, this]

/-- Extending a chain by an assignment whose new entries are forced. -/
theorem ChainFrom.ext {vars : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ} {a a' : Asg}
    (h : ChainFrom vars G m a) (he : AsgExt a a') (hn : ChainFrom vars G a.trail.size a') :
    ChainFrom vars G m a' := fun k hk hm => by
  by_cases hka : k < a.trail.size
  · obtain ⟨pc, hG, hF⟩ := h k hka hm
    exact ⟨pc, by simpa [ext_getElem he hka, he.2 _ (Array.getElem_mem hka)] using hG,
      by simpa [ext_getElem he hka, ext_tlits he (Nat.le_of_lt hka)] using hF⟩
  · exact hn k hk (by omega)

theorem ChainFrom.of_size (vars : Array ℕ) (G : ℕ → Option PBConstr) (a : Asg) :
    ChainFrom vars G a.trail.size a := fun _ hk hm => absurd hk (by omega)

private theorem ChainFrom.vars_ext {vars vars' : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ}
    {a : Asg} (hc : ChainFrom vars G m a) (h : vars.toList <+: vars'.toList)
    (ht : ∀ ℓ ∈ a.trail, ℓ < 2 * vars.size) : ChainFrom vars' G m a := fun k hk hm => by
  obtain ⟨pc, hpc, hF⟩ := hc k hk hm
  exact ⟨pc, hpc, by
    rw [tlits_ext h ht, dec_ext h (ht _ (by simp))]
    exact hF⟩

private theorem ChainFrom.mono {vars : Array ℕ} {G G' : ℕ → Option PBConstr} {m : ℕ} {a : Asg}
    (hc : ChainFrom vars G m a) (hG : ∀ c pc, G c = some pc → G' c = some pc) :
    ChainFrom vars G' m a := fun k hk hm =>
  (hc k hk hm).imp fun _ h => ⟨hG _ _ h.1, h.2⟩

/-- The constraints of a new engine index extend those before. -/
theorem update_some_of {G : ℕ → Option PBConstr} {i : ℕ} (hi : G i = none)
    {pc : PBConstr} {c : ℕ} {pc' : PBConstr} (hc : G c = some pc') :
    Function.update G i (some pc) c = some pc' := by
  simpa [Function.update, show c ≠ i from fun he => by simp [he, hi] at hc] using hc

/-- Lifting a root chain across new variables, a pushed constraint, and new forced propagations. -/
theorem ChainFrom.extend_added {s s' : EState} {G : ℕ → Option PBConstr} {pc : PBConstr}
    (h : Inv s G) (hd : s.dirty = false) (hGi : G s.cons.size = none)
    (hv : s.vars.toList <+: s'.vars.toList) (he : AsgExt s.asg s'.asg)
    (hn : ChainFrom s'.vars (Function.update G s.cons.size (some pc)) s.asg.trail.size s'.asg) :
    ChainFrom s'.vars (Function.update G s.cons.size (some pc)) 0 s'.asg :=
  (((h.chain hd).vars_ext hv h.asg.trail_lt).mono fun _ _ => update_some_of hGi).ext he hn

/-- A chain carries over to an assignment with the same trail and the same reasons on it. -/
private theorem ChainFrom.congr {vars : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ} {a a' : Asg}
    (hc : ChainFrom vars G m a) (ht : a'.trail = a.trail)
    (hr : ∀ ℓ ∈ a.trail, a'.reason[ℓ / 2]! = a.reason[ℓ / 2]!) : ChainFrom vars G m a' :=
  fun k hk hm => by
    have hk' : k < a.trail.size := ht ▸ hk
    obtain ⟨pc, hpc, hF⟩ := hc k hk' hm
    have htk : a'.trail[k] = a.trail[k] := by simp [ht]
    exact ⟨pc, by simpa [htk, hr _ (Array.getElem_mem hk')] using hpc,
      by simpa [htk, ht] using hF⟩

/-- A state with the root trail, the reasons and the root marks of an invariant state, and more
variables, has its root level. -/
theorem Inv.of_root {s₁ X : EState} {G : ℕ → Option PBConstr} (h₁ : Inv s₁ G)
    (hd₁ : s₁.dirty = false) (hX : InvCore X G) (hXS : SlackOk X G)
    (e2 : X.rootLen = s₁.rootLen) (e3 : X.rootConflict = s₁.rootConflict)
    (htr : X.asg.trail = s₁.asg.trail)
    (hre : ∀ ℓ ∈ s₁.asg.trail, X.asg.reason[ℓ / 2]! = s₁.asg.reason[ℓ / 2]!)
    (hv : s₁.vars.toList <+: X.vars.toList)
    (hrr : ∀ j, (G j).isSome → X.rootReason.get! j = s₁.rootReason.get! j) : Inv X G := by
  have hch := ((h₁.chain hd₁).vars_ext hv h₁.asg.trail_lt).congr htr hre
  exact { hX with
    slack := hXS
    rootLen := fun _ => by simpa [e2, htr] using h₁.rootLen hd₁
    rr := fun _ k hk => by
      obtain ⟨pc, hpc, -⟩ := hch k hk (Nat.zero_le _)
      have htk : X.asg.trail[k] = s₁.asg.trail[k]'(htr ▸ hk) := by simp [htr]
      rw [hrr _ (hpc ▸ rfl), htk, hre _ (by simp)]
      exact h₁.rr hd₁ k (htr ▸ hk)
    chain := fun _ => hch
    conflict := fun _ k hk => by
      obtain ⟨pc, hpc, hsl⟩ := h₁.conflict hd₁ k (e3 ▸ hk)
      exact ⟨pc, hpc, by simpa [htr, tlits_ext hv h₁.asg.trail_lt] using hsl⟩ }

/-- An unassigned code is not on the trail, nor is its negation. -/
private theorem zero {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) : ℓ ∉ a.trail ∧ ℓ ^^^ 1 ∉ a.trail := by
  have hv0 := h.value_eq ℓ hℓ
  by_cases h1 : ℓ ∈ a.trail <;> by_cases h2 : ℓ ^^^ 1 ∈ a.trail <;> simp_all

/-- An unassigned code is neither true nor false on the trail. -/
theorem AsgOk.not_mem_of_zero {vars : Array ℕ} {a : Asg} (h : AsgOk vars.size a)
    (hv : vars.toList.Nodup) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0) :
    Std.Internal.Sat.Literal.negate (dec vars ℓ) ∉ tlits vars a.trail a.trail.size := by
  rw [← dec_xor, dec_mem_tlits hv h.trail_lt (xor_one_lt.2 hℓ)]
  exact fun hm => (zero h hℓ h0).2 (Array.mem_def.2 (List.mem_of_mem_take hm))

/-- The variable of an unassigned code is not on the trail. -/
private theorem var_ne {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) {m : ℕ} (hm : m ∈ a.trail) : m / 2 ≠ ℓ / 2 := fun he => by
  obtain ⟨h1, h2⟩ := zero h hℓ h0
  rcases code_eq_or_xor he.symm with rfl | rfl
  · exact h1 hm
  · exact h2 hm

theorem AsgOk.assign {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ r : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) :
    AsgOk n (a.assign ℓ r) ∧ AsgExt a (a.assign ℓ r) ∧ (a.assign ℓ r).trail = a.trail.push ℓ ∧
      (a.assign ℓ r).reason[ℓ / 2]! = r := by
  obtain ⟨-, hz2⟩ := zero h hℓ h0
  have hne : ∀ m ∈ a.trail, m / 2 ≠ ℓ / 2 := fun m hm => var_ne h hℓ h0 hm
  obtain ⟨value, reason, tpos, trail⟩ := a
  obtain ⟨hvs, hrs, hts, htl, hnd, hve, htp⟩ := h
  simp only [Asg.assign]
  refine ⟨⟨by simp [hvs], by simp [hrs], by simp [hts],
      fun m hm => (Array.mem_push.1 hm).elim (htl m) (· ▸ hℓ), ?_, ?_, ?_⟩,
    ⟨by simp [List.prefix_append], fun m hm => by
      have : ℓ / 2 ≠ m / 2 := fun e => hne _ hm e.symm
      simp [this]⟩,
    trivial, by simp [hrs, show ℓ / 2 < n by omega]⟩
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun _ hx' _ hy => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx'
    exact List.mem_singleton.1 hy ▸ hne _ (Array.mem_def.2 hm)
  · intro m hm
    rw [byteArray_get!_setPair value (hvs ▸ hℓ) (hvs ▸ xor_one_lt.2 hℓ)]
    by_cases h1 : m = ℓ ^^^ 1
    · subst h1
      have hnt : ℓ ^^^ 1 ∉ trail.push ℓ := fun h' =>
        (Array.mem_push.1 h').elim hz2 (xor_one_ne ℓ)
      simp [hnt, Nat.xor_assoc]
    · by_cases h2 : m = ℓ
      · subst h2
        simp [h1]
      · simpa [h1, h2, show m ^^^ 1 ≠ ℓ from fun e => h1 (by simp [← e, Nat.xor_assoc])] using
          hve m hm
  · intro k hk
    by_cases hk' : k < trail.size
    · simp [Array.getElem_push_lt hk',
        show ℓ / 2 ≠ trail[k] / 2 from fun e => hne _ (Array.getElem_mem hk') e.symm, htp k hk']
    · obtain rfl : k = trail.size := by grind
      simp [hts, show ℓ / 2 < n by omega]

private theorem AsgOk.assign_chain {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (h : AsgOk vars.size a) {ℓ r : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0)
    {pc : PBConstr} (hG : G r = some pc)
    (hF : Forces (tlits vars a.trail a.trail.size) pc (dec vars ℓ)) :
    ChainFrom vars G a.trail.size (a.assign ℓ r) := by
  obtain ⟨-, -, ht, hr⟩ := h.assign (r := r) hℓ h0
  intro k hk hm
  have hk2 : k = a.trail.size := by
    simp only [ht, Array.size_push] at hk
    omega
  subst hk2
  exact ⟨pc, by simp [ht, hr, hG], by simpa [tlits, ht, List.take_of_length_le] using hF⟩

/-- A valid assignment extension whose new trail entries are all forced. -/
structure AsgProgress (vars : Array ℕ) (G : ℕ → Option PBConstr) (a a' : Asg) :
    Prop where
  ok : AsgOk vars.size a'
  ext : AsgExt a a'
  chain : ChainFrom vars G a.trail.size a'

theorem AsgProgress.refl {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (ha : AsgOk vars.size a) : AsgProgress vars G a a :=
  ⟨ha, AsgExt.refl a, ChainFrom.of_size vars G a⟩

theorem AsgProgress.trans {vars : Array ℕ} {G : ℕ → Option PBConstr} {a b c : Asg}
    (h1 : AsgProgress vars G a b) (h2 : AsgProgress vars G b c) : AsgProgress vars G a c :=
  ⟨h2.ok, h1.ext.trans h2.ext, h1.chain.ext h2.ext h2.chain⟩

theorem AsgProgress.assign {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (ha : AsgOk vars.size a) {ℓ r : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0)
    {pc : PBConstr} (hG : G r = some pc)
    (hF : Forces (tlits vars a.trail a.trail.size) pc (dec vars ℓ)) :
    AsgProgress vars G a (a.assign ℓ r) := by
  obtain ⟨h1, h2, -, -⟩ := ha.assign (r := r) hℓ h0
  exact ⟨h1, h2, ha.assign_chain hℓ h0 hG hF⟩

/-! ### Propagation primitives and term-slice lemmas -/

private theorem mem_stored_of_range {lits coeffs : Array ℕ} {r : CRec} {k : ℕ} (h1 : r.start ≤ k)
    (h2 : k < r.start + r.size) :
    (coeffs[k]!, lits[k]!) ∈ stored lits coeffs r ∧ lits[k]! ∈ scodes lits r := by
  have hmem : (coeffs[k]!, lits[k]!) ∈ stored lits coeffs r :=
    List.mem_map.2 ⟨k - r.start, List.mem_range.2 (by omega), by simp [Nat.add_sub_cancel' h1]⟩
  exact ⟨hmem, mem_scodes hmem⟩

/-- A stored term of a constraint propagating through its slack is a term of the constraint. -/
private theorem term_mem {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) {k : ℕ} (h1 : r.start ≤ k)
    (h2 : k < r.start + r.size) :
    (coeffs[k]!, dec vars lits[k]!) ∈ pc.terms ∧ lits[k]! < 2 * vars.size := by
  obtain ⟨hm, hs⟩ := mem_stored_of_range (lits := lits) (coeffs := coeffs) h1 h2
  exact ⟨List.mem_of_mem_filter ((hrep.terms hcl).mem_iff.1 (List.mem_map.2 ⟨_, hm, rfl⟩)),
    hrep.lt _ hs⟩

theorem tlits_sub {vars t : Array ℕ} {k k' : ℕ} (h : k ≤ k') {l : Literal ℕ}
    (hl : l ∈ tlits vars t k) : l ∈ tlits vars t k' := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  exact List.mem_map.2 ⟨m, List.mem_of_mem_take (by rwa [List.take_take, Nat.min_eq_left h]), rfl⟩

/-- The literals of a trail are among those of an extension. -/
private theorem tlits_ext_sub {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) {l : Literal ℕ}
    (hl : l ∈ tlits vars a.trail a.trail.size) : l ∈ tlits vars b.trail b.trail.size :=
  tlits_sub h.size_le (ext_tlits h le_rfl ▸ hl)

/-- The slack falls along an extension. -/
private theorem slack_ext {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) (pc : PBConstr) :
    VeriPB.slack (tlits vars b.trail b.trail.size) pc ≤
      VeriPB.slack (tlits vars a.trail a.trail.size) pc :=
  slack_anti (fun _ hl => tlits_ext_sub h hl) pc

private theorem propagatePB_go {vars : Array ℕ} {G : ℕ → Option PBConstr} {cons : Array CRec}
    {lits coeffs : Array ℕ} {c : ℕ} {sl : ℤ} {pc : PBConstr}
    (hv : vars.toList.Nodup) (hrep : Rep vars lits coeffs cons[c]! pc)
    (hcl : cons[c]!.clause = false) (hG : G c = some pc) :
    ∀ n k (a : Asg), cons[c]!.start + cons[c]!.size - k = n → cons[c]!.start ≤ k →
      AsgOk vars.size a → VeriPB.slack (tlits vars a.trail a.trail.size) pc ≤ sl →
      AsgProgress vars G a
        (propagatePB.go lits coeffs c sl (cons[c]!.start + cons[c]!.size) k a)
  | 0, k, a, hn, _, ha, _ => by
    rw [propagatePB.go]
    split
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      omega
    · exact AsgProgress.refl ha
  | n + 1, k, a, hn, hk, ha, hsl => by
    rw [propagatePB.go]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hmem, hlt⟩ := term_mem hrep hcl hk h.1
      have h1 : AsgProgress vars G a (if (litVal a.value lits[k]! == 0) = true then
          a.assign lits[k]! c else a) := by
        by_cases hz : a.value.get! lits[k]! = 0
        · simpa [litVal, hz] using AsgProgress.assign ha hlt hz hG
            (forces_iff.2 ⟨ha.not_mem_of_zero hv hlt hz, _, hmem, by omega⟩)
        · simpa [litVal, hz] using AsgProgress.refl ha
      exact h1.trans (propagatePB_go hv hrep hcl hG n (k + 1) _ (by omega) (by omega) h1.ok
        (le_trans (slack_ext h1.ext pc) hsl))
    · exact AsgProgress.refl ha

theorem propagatePB_spec {vars : Array ℕ} {G : ℕ → Option PBConstr} {cons : Array CRec}
    {lits coeffs : Array ℕ} {c : ℕ} {sl : ℤ} {a : Asg} {pc : PBConstr}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a)
    (hrep : Rep vars lits coeffs cons[c]! pc) (hcl : cons[c]!.clause = false)
    (hG : G c = some pc) (hsl : VeriPB.slack (tlits vars a.trail a.trail.size) pc ≤ sl) :
    AsgProgress vars G a (Elab.propagatePB cons lits coeffs c sl a) :=
  propagatePB_go hv hrep hcl hG _ _ a rfl le_rfl ha hsl

/-- The coefficients of a constraint on a literal are those its stored terms put on the code. -/
private theorem sum_lit {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) (hv : vars.toList.Nodup)
    {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) :
    ((pc.terms.filter (·.2 == dec vars ℓ)).map (·.1)).sum =
      (((stored lits coeffs r).filter (·.2 == ℓ)).map (·.1)).sum := by
  rw [sum_posTerms, ← posTerms,
    ← (((hrep.terms hcl).filter (·.2 == dec vars ℓ)).map (·.1)).sum_nat, List.filter_map,
    List.map_map]
  have hf : (stored lits coeffs r).filter
      ((fun t => t.2 == dec vars ℓ) ∘ fun p => (p.1, dec vars p.2)) =
      (stored lits coeffs r).filter (·.2 == ℓ) := List.filter_congr fun p hp => by
    by_cases he : p.2 = ℓ
    · simp [he]
    · simp only [Function.comp_apply, beq_eq_beq, he, show dec vars p.2 ≠ dec vars ℓ from
        fun h => he (dec_inj hv (hrep.lt _ (mem_scodes hp)) hℓ h)]
  rw [hf]
  simp [Function.comp_def]

/-- Processing the trail entry at `q` lowers the slack by the coefficients of the terms on the
negation of its literal. -/
theorem slack_succ {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    {q : ℕ} (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hq : q < a.trail.size)
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) :
    VeriPB.slack (tlits vars a.trail (q + 1)) pc = VeriPB.slack (tlits vars a.trail q) pc -
      (((stored lits coeffs r).filter (·.2 == a.trail[q]! ^^^ 1)).map (·.1)).sum := by
  have htq : a.trail[q] < 2 * vars.size := ha.trail_lt _ (Array.getElem_mem hq)
  have hm : dec vars a.trail[q] ∉ tlits vars a.trail q :=
    (dec_mem_tlits hv ha.trail_lt htq q).not.2 fun hm => var_notin ha hq hm rfl
  rw [tlits_succ hq, slack_append_singleton hm]
  congr 2
  rw [getElem!_pos a.trail q hq, ← dec_xor]
  exact sum_lit hrep hcl hv (xor_one_lt.2 htq)

private theorem perm_swap_map (g : ℕ → ℕ) {n x y : ℕ} (hx : x < n) (hy : y < n) :
    ((List.range n).map fun k => g (if k = x then y else if k = y then x else k)).Perm
      ((List.range n).map g) := by
  have hτ : ((List.range n).map fun k => if k = x then y else if k = y then x else k).Perm
      (List.range n) := by
    rw [List.perm_ext_iff_of_nodup
      (List.pairwise_map.2 (List.Pairwise.imp (fun {a b} h => by grind) List.nodup_range))
      List.nodup_range]
    intro a
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨_, _, h⟩ => by grind, fun ha => ⟨if a = x then y else if a = y then x else a,
      by grind, by grind⟩⟩
  simpa [List.map_map, Function.comp_def] using hτ.map g

/-- A swap inside `[p, p + n)` permutes the slice `seg lits p n`. -/
theorem seg_swap {lits : Array ℕ} {p n x y : ℕ} (hx : x < n) (hy : y < n)
    (hr : p + n ≤ lits.size) :
    (seg (lits.swapIfInBounds (p + x) (p + y)) p n).Perm (seg lits p n) := by
  have : seg (lits.swapIfInBounds (p + x) (p + y)) p n =
      (List.range n).map fun k =>
        (fun k => lits[p + k]!) (if k = x then y else if k = y then x else k) :=
    List.map_congr_left fun k hk => by
      simp only [List.mem_range] at hk
      rw [getElem!_swapIfInBounds]
      split_ifs <;> grind
  rw [this]
  exact perm_swap_map (fun k => lits[p + k]!) hx hy

/-- A swap inside the range of a record permutes its codes. -/
private theorem scodes_swap {lits : Array ℕ} {r : CRec} {x y : ℕ} (hx : x < r.size)
    (hy : y < r.size) (hr : r.start + r.size ≤ lits.size) :
    (scodes (lits.swapIfInBounds (r.start + x) (r.start + y)) r).Perm (scodes lits r) :=
  seg_swap hx hy hr

theorem stored_congr {lits lits' coeffs coeffs' : Array ℕ} {r : CRec}
    (hk : ∀ k, r.start ≤ k → k < r.start + r.size →
      lits'[k]! = lits[k]! ∧ coeffs'[k]! = coeffs[k]!) :
    stored lits' coeffs' r = stored lits coeffs r ∧ scodes lits' r = scodes lits r := by
  have hst : stored lits' coeffs' r = stored lits coeffs r :=
    List.map_congr_left fun k hk' => by
      have := hk (r.start + k) (by omega) (by simpa using hk')
      rw [this.1, this.2]
  refine ⟨hst, ?_⟩
  rw [scodes_eq_map_stored lits' coeffs' r, scodes_eq_map_stored lits coeffs r, hst]

theorem rep_congr {vars lits lits' coeffs coeffs' : Array ℕ} {r : CRec} {pc : PBConstr}
    (hr : Rep vars lits coeffs r pc) (h1 : stored lits' coeffs' r = stored lits coeffs r)
    (h2 : scodes lits' r = scodes lits r) : Rep vars lits' coeffs' r pc where
  degree := hr.degree
  lt := h2 ▸ hr.lt
  codes := h2 ▸ hr.codes
  terms := h1 ▸ hr.terms
  clause := hr.clause

/-- Ranges of later records start after the end of earlier ones. -/
theorem range_le {cons : Array CRec} {cpos : Array ℕ} {n : ℕ}
    (hlay : ∀ c, 1 ≤ c → c < cons.size → cons[c]!.start = cpos[c]! ∧
      cons[c]!.start + cons[c]!.size = if c + 1 < cons.size then cpos[c + 1]! else n)
    {c : ℕ} (h1 : 1 ≤ c) : ∀ c', c < c' → c' < cons.size →
      cons[c]!.start + cons[c]!.size ≤ cons[c']!.start := by
  intro c' hlt hc'
  induction c' with
  | zero => omega
  | succ m ih =>
    have hm := (hlay m (by omega) (by omega)).2
    have hm1 := (hlay (m + 1) (by omega) hc').1
    by_cases h : c < m
    · have := ih h (by omega)
      grind
    · obtain rfl : c = m := by omega
      grind

/-- Every record ends within the term arrays. -/
theorem range_end {cons : Array CRec} {cpos : Array ℕ} {n : ℕ}
    (hlay : ∀ c, 1 ≤ c → c < cons.size → cons[c]!.start = cpos[c]! ∧
      cons[c]!.start + cons[c]!.size = if c + 1 < cons.size then cpos[c + 1]! else n) :
    ∀ (d c : ℕ), cons.size - c = d → 1 ≤ c → c < cons.size →
      cons[c]!.start + cons[c]!.size ≤ n := fun _ c _ h1 hc => by
  have hlast := (hlay (cons.size - 1) (by omega) (by omega)).2
  by_cases h : c < cons.size - 1
  · have := range_le hlay h1 (cons.size - 1) h (by omega)
    grind
  · obtain rfl : c = cons.size - 1 := by omega
    grind

/-- On a well-formed assignment, the full trail falsifies a code's term exactly when the code is
false. -/
private theorem falsified_iff {vars : Array ℕ} {a : Asg} (hv : vars.toList.Nodup)
    (ha : AsgOk vars.size a) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (x : ℕ) :
    falsified (tlits vars a.trail a.trail.size) (x, dec vars ℓ) = decide (a.value.get! ℓ = 2) := by
  rw [falsified_dec hv ha.trail_lt hℓ, ha.value_eq ℓ hℓ, List.take_of_length_le (by simp)]
  by_cases h1 : ℓ ∈ a.trail
  · simp [h1, show ℓ ^^^ 1 ∉ a.trail.toList from fun h2 => not_both ha h1 (Array.mem_def.2 h2)]
  · by_cases h2 : ℓ ^^^ 1 ∈ a.trail <;> simp [h1, h2]

/-- The unfalsified terms of a represented constraint are those of its non-false codes. -/
private theorem filter_perm_value {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc) :
    (((posTerms pc).filter fun t => !falsified (tlits vars a.trail a.trail.size) t).map (·.2)).Perm
      (((scodes lits r).filter fun ℓ => a.value.get! ℓ != 2).map (dec vars)) := by
  have h2 : (scodes lits r).filter (fun ℓ => a.value.get! ℓ != 2) =
      (scodes lits r).filter fun ℓ =>
        !(tlits vars a.trail a.trail.size).contains
          (Std.Internal.Sat.Literal.negate (dec vars ℓ)) :=
    List.filter_congr fun ℓ hℓ => by
      change (a.value.get! ℓ != 2) = !falsified (tlits vars a.trail a.trail.size) (0, dec vars ℓ)
      rw [falsified_iff hv ha (hrep.lt ℓ hℓ) 0]
      rfl
  rw [h2]
  simpa only [List.filter_map, Function.comp_def, falsified] using hrep.codes.symm.filter
    fun L => !(tlits vars a.trail a.trail.size).contains (Std.Internal.Sat.Literal.negate L)

/-- A constraint with one non-false code, unassigned, forces it. -/
theorem slack_one {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc)
    {o : ℕ} (hf : (scodes lits r).filter (fun ℓ => a.value.get! ℓ != 2) = [o])
    (hd : 0 < pc.degree) :
    ∃ x, (x, dec vars o) ∈ pc.terms ∧ VeriPB.slack (tlits vars a.trail a.trail.size) pc < x := by
  have hp := filter_perm_value hv ha hrep
  rw [hf, List.map_singleton, List.perm_singleton, List.map_eq_singleton_iff] at hp
  obtain ⟨t, ht, hto⟩ := hp
  refine ⟨t.1,
    hto ▸ List.mem_of_mem_filter (List.mem_of_mem_filter (ht ▸ List.mem_singleton_self t)), ?_⟩
  rw [slack_posTerms, ht]
  simp [coeffSum]
  omega

/-- A constraint with no non-false code has a negative slack. -/
theorem slack_none {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc)
    (hf : (scodes lits r).filter (fun ℓ => a.value.get! ℓ != 2) = [])
    (hd : 0 < pc.degree) : VeriPB.slack (tlits vars a.trail a.trail.size) pc < 0 := by
  have hp := filter_perm_value hv ha hrep
  rw [hf, List.map_nil, List.perm_nil, List.map_eq_nil_iff] at hp
  rw [slack_posTerms, hp]
  simp [coeffSum]
  omega

/-- The codes of a record that are true for `P`, when only its first one can be. -/
theorem scodes_filter {lits : Array ℕ} {r : CRec} {P : ℕ → Bool} (h1 : 1 ≤ r.size)
    (hrest : ∀ k, 1 ≤ k → k < r.size → P lits[r.start + k]! = false) :
    (scodes lits r).filter P = if P lits[r.start]! then [lits[r.start]!] else [] := by
  obtain ⟨m, hm⟩ : ∃ m, r.size = m + 1 := ⟨r.size - 1, by omega⟩
  have hnil : ((List.range m).map fun k => lits[r.start + (k + 1)]!).filter P = [] :=
    List.filter_eq_nil_iff.2 fun _ hℓ => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hℓ
      simp only [List.mem_range] at hk
      simpa using hrest (k + 1) (by omega) (by omega)
  simp only [scodes, seg, hm, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.add_zero, List.filter_cons, hnil]

/-- Effect of permuting the literal slice of a live clause `c0` from `lits` to `L`: every live
representation holds, non-clause stored terms are unchanged, and every other live clause keeps its
watched literals. -/
structure LitsPerm (s : EState) (G : ℕ → Option PBConstr) (c0 : ℕ)
    (lits L : Array ℕ) : Prop where
  rep : ∀ c pc, G c = some pc → Rep s.vars L s.coeffs s.cons[c]! pc
  stored_nonclause : ∀ c pc, G c = some pc → s.cons[c]!.clause = false →
    stored L s.coeffs s.cons[c]! = stored lits s.coeffs s.cons[c]!
  watches_other : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → c ≠ c0 →
    L[s.cons[c]!.start]! = lits[s.cons[c]!.start]! ∧
      L[s.cons[c]!.start + 1]! = lits[s.cons[c]!.start + 1]!

theorem LitsPerm.refl {s : EState} {G : ℕ → Option PBConstr} {c0 : ℕ} {lits : Array ℕ}
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc) :
    LitsPerm s G c0 lits lits :=
  ⟨hrep, fun _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- Permuting the literal slice of a live clause `c0` keeps every live representation and leaves
every other live record untouched. -/
theorem lits_perm_live {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits L : Array ℕ} (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    {c0 : ℕ} {pc0 : PBConstr} (hG0 : G c0 = some pc0) (hcl0 : s.cons[c0]!.clause = true)
    (hperm : (scodes L s.cons[c0]!).Perm (scodes lits s.cons[c0]!))
    (hout : ∀ q, q < s.cons[c0]!.start ∨ s.cons[c0]!.start + s.cons[c0]!.size ≤ q →
      L[q]! = lits[q]!) : LitsPerm s G c0 lits L := by
  obtain ⟨h01, h0lt⟩ := h.live_pos hG0
  have hpos : ∀ c pc, G c = some pc → c ≠ c0 → ∀ q, s.cons[c]!.start ≤ q →
      q < s.cons[c]!.start + s.cons[c]!.size → L[q]! = lits[q]! := fun c pc hc hne q hq1 hq2 => by
    obtain ⟨h1, hlt⟩ := h.live_pos hc
    refine hout q ?_
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact Or.inl (lt_of_lt_of_le hq2 (range_le h.layout h1 c0 h' h0lt))
    · exact Or.inr (le_trans (range_le h.layout h01 c h' hlt) hq1)
  have hsto := fun c pc hc hne => stored_congr (lits' := L) (coeffs' := s.coeffs)
    (r := s.cons[c]!) fun k h1 h2 => ⟨hpos c pc hc hne k h1 h2, rfl⟩
  refine ⟨fun c pc hc => ?_, fun c pc hc hcl =>
      (hsto c pc hc fun h' => by simp [h', hcl0] at hcl).1,
    fun c pc hc hcl hne => ?_⟩
  · by_cases hne : c = c0
    · subst hne
      cases hG0.symm.trans hc
      have hr := hrep c pc0 hG0
      exact ⟨hr.degree, fun ℓ hℓ => hr.lt ℓ (hperm.subset hℓ),
        (hperm.map _).trans hr.codes, fun h' => absurd hcl0 (by simp [h']), hr.clause⟩
    · exact rep_congr (hrep c pc hc) (hsto c pc hc hne).1 (hsto c pc hc hne).2
  · obtain ⟨-, h2, -⟩ := (hrep c pc hc).clause hcl
    exact ⟨hpos c pc hc hne _ le_rfl (by omega), hpos c pc hc hne _ (by omega) (by omega)⟩

/-- A swap inside the range of a live clause keeps every live representation and touches no
other live record. -/
theorem swap_live {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits : Array ℕ} (hls : lits.size = s.lits.size)
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    {c0 : ℕ} {pc0 : PBConstr} (hG0 : G c0 = some pc0) (hcl0 : s.cons[c0]!.clause = true)
    {x y : ℕ} (hx1 : s.cons[c0]!.start ≤ x) (hx2 : x < s.cons[c0]!.start + s.cons[c0]!.size)
    (hy1 : s.cons[c0]!.start ≤ y) (hy2 : y < s.cons[c0]!.start + s.cons[c0]!.size) :
    LitsPerm s G c0 lits (lits.swapIfInBounds x y) := by
  obtain ⟨h01, h0lt⟩ := h.live_pos hG0
  have hend0 := range_end h.layout _ c0 rfl h01 h0lt
  refine lits_perm_live h hrep hG0 hcl0 ?_ fun q hq => by grind
  have := scodes_swap (lits := lits) (r := s.cons[c0]!) (x := x - s.cons[c0]!.start)
    (y := y - s.cons[c0]!.start) (by omega) (by omega) (by omega)
  rwa [Nat.add_sub_cancel' hx1, Nat.add_sub_cancel' hy1] at this

/-- Pushing `c0` onto watch list `g` increases the count of `c` at `ℓ` by `1` iff
`ℓ = g`, `g < watches.size`, and `c0 = c`. -/
theorem count_modify_push (watches : Array (Array ℕ)) (g c0 c ℓ : ℕ) :
    (watches.modify g (·.push c0))[ℓ]!.count c =
      watches[ℓ]!.count c + (if ℓ = g ∧ g < watches.size ∧ c0 = c then 1 else 0) := by
  rw [getElem!_modify]
  by_cases h1 : g = ℓ ∧ g < watches.size
  · rcases h1 with ⟨rfl, hlt⟩
    by_cases h2 : c0 = c <;> simp [hlt, h2]
  · simp [h1, show ¬ (ℓ = g ∧ g < watches.size ∧ c0 = c) by grind]

/-- Pushing `c0` on the watch lists of two literals adds, for `c0`, the occurrences of the
literal among the two. -/
private theorem count_modify₂ (watches : Array (Array ℕ)) {w0 w1 : ℕ} (c0 c ℓ : ℕ)
    (h0 : w0 < watches.size) (h1 : w1 < watches.size) :
    ((watches.modify w0 (·.push c0)).modify w1 (·.push c0))[ℓ]!.count c =
      watches[ℓ]!.count c + if c = c0 then [w0, w1].count ℓ else 0 := by
  simp only [count_modify_push, Array.size_modify, List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- The postcondition shared by `propLoop`, `propagate`, `checkFresh`, and `propagateFresh`. -/
structure PropOut (s : EState) (G : ℕ → Option PBConstr) (r : EState × Option ℕ) :
    Prop where
  frame : ∃ lits watches occ slack asg qhead,
    r.1 = { s with lits, watches, occ, slack, asg, qhead }
  core : InvCore r.1 G
  slack : SlackOk r.1 G
  ext : AsgExt s.asg r.1.asg
  chain : ChainFrom s.vars G s.asg.trail.size r.1.asg
  occ : OccFiltered s.alive s.occ r.1.occ
  confl : ConflOk s.vars G r.1.asg.trail r.2

theorem PropOut.refl {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) : PropOut s G (s, none) :=
  ⟨⟨_, _, _, _, _, _, rfl⟩, h, hs, AsgExt.refl _, ChainFrom.of_size _ _ _,
    OccFiltered.refl _ _, ConflOk.none⟩

theorem PropOut.trans {s s₁ s₂ : EState} {G : ℕ → Option PBConstr} {cf₁ cf₂ : Option ℕ}
    (h1 : PropOut s G (s₁, cf₁)) (h2 : PropOut s₁ G (s₂, cf₂)) : PropOut s G (s₂, cf₂) := by
  obtain ⟨⟨_, _, _, _, _, _, e1⟩, -, -, hx1, hc1, ho1, -⟩ := h1
  obtain ⟨⟨_, _, _, _, _, _, e2⟩, hI2, hS2, hx2, hc2, ho2, hk2⟩ := h2
  dsimp only at e1 e2
  exact ⟨⟨_, _, _, _, _, _, by rw [e2, e1]⟩, hI2, hS2, hx1.trans hx2,
    hc1.ext hx2 ((show s₁.vars = s.vars by rw [e1]) ▸ hc2),
    ho1.trans ((show s₁.alive = s.alive by rw [e1]) ▸ ho2),
    (show s₁.vars = s.vars by rw [e1]) ▸ hk2⟩

theorem PropOut.static_eq {s : EState} {G : ℕ → Option PBConstr} {r : EState × Option ℕ}
    (h : PropOut s G r) :
    r.1.vars = s.vars ∧ r.1.cons = s.cons ∧ r.1.alive = s.alive ∧ r.1.roots = s.roots ∧
      r.1.rootReason = s.rootReason ∧ r.1.rootLen = s.rootLen ∧
      r.1.rootConflict = s.rootConflict := by
  obtain ⟨_, _, _, _, _, _, e⟩ := h.frame
  simp [e]

/-- Extending the trail keeps the structural invariant and the slack counters. -/
theorem InvCore.asg_ext {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) {a : Asg} (ha : AsgOk s.vars.size a) (he : AsgExt s.asg a) :
    InvCore { s with asg := a } G ∧ SlackOk { s with asg := a } G :=
  ⟨{ h with asg := ha, qhead_le := le_trans h.qhead_le he.size_le },
    fun c pc hc hr =>
      (hs c pc hc hr).trans (congrArg (VeriPB.slack · pc) (ext_tlits he h.qhead_le).symm)⟩

/-- Watching a new clause `i` by its first two literals keeps the invariant. -/
theorem InvCore.watch_new {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (h : InvCore s G) (hG : G i = some pc) (hcl : s.cons[i]!.clause = true)
    (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!) :
    InvCore { s with
      watches := (s.watches.modify s.lits[s.cons[i]!.start]! (·.push i)).modify
        s.lits[s.cons[i]!.start + 1]! (·.push i) } G := by
  have hrep := h.rep i pc hG
  have hsz := (hrep.clause hcl).2.1
  have h0 : s.lits[s.cons[i]!.start]! < s.watches.size :=
    h.watches_size.symm ▸ hrep.lt _ (by simpa using mem_seg (t := 0) (by omega))
  have h1 : s.lits[s.cons[i]!.start + 1]! < s.watches.size :=
    h.watches_size.symm ▸ hrep.lt _ (mem_seg (by omega))
  exact { h with
    watches_size := by simp [h.watches_size]
    watch_name := fun ℓ c hc => by
      by_cases hci : c = i
      · subst hci
        exact ⟨(h.live_pos hG).2, hcl⟩
      · exact h.watch_name ℓ c (by grind)
    watch_count := fun c pc' hc hcl' ℓ => by
      dsimp only
      rw [count_modify₂ s.watches i c ℓ h0 h1]
      by_cases hci : c = i
      · subst hci
        simp [Array.count_eq_zero_of_not_mem (hw ℓ)]
      · simpa [hci] using h.watch_count c pc' hc hcl' ℓ }

/-- One step of `markRootReasons`. -/
private def mark (b : EState) (a : ℕ) : EState :=
  { b with rootReason := b.rootReason.set! b.asg.reason[b.asg.trail[a]! / 2]! 1 }

theorem markRootReasons_spec (s : EState) (n : ℕ) :
    (∃ rr, s.markRootReasons n = { s with rootReason := rr }) ∧
    (s.markRootReasons n).rootReason.size = s.rootReason.size ∧
    (∀ j, s.rootReason.get! j ≠ 0 → (s.markRootReasons n).rootReason.get! j ≠ 0) ∧
    ∀ k (hk : k < s.asg.trail.size), n ≤ k →
      s.asg.reason[s.asg.trail[k] / 2]! < s.rootReason.size →
      (s.markRootReasons n).rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0 := by
  have key : ∀ (L : List ℕ) (t : EState), t.asg = s.asg →
      ∃ rr, L.foldl mark t = { t with rootReason := rr } ∧ rr.size = t.rootReason.size ∧
        (∀ j, t.rootReason.get! j ≠ 0 → rr.get! j ≠ 0) ∧
        ∀ i ∈ L, s.asg.reason[s.asg.trail[i]! / 2]! < t.rootReason.size →
          rr.get! s.asg.reason[s.asg.trail[i]! / 2]! ≠ 0 := by
    intro L t ht
    induction L generalizing t with
    | nil => exact ⟨t.rootReason, rfl, rfl, fun _ h => h, by simp⟩
    | cons i L ih =>
      obtain ⟨rr, h1, h2, h3, h4⟩ := ih (mark t i) ht
      simp only [mark] at h1 h2 h3 h4
      refine ⟨rr, by simpa [mark] using h1, by rw [h2, ByteArray.size_set!],
        fun j hj => h3 j (by grind), fun i' hi' hlt => ?_⟩
      rcases List.mem_cons.1 hi' with rfl | hi'
      · exact h3 _ (by simp [ht, hlt])
      · exact h4 i' hi' ((ByteArray.size_set! _ _ _).symm ▸ hlt)
  obtain ⟨rr, h1, h2, h3, h4⟩ := key (List.range' n [n:s.asg.trail.size].size) s rfl
  have hm : s.markRootReasons n = { s with rootReason := rr } := by
    unfold EState.markRootReasons
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    exact h1
  rw [hm]
  refine ⟨⟨rr, rfl⟩, h2, h3, fun k hk hnk hlt => ?_⟩
  simpa [getElem!_pos s.asg.trail k hk] using
    h4 k (by grind [Std.Legacy.Range.size]) ((getElem!_pos s.asg.trail k hk).symm ▸ hlt)

/-- Marking the reasons of the trail entries from `n` on as root reasons, those before `n` being
marked already, and recording the root level and a real conflict gives the invariant. -/
theorem Inv.of_mark {s : EState} {G : ℕ → Option PBConstr} {n : ℕ} (h : InvCore s G)
    (hs : SlackOk s G) (hch : ChainFrom s.vars G 0 s.asg)
    (hrr : ∀ k (hk : k < s.asg.trail.size), k < n →
      s.rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0)
    {rc : Option ℕ} (hrc : ∀ k, rc = some k → ∃ pc, G k = some pc ∧
      VeriPB.slack (tlits s.vars s.asg.trail s.asg.trail.size) pc < 0) (d : Bool) :
    Inv { s.markRootReasons n with
      rootLen := (s.markRootReasons n).asg.trail.size, rootConflict := rc, dirty := d } G := by
  obtain ⟨⟨rr, hm⟩, hsize, hmono, hmark⟩ := markRootReasons_spec s n
  rw [hm] at hsize hmono hmark ⊢
  refine { h with
    rr_size := hsize ▸ h.rr_size, slack := hs, rootLen := fun _ => rfl, chain := fun _ => hch,
    conflict := fun _ => hrc, rr := fun _ k hk => ?_ }
  by_cases hkn : k < n
  · exact hmono _ (hrr k hk hkn)
  · obtain ⟨pc, hpc, -⟩ := hch k hk (Nat.zero_le _)
    exact hmark k hk (by omega) (lt_of_lt_of_le (h.live_pos hpc).2 h.rr_size)

end Cslib.Logic.PL.VeriPB.Elab.Sound

end
