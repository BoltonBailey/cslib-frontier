/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Control.Monad.IsMonadHom

/-!
# Polymorphic bottom-up bulk loading for multi-way search trees

Tree-independent group-size arithmetic and bottom-up level packing/building rounds shared between
`Cslib.DataStructure.BTree` and `Cslib.DataStructure.BPlusTree`.

A level consists of a first tree `first : T` followed by a list `rest : List E` of branch entries
with child projection `child : E → T`, child update `withChild : E → T → E`, and node constructor
`mkNode : T → List E → T`. Each round cuts `rest` into groups of `t - 1` to `2 * t - 1` entries
separated by single promoted entries whose children become the first children of the following
nodes (`groupSizes`, `packLevelM`, `buildLevelM`). Operations are parameterized by an arbitrary
monad `m` with a per-node `visit : m Unit` action; `packLevel` and `buildLevel` are their `Id`
instantiations.

## Main definitions

* `Cslib.DataStructure.MultiWay.groupSizes`: cut sizes for one bottom-up round.
* `Cslib.DataStructure.MultiWay.IsGrouping`: inductive shape predicate for valid round cuts.
* `Cslib.DataStructure.MultiWay.packLevelM`, `Cslib.DataStructure.MultiWay.buildLevelM`,
  `Cslib.DataStructure.MultiWay.packLevel`, `Cslib.DataStructure.MultiWay.buildLevel`:
  monadic and pure level packing and bulk-loading rounds.

## Main results

* `Cslib.DataStructure.MultiWay.isGrouping_groupSizes`,
  `Cslib.DataStructure.MultiWay.IsGrouping.two_mul_length_lt`: `groupSizes` produces a valid
  grouping that shrinks the branch count by more than half when `2 ≤ t`.
* `Cslib.IsMonadHom.map_packLevelM`, `Cslib.IsMonadHom.map_buildLevelM`: monad morphisms commute
  with level packing and bulk-loading rounds.
* `Cslib.DataStructure.MultiWay.toList_packLevel`, `Cslib.DataStructure.MultiWay.toList_buildLevel`:
  entry-order preservation across packing and bulk-loading rounds.
* `Cslib.DataStructure.MultiWay.packLevel_of_isGrouping`,
  `Cslib.DataStructure.MultiWay.buildLevel_invariant`: indexed level-invariant preservation and
  root-invariant derivation across rounds.
* `Cslib.DataStructure.MultiWay.exists_packLevel_fst`,
  `Cslib.DataStructure.MultiWay.buildLevel_ind`: first-child shape and round-by-round induction.
-/

public section

universe w

namespace Cslib.DataStructure.MultiWay

/-! ### Group sizes -/

/-- The sizes of all groups but the last when `r` branch entries of a level are cut into groups of
`t - 1` to `2 * t - 1` entries with one entry between groups, with recursion bounded by `fuel`.
A group has `2 * t - 1` entries unless that would leave fewer than `t - 1`, then `t - 1`. -/
@[expose] def groupSizes (t : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, r =>
    if r ≤ 2 * t - 1 then []
    else
      let s := if r < 3 * t - 1 then t - 1 else 2 * t - 1
      s :: groupSizes t fuel (r - s - 1)

/-- Out of fuel, no group is cut. -/
@[simp] theorem groupSizes_zero (t r : ℕ) : groupSizes t 0 r = [] := rfl

/-- At most `2 * t - 1` entries form the last group, and no group is cut. -/
@[simp] theorem groupSizes_of_le {t fuel r : ℕ} (h : r ≤ 2 * t - 1) :
    groupSizes t fuel r = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [groupSizes, h, ↓reduceIte]

/-- More than `2 * t - 1` entries: cut a group of `t - 1` when one of `2 * t - 1` would leave
fewer than `t - 1` entries, and otherwise one of `2 * t - 1`. -/
theorem groupSizes_succ_of_lt {t fuel r : ℕ} (h : 2 * t - 1 < r) :
    groupSizes t (fuel + 1) r =
      (if r < 3 * t - 1 then t - 1 else 2 * t - 1) ::
        groupSizes t fuel (r - (if r < 3 * t - 1 then t - 1 else 2 * t - 1) - 1) := by
  simp only [groupSizes, Nat.not_le.2 h, ↓reduceIte]

/-- `IsGrouping t r ss`: `r` branch entries of a level are cut into groups of `t - 1` to
`2 * t - 1` entries with one entry between consecutive groups, the groups but the last having
the sizes `ss`. -/
inductive IsGrouping (t : ℕ) : ℕ → List ℕ → Prop
  /-- The last group, of `t - 1` to `2 * t - 1` entries. -/
  | last {r : ℕ} : t - 1 ≤ r → r ≤ 2 * t - 1 → IsGrouping t r []
  /-- A group of `s` entries, the entry after it, and a grouping of the remaining `r`. -/
  | cut {s r : ℕ} {ss : List ℕ} : t - 1 ≤ s → s ≤ 2 * t - 1 → IsGrouping t r ss →
      IsGrouping t (s + 1 + r) (s :: ss)

/-- `groupSizes` cuts `r` entries, at least `t - 1` of them, into a grouping, given fuel at
least `r`. -/
theorem isGrouping_groupSizes {t fuel r : ℕ} (hr : t - 1 ≤ r) (hf : r ≤ fuel) :
    IsGrouping t r (groupSizes t fuel r) := by
  induction fuel generalizing r with
  | zero => exact groupSizes_zero t r ▸ .last hr (by omega)
  | succ fuel ih =>
    rcases Nat.lt_or_ge (2 * t - 1) r with h | h
    · rw [groupSizes_succ_of_lt h]
      set s := if r < 3 * t - 1 then t - 1 else 2 * t - 1
      have hs : t - 1 ≤ s ∧ s ≤ 2 * t - 1 ∧ t - 1 ≤ r - s - 1 ∧
          r - s - 1 ≤ fuel ∧ s + 1 + (r - s - 1) = r := by
        dsimp only [s]
        split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      have hcut := IsGrouping.cut hs.1 hs.2.1 (ih hs.2.2.1 hs.2.2.2.1)
      rwa [hs.2.2.2.2] at hcut
    · exact groupSizes_of_le h ▸ .last hr h

/-- At minimum degree at least `2`, a grouping has fewer than half as many sizes as entries: every
group but the last takes at least one entry and the one after it, and the last at least one. -/
theorem IsGrouping.two_mul_length_lt {t r : ℕ} {ss : List ℕ} (ht : 2 ≤ t)
    (hg : IsGrouping t r ss) : 2 * ss.length < r := by
  induction hg with
  | last hr _ => simp only [List.length_nil]; omega
  | cut _ _ _ ih => simp only [List.length_cons]; omega

/-! ### Polymorphic multi-way bulk loading -/

section Polymorphic

variable {T E : Type} {m : Type → Type w} [Monad m]

/-- Polymorphic cutting of a multi-way tree level by a list of group sizes: each group of `s`
entries becomes a node via `mkNode`, while the entry after it moves up with the node built over
the remaining level via `withChild`. `visit` fires once per node built. -/
@[expose] def packLevelM (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (visit : m Unit) (first : T) (rest : List E) : List ℕ → m (T × List E)
  | [] => do visit; pure (mkNode first rest, [])
  | s :: ss =>
    match rest.drop s with
    | [] => do visit; pure (mkNode first rest, [])
    | e :: rest' => do
      visit
      let p ← packLevelM mkNode child withChild visit (child e) rest' ss
      pure (mkNode first (rest.take s), withChild e p.1 :: p.2)

/-- Polymorphic rounds of bottom-up bulk loading at minimum degree `t`, bounded by `fuel`. -/
@[expose] def buildLevelM (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (t : ℕ) (visit : m Unit) : ℕ → T → List E → m T
  | _, first, [] => pure first
  | fuel, first, e :: es =>
    if (e :: es).length ≤ 2 * t - 1 then do visit; pure (mkNode first (e :: es))
    else
      match fuel with
      | 0 => do visit; pure (mkNode first (e :: es))
      | fuel + 1 => do
        let p ← packLevelM mkNode child withChild visit first (e :: es)
          (groupSizes t (e :: es).length (e :: es).length)
        buildLevelM mkNode child withChild t visit fuel p.1 p.2

end Polymorphic

section Transfer

open Cslib (IsMonadHom)

variable {T E : Type} {m n : Type → Type*} [Monad m] [Monad n]
  {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with polymorphic level packing. -/
theorem _root_.Cslib.IsMonadHom.map_packLevelM (hf : IsMonadHom m n f)
    (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (visit : m Unit) (first : T) (rest : List E) (ss : List ℕ) :
    f (MultiWay.packLevelM mkNode child withChild visit first rest ss) =
      MultiWay.packLevelM mkNode child withChild (f visit) first rest ss := by
  induction ss generalizing first rest with
  | nil => simp only [MultiWay.packLevelM, hf.map_bind, hf.map_pure]
  | cons s ss ih =>
    unfold MultiWay.packLevelM
    cases rest.drop s <;> simp only [hf.map_bind, hf.map_pure, ih]

/-- A monad morphism commutes with polymorphic bulk-loading rounds. -/
theorem _root_.Cslib.IsMonadHom.map_buildLevelM (hf : IsMonadHom m n f)
    (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : T) (rest : List E) :
    f (MultiWay.buildLevelM mkNode child withChild t visit fuel first rest) =
      MultiWay.buildLevelM mkNode child withChild t (f visit) fuel first rest := by
  induction fuel generalizing first rest with
  | zero =>
    rcases rest with _ | ⟨e, es⟩ <;> simp only [MultiWay.buildLevelM, hf.map_pure]
    split_ifs <;> simp only [hf.map_bind, hf.map_pure]
  | succ fuel ih =>
    rcases rest with _ | ⟨e, es⟩ <;> simp only [MultiWay.buildLevelM, hf.map_pure]
    split_ifs <;> simp only [hf.map_bind, hf.map_pure, hf.map_packLevelM, ih]

end Transfer

section Pure

variable {T E : Type} {mkNode : T → List E → T} {child : E → T} {withChild : E → T → E}

/-- Pure polymorphic level packing. -/
@[expose] def packLevel (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (first : T) (rest : List E) (ss : List ℕ) : T × List E :=
  Id.run (packLevelM mkNode child withChild (pure ()) first rest ss)

/-- Pure polymorphic bulk-loading rounds. -/
@[expose] def buildLevel (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (t fuel : ℕ) (first : T) (rest : List E) : T :=
  Id.run (buildLevelM mkNode child withChild t (pure ()) fuel first rest)

/-- With no sizes left, `packLevel` builds a single node over the whole level. -/
@[simp] theorem packLevel_nil (first : T) (rest : List E) :
    packLevel mkNode child withChild first rest [] = (mkNode first rest, []) := rfl

/-- Cutting at a size beyond the level leaves the whole level as one node. -/
theorem packLevel_cons_of_drop_eq_nil {first : T} {rest : List E} {s : ℕ} (ss : List ℕ)
    (h : rest.drop s = []) :
    packLevel mkNode child withChild first rest (s :: ss) = (mkNode first rest, []) := by
  simp only [packLevel, packLevelM, h]; rfl

/-- A group of `s` entries becomes a node, and the entry after it moves up over the packed rest. -/
theorem packLevel_cons_of_drop_eq_cons {first : T} {rest : List E} {s : ℕ} {e : E}
    {rest' : List E} (ss : List ℕ) (h : rest.drop s = e :: rest') :
    packLevel mkNode child withChild first rest (s :: ss) =
      (mkNode first (rest.take s),
        withChild e (packLevel mkNode child withChild (child e) rest' ss).1 ::
          (packLevel mkNode child withChild (child e) rest' ss).2) := by
  simp only [packLevel, packLevelM, h]; rfl

/-- A level with no branch entries evaluates to its first tree. -/
@[simp] theorem buildLevel_nil (t fuel : ℕ) (first : T) :
    buildLevel mkNode child withChild t fuel first [] = first := by
  cases fuel <;> rfl

/-- A nonempty level of at most `2 * t - 1` entries becomes a single root node. -/
theorem buildLevel_of_length_le {t fuel : ℕ} {first : T} {rest : List E}
    (hne : rest ≠ []) (h : rest.length ≤ 2 * t - 1) :
    buildLevel mkNode child withChild t fuel first rest = mkNode first rest := by
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases fuel <;> simp only [buildLevel, buildLevelM, h, ↓reduceIte] <;> rfl

/-- Out of fuel, a level of more than `2 * t - 1` entries becomes a single node. -/
theorem buildLevel_zero_of_lt {t : ℕ} {first : T} {rest : List E}
    (h : 2 * t - 1 < rest.length) :
    buildLevel mkNode child withChild t 0 first rest = mkNode first rest := by
  obtain ⟨e, es, rfl⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h))
  simp only [buildLevel, buildLevelM, Nat.not_le.2 h, ↓reduceIte]; rfl

/-- A level of more than `2 * t - 1` entries packs one round by `groupSizes` and recurses. -/
theorem buildLevel_succ_of_lt {t fuel : ℕ} {first : T} {rest : List E}
    (h : 2 * t - 1 < rest.length) :
    buildLevel mkNode child withChild t (fuel + 1) first rest =
      buildLevel mkNode child withChild t fuel
        (packLevel mkNode child withChild first rest
          (groupSizes t rest.length rest.length)).1
        (packLevel mkNode child withChild first rest
          (groupSizes t rest.length rest.length)).2 := by
  obtain ⟨e, es, rfl⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h))
  simp only [buildLevel, buildLevelM, Nat.not_le.2 h, ↓reduceIte]; rfl

/-- The first tree produced by `packLevel` is always a node built directly over `first`. -/
theorem exists_packLevel_fst (first : T) (rest : List E) (ss : List ℕ) :
    ∃ rs, (packLevel mkNode child withChild first rest ss).1 = mkNode first rs := by
  cases ss with
  | nil => exact ⟨rest, rfl⟩
  | cons s ss =>
    rcases h : rest.drop s with _ | ⟨_, _⟩
    · exact ⟨rest, congrArg Prod.fst (packLevel_cons_of_drop_eq_nil ss h)⟩
    · exact ⟨rest.take s, congrArg Prod.fst (packLevel_cons_of_drop_eq_cons ss h)⟩

/-- Induction principle following the rounds of `buildLevel`. -/
theorem buildLevel_ind {P : ℕ → T → List E → Prop} {Q : T → Prop} {t : ℕ}
    (hnil : ∀ fuel fst, P fuel fst [] → Q fst)
    (hroot : ∀ fuel fst rs, rs ≠ [] → (fuel = 0 ∨ rs.length ≤ 2 * t - 1) → P fuel fst rs →
      Q (mkNode fst rs))
    (hstep : ∀ fuel fst rs, 2 * t - 1 < rs.length → P (fuel + 1) fst rs →
      P fuel
        (packLevel mkNode child withChild fst rs (groupSizes t rs.length rs.length)).1
        (packLevel mkNode child withChild fst rs (groupSizes t rs.length rs.length)).2) :
    ∀ fuel first rest, P fuel first rest →
      Q (buildLevel mkNode child withChild t fuel first rest)
  | _, first, [], hp => buildLevel_nil .. ▸ hnil _ first hp
  | 0, first, e :: es, hp =>
    (show buildLevel mkNode child withChild t 0 first (e :: es) = mkNode first (e :: es) by
      simp only [buildLevel, buildLevelM]; split_ifs <;> rfl) ▸
      hroot 0 first _ (List.cons_ne_nil e es) (Or.inl rfl) hp
  | fuel + 1, first, e :: es, hp =>
    if hle : (e :: es).length ≤ 2 * t - 1 then
      buildLevel_of_length_le (List.cons_ne_nil e es) hle ▸
        hroot (fuel + 1) first _ (List.cons_ne_nil e es) (Or.inr hle) hp
    else
      buildLevel_succ_of_lt (Nat.lt_of_not_ge hle) ▸
        buildLevel_ind hnil hroot hstep fuel _ _ (hstep fuel first _ (Nat.lt_of_not_ge hle) hp)

/-- Packing a level preserves the flattened entries in order. -/
theorem toList_packLevel {γ : Type*} (toEntries : T → List γ) (entryPrefix : E → List γ)
    (hnode : ∀ fst rs, toEntries (mkNode fst rs) =
      toEntries fst ++ rs.flatMap fun e => entryPrefix e ++ toEntries (child e))
    (hchild : ∀ e c, child (withChild e c) = c)
    (hpref : ∀ e c, entryPrefix (withChild e c) = entryPrefix e)
    (first : T) (rest : List E) (ss : List ℕ) :
    toEntries (packLevel mkNode child withChild first rest ss).1 ++
        ((packLevel mkNode child withChild first rest ss).2.flatMap fun e =>
          entryPrefix e ++ toEntries (child e)) =
      toEntries first ++ rest.flatMap fun e => entryPrefix e ++ toEntries (child e) := by
  induction ss generalizing first rest with
  | nil => simp only [packLevel_nil, hnode, List.flatMap_nil, List.append_nil]
  | cons s ss ih =>
    rcases hd : rest.drop s with _ | ⟨e, rest'⟩
    · simp only [packLevel_cons_of_drop_eq_nil ss hd, hnode, List.flatMap_nil, List.append_nil]
    · rw [packLevel_cons_of_drop_eq_cons ss hd]
      conv_rhs => rw [← List.take_append_drop s rest, hd]
      simp only [hnode, hchild, hpref, List.flatMap_cons, List.flatMap_append, List.append_assoc,
        ih]

/-- Running bulk-loading rounds preserves the flattened entries of a level in order. -/
theorem toList_buildLevel {γ : Type*} (toEntries : T → List γ) (entryPrefix : E → List γ)
    (hnode : ∀ fst rs, toEntries (mkNode fst rs) =
      toEntries fst ++ rs.flatMap fun e => entryPrefix e ++ toEntries (child e))
    (hchild : ∀ e c, child (withChild e c) = c)
    (hpref : ∀ e c, entryPrefix (withChild e c) = entryPrefix e)
    (t fuel : ℕ) (first : T) (rest : List E) :
    toEntries (buildLevel mkNode child withChild t fuel first rest) =
      toEntries first ++ rest.flatMap fun e => entryPrefix e ++ toEntries (child e) :=
  buildLevel_ind (P := fun _ fst rs =>
      toEntries fst ++ rs.flatMap (fun e => entryPrefix e ++ toEntries (child e)) =
        toEntries first ++ rest.flatMap fun e => entryPrefix e ++ toEntries (child e))
    (fun _ _ hp => by simpa only [List.flatMap_nil, List.append_nil] using hp)
    (fun _ _ _ _ _ hp => (hnode _ _).trans hp)
    (fun _ _ _ _ hp => (toList_packLevel toEntries entryPrefix hnode hchild hpref ..).trans hp)
    fuel first rest rfl

/-- Packing a level whose trees satisfy an indexed invariant `P i` by a valid grouping produces a
level whose trees satisfy `P (i + 1)`, with one output branch entry per cut size. -/
theorem packLevel_of_isGrouping {P : ℕ → T → Prop} {t i r : ℕ} {ss : List ℕ}
    {first : T} {rest : List E}
    (hchild : ∀ e c, child (withChild e c) = c)
    (hnode : ∀ {fst : T} {rs : List E}, P i fst → (∀ e ∈ rs, P i (child e)) →
      t - 1 ≤ rs.length → rs.length ≤ 2 * t - 1 → P (i + 1) (mkNode fst rs))
    (hg : IsGrouping t r ss) (hr : rest.length = r)
    (hf : P i first) (hrest : ∀ e ∈ rest, P i (child e)) :
    P (i + 1) (packLevel mkNode child withChild first rest ss).1 ∧
      (∀ e ∈ (packLevel mkNode child withChild first rest ss).2, P (i + 1) (child e)) ∧
      (packLevel mkNode child withChild first rest ss).2.length = ss.length := by
  induction hg generalizing first rest with
  | last h₁ h₂ =>
    exact packLevel_nil .. ▸
      ⟨hnode hf hrest (by omega) (by omega), fun _ h => absurd h List.not_mem_nil, rfl⟩
  | @cut s r ss h₁ h₂ _ ih =>
    rcases hd : rest.drop s with _ | ⟨e, rest'⟩
    · exact absurd (List.drop_eq_nil_iff.1 hd) (by omega)
    · have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hlen
      have hmem : ∀ x ∈ e :: rest', x ∈ rest := fun _ hx => List.mem_of_mem_drop (hd ▸ hx)
      obtain ⟨hf', hr', hlen'⟩ := ih (by omega) (hrest e (hmem e List.mem_cons_self))
        fun x hx => hrest x (hmem x (List.mem_cons_of_mem _ hx))
      exact packLevel_cons_of_drop_eq_cons ss hd ▸
        ⟨hnode hf (fun x hx => hrest x (List.mem_of_mem_take hx))
          (by rw [List.length_take]; omega) (by rw [List.length_take]; omega),
          List.forall_mem_cons.2 ⟨hchild e _ ▸ hf', hr'⟩, congrArg Nat.succ hlen'⟩

/-- Bottom-up rounds starting from a level whose trees satisfy an indexed invariant `P i` establish
a root invariant `Q`, given fuel at least the level's branch count. -/
theorem buildLevel_invariant {P : ℕ → T → Prop} {Q : T → Prop} {t i fuel : ℕ}
    {first : T} {rest : List E}
    (hchild : ∀ e c, child (withChild e c) = c)
    (hnode : ∀ {i' : ℕ} {fst : T} {rs : List E}, P i' fst → (∀ e ∈ rs, P i' (child e)) →
      t - 1 ≤ rs.length → rs.length ≤ 2 * t - 1 → P (i' + 1) (mkNode fst rs))
    (hsingle : ∀ {i' : ℕ} {tr : T}, P i' tr → Q tr)
    (hroot : ∀ {i' : ℕ} {fst : T} {rs : List E}, rs ≠ [] → rs.length ≤ 2 * t - 1 →
      P i' fst → (∀ e ∈ rs, P i' (child e)) → Q (mkNode fst rs))
    (ht : 2 ≤ t) (hf : P i first) (hrest : ∀ e ∈ rest, P i (child e))
    (hfuel : rest.length ≤ fuel) :
    Q (buildLevel mkNode child withChild t fuel first rest) :=
  buildLevel_ind
    (P := fun fuel' fst rs => ∃ i', P i' fst ∧ (∀ e ∈ rs, P i' (child e)) ∧ rs.length ≤ fuel')
    (fun _ _ ⟨_, hf', _, _⟩ => hsingle hf')
    (fun _ _ _ hne hle ⟨_, hf', hr', hlen⟩ =>
      hroot hne (hle.resolve_left fun h0 => hne (List.eq_nil_of_length_eq_zero (by omega)))
        hf' hr')
    (fun _ _ rs hlt ⟨i', hf', hr', hle⟩ =>
      let hg := isGrouping_groupSizes (t := t) (fuel := rs.length) (r := rs.length)
        (by omega) le_rfl
      let ⟨hf'', hr'', hlen⟩ := packLevel_of_isGrouping hchild hnode hg rfl hf' hr'
      ⟨i' + 1, hf'', hr'', by have := hg.two_mul_length_lt ht; omega⟩)
    fuel first rest ⟨i, hf, hrest, hfuel⟩

end Pure

end Cslib.DataStructure.MultiWay
