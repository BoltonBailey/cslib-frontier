/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: derive encoded prefix/filter bounds from Mathlib's `List.Sublist.flatMap`.
-- vendored: the append identity lives in `Encodings.List` for plain encoding clients.

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
import CslibFrontier.Tactic.EncLen

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives
import Mathlib.Data.List.Flatten

/-!
# List operations with bounds of given degrees

Operations on lists encoded by `Turing.MultiTapeTM.encList`, together with unary subtraction,
minimum, integer sign tests and list replication, with explicit degree bounds
(`Turing.MultiTapeTM.ComputableInDegree`). Linear-time `cons`, `snoc` and `listAppend` are
re-exported transitively through `Complexity.Primitives`; this module builds parameterized search
(`findWith`), filtering (`filterWith`), mapping (`mapWith`) and replication (`replicate`) via
folds, along with framed-list length monotonicity bounds.

## Main definitions

* `Turing.MultiTapeTM.ComputableInDegree.findStep`,
  `Turing.MultiTapeTM.ComputableInDegree.filterStep`,
  `Turing.MultiTapeTM.ComputableInDegree.mapStep`: fold step functions for parameterized list
  search, filtering and mapping.

## Main results

* `Turing.MultiTapeTM.length_encList_take_le`, `Turing.MultiTapeTM.length_le_encList_of_mem`,
  `Turing.MultiTapeTM.length_encOption_find?_le`,
  `Turing.MultiTapeTM.ComputableInDegree.length_encList_filter_le`: framed-list length bounds for
  prefixes, elements, `List.find?` results and filtered sublists.
* `Turing.MultiTapeTM.ComputableInDegree.findWith`,
  `Turing.MultiTapeTM.ComputableInDegree.filterWith`,
  `Turing.MultiTapeTM.ComputableInDegree.mapWith`: parameterized list search, filtering and
  mapping with explicit degree bounds.
* `Turing.MultiTapeTM.ComputableInDegree.unary_sub`,
  `Turing.MultiTapeTM.ComputableInDegree.unary_min`,
  `Turing.MultiTapeTM.ComputableInDegree.int_pos`,
  `Turing.MultiTapeTM.ComputableInDegree.int_neg`,
  `Turing.MultiTapeTM.ComputableInDegree.replicate`: unary subtraction and minimum, signed-unary
  sign tests and unary-counted list replication.
-/

namespace Turing.MultiTapeTM

variable {α : Type}

/-- A prefix is no longer than the list. -/
public lemma length_encList_take_le (enc : α ↪ List Bool) (l : List α) (i : ℕ) :
    (encList enc (l.take i)).length ≤ (encList enc l).length :=
  ((List.take_sublist i l).flatMap (delimit ∘ enc)).length_le

/-- An element is no longer than the encoded list. -/
public lemma length_le_encList_of_mem (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  induction l <;> grind [encList_cons, length_delimit]

/-- The element found in a list is no longer than the encoded list. -/
public lemma length_encOption_find?_le (enc : α ↪ List Bool) (p : α → Bool) (l : List α) :
    (encSilentOption enc (l.find? p)).length ≤ (encList enc l).length + 1 := by
  rcases h : l.find? p with _ | a
  · simp
  · simpa using length_le_encList_of_mem enc (List.mem_of_find?_eq_some h)

namespace ComputableInDegree

variable {γ : Type} {encIn : γ ↪ List Bool}

/-! ### Finding and filtering -/

variable {π : Type} {encP : π ↪ List Bool} {enc : α ↪ List Bool} {dt et dP eP dL : ℕ}

/-- One step of finding the first element passing the test `t`. -/
@[expose] public def findStep (t : π × α → Bool) (p : π) (acc : Option α) (a : α) : Option α :=
  if acc.isSome then acc else if t (p, a) then some a else none

/-- Folding `findStep t p` over `l` from accumulator `acc` returns `acc` if already `some`, and
otherwise the first element of `l` passing `t (p, ·)`. -/
public lemma foldl_findStep (t : π × α → Bool) (p : π) (l : List α) (acc : Option α) :
    l.foldl (findStep t p) acc = acc.or (l.find? fun a => t (p, a)) := by
  induction l generalizing acc <;> cases acc <;> grind [findStep]

/-- The first element of `list x` passing the test `t` with the parameter `par x`, for a list of
linear size. -/
public theorem findWith {t : π × α → Bool} {par : γ → π} {list : γ → List α}
    (ht : ComputableInDegree t (encProd encP enc) encBool dt et)
    (hpar : ComputableInDegree par encIn encP dP eP)
    (hlist : ComputableInDegree list encIn (encList enc) dL 1) :
    ComputableInDegree (fun x => (list x).find? fun a => t (par x, a)) encIn
      (encSilentOption enc) (max (max dL dP) (1 + max 1 dt * max 1 eP)) 1 := by
  -- the step, as a function of `((p, acc), a)`
  have hq := fst (encProd encP (encSilentOption enc)) enc
  have hel := snd (encProd encP (encSilentOption enc)) enc
  have hisSome := (of_finite (encIn := encBool) (encMid := encBool) (fun b : Bool => !b)).comp
    ((ComputableInDegree.of_isEmpty (encIn := encSilentOption enc)
      (f := fun o : Option α => o.isNone) fun o => by cases o <;> simp).comp hq.snd')
  have h := hisSome.ite (hq.snd'.restrict _) ((ht.comp (hq.fst'.prod hel)).ite
    (((optionSome (enc₁ := enc)).comp hel).restrict _) ((const none).restrict _) |>.restrict _)
  simp only [max_self, Nat.one_mul, Nat.mul_one] at h
  have hstep : ComputableInDegree (fun q : (π × Option α) × α => findStep t q.1.1 q.1.2 q.2)
      (encProd (encProd encP (encSilentOption enc)) enc) (encSilentOption enc) (max 1 dt) 1 := by
    convert h.mono (d' := max 1 dt) (e' := 1) using 1
    funext ⟨⟨p, acc⟩, a⟩
    simp only [findStep, Function.comp_apply]
    cases acc <;> simp
  have hfold := foldlWith (encL := encList enc) (encB := encSilentOption enc) hpar hlist
    (const none) hstep (B := fun x => (encList enc (list x)).length + 1) (hlist.2.add_const 1)
    (fun x i hi => ?_)
  · convert hfold.mono (d' := max (max dL dP) (1 + max 1 dt * max 1 eP)) (e' := 1)
      (max_le (by have := le_max_right (max dL dP) (1 + max 1 dt * max 1 eP); omega)
        (le_max_of_le_right (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) 1))) using 1
    funext x
    rw [foldl_findStep]
    rfl
  · rw [foldl_findStep, Option.none_or]
    rcases h : (List.take i (list x)).find? (fun a => t (par x, a)) with _ | a
    · simp
    · have hmem := List.mem_of_find?_eq_some h
      have := length_le_encList_of_mem enc hmem
      have := length_encList_take_le enc (list x) i
      enc_len

/-- One step of keeping the elements that pass the test `t`. -/
@[expose] public def filterStep (t : π × α → Bool) (p : π) (acc : List α) (a : α) : List α :=
  if t (p, a) then acc ++ [a] else acc

/-- Folding `filterStep t p` over `l` appends all elements of `l` passing `t (p, ·)` to `acc`. -/
public lemma foldl_filterStep (t : π × α → Bool) (p : π) (l acc : List α) :
    l.foldl (filterStep t p) acc = acc ++ l.filter fun a => t (p, a) := by
  induction l generalizing acc <;> grind [filterStep]

/-- Filtering a list does not increase its framed encoding length under `encList`. -/
public lemma length_encList_filter_le (enc : α ↪ List Bool) (f : α → Bool) (l : List α) :
    (encList enc (l.filter f)).length ≤ (encList enc l).length :=
  (List.filter_sublist.flatMap (delimit ∘ enc)).length_le

/-- The elements of `list x` passing the test `t` with the parameter `par x`, for a list of linear
size. -/
public theorem filterWith {t : π × α → Bool} {par : γ → π} {list : γ → List α}
    (ht : ComputableInDegree t (encProd encP enc) encBool dt et)
    (hpar : ComputableInDegree par encIn encP dP eP)
    (hlist : ComputableInDegree list encIn (encList enc) dL 1) :
    ComputableInDegree (fun x => (list x).filter fun a => t (par x, a)) encIn
      (encList enc) (max (max dL dP) (1 + max 1 dt * max 1 eP)) 1 := by
  have hq := fst (encProd encP (encList enc)) enc
  have hel := snd (encProd encP (encList enc)) enc
  have h := (ht.comp (hq.fst'.prod hel)).ite (((snoc enc).comp (hq.snd'.prod hel)).restrict _)
    (hq.snd'.restrict _)
  simp only [max_self, Nat.one_mul, Nat.mul_one] at h
  have hstep : ComputableInDegree
      (fun q : (π × List α) × α => filterStep t q.1.1 q.1.2 q.2)
      (encProd (encProd encP (encList enc)) enc) (encList enc) (max 1 dt) 1 := by
    convert h.mono (d' := max 1 dt) (e' := 1) using 1
    funext ⟨⟨p, acc⟩, a⟩
    simp [filterStep]
  have hfold := foldlWith (encL := encList enc) (encB := encList enc) hpar hlist
    (const []) hstep (B := fun x => (encList enc (list x)).length) hlist.2
    (fun x i hi => by
      rw [foldl_filterStep, List.nil_append]
      exact (length_encList_filter_le enc _ _).trans (length_encList_take_le enc _ _))
  convert hfold.mono (d' := max (max dL dP) (1 + max 1 dt * max 1 eP)) (e' := 1)
    (max_le (by have := le_max_right (max dL dP) (1 + max 1 dt * max 1 eP); omega)
      (le_max_of_le_right (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) 1))) using 1
  funext x
  rw [foldl_filterStep, List.nil_append]

/-- One step of mapping with the parameter `p`. -/
@[expose] public def mapStep {β : Type} (f : π × α → β) (p : π) (acc : List β) (a : α) :
    List β :=
  acc ++ [f (p, a)]

/-- Folding `mapStep f p` over `l` appends `l.map (fun a => f (p, a))` to `acc`. -/
public lemma foldl_mapStep {β : Type} (f : π × α → β) (p : π) (l : List α) (acc : List β) :
    l.foldl (mapStep f p) acc = acc ++ l.map fun a => f (p, a) := by
  induction l generalizing acc <;> simp [mapStep, *]

/-- Mapping `f` with the parameter `par x` over `list x`, for a parameter and a list of linear
size. -/
public theorem mapWith {β : Type} {encB : β ↪ List Bool} {f : π × α → β} {par : γ → π}
    {list : γ → List α} {df ef : ℕ} (hf : ComputableInDegree f (encProd encP enc) encB df ef)
    (hpar : ComputableInDegree par encIn encP dP 1)
    (hlist : ComputableInDegree list encIn (encList enc) dL 1) :
    ComputableInDegree (fun x => (list x).map fun a => f (par x, a)) encIn
      (encList encB) (max (max dL dP) (1 + max 1 (max df ef) * (ef + 1))) (ef + 1) := by
  obtain ⟨c, hcd⟩ := hf.2
  -- a bound on the encoded images of the elements
  set S : γ → ℕ := fun x => 2 * (encP (par x)).length + 1 + (encList enc (list x)).length
  have hS : DegreeBounded (fun x => (encIn x).length) S 1 :=
    ((hpar.2.smul 2).add_const 1).add hlist.2
  have himg (x : γ) (a : α) (ha : a ∈ list x) : (encB (f (par x, a))).length ≤ c * (S x + 1) ^ ef :=
    (hcd _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by
      have := length_le_encList_of_mem enc ha
      simp only [length_encProd, S]
      omega) ef))
  have hq := fst (encProd encP (encList encB)) enc
  have hel := snd (encProd encP (encList encB)) enc
  have hfold := foldlWith (encL := encList enc) (encB := encList encB) hpar hlist
    (const []) (step := mapStep f) ((snoc encB).comp (hq.snd'.prod (hf.comp (hq.fst'.prod hel))))
    (B := fun x => (encList enc (list x)).length * (2 * (c * (S x + 1) ^ ef) + 1))
    (hlist.2.mul (((DegreeBounded.comp (size' := id) (v := fun n => c * (n + 1) ^ ef)
      ⟨c, fun _ => le_rfl⟩ hS).smul 2).add_const 1))
    (fun x i hi => by
      rw [foldl_mapStep, List.nil_append]
      refine (length_encList_le encB _ (b := c * (S x + 1) ^ ef) fun b hb => ?_).trans ?_
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact himg x a (List.mem_of_mem_take ha)
      · refine Nat.mul_le_mul_right _ ?_
        have := length_le_length_encList enc (list x)
        simp only [List.length_map, List.length_take]
        omega)
  simp only [max_self, Nat.one_mul, Nat.mul_one] at hfold
  convert hfold.mono (d' := max (max dL dP) (1 + max 1 (max df ef) * (ef + 1))) (e' := ef + 1)
    (max_le (by have := le_max_right (max dL dP) (1 + max 1 (max df ef) * (ef + 1)); omega)
      (le_max_of_le_right (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) 1)))
    (by omega) using 1
  funext x
  rw [foldl_mapStep, List.nil_append]

/-! ### Arithmetic on unary numbers and integers -/

/-- Truncated subtraction of unary numbers. -/
public theorem unary_sub :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 - p.2) (encProd encUnary encUnary)
      encUnary 2 1 := by
  have hrep (a b : ℕ) : (List.replicate b true).foldl (fun n _ => n - 1) a = a - b := by
    induction b generalizing a with
    | zero => rfl
    | succ b ih => rw [List.replicate_succ, List.foldl_cons, ih]; omega
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := encUnary)
    (list := fun p : ℕ × ℕ => List.replicate p.2 true) (step := fun n _ => n - 1)
    ((of_eq (f := fun n => List.replicate n true) (encIn := encUnary) (encMid := encBits)
      fun _ => rfl).comp (snd encUnary encUnary))
    (fst encUnary encUnary) (unary_pred.comp (fst encUnary encBool))
    (B := fun p => (encProd encUnary encUnary p).length) .self (fun p i _ => by
      rw [List.take_replicate, hrep]
      simp only [encProd_apply, encUnary_apply, List.length_append, length_delimit,
        List.length_replicate]
      omega)
  convert hfold.mono (d' := 2) (e' := 1) using 1
  funext p
  rw [hrep]

/-- The minimum of unary numbers. -/
public theorem unary_min :
    ComputableInDegree (fun p : ℕ × ℕ => min p.1 p.2) (encProd encUnary encUnary)
      encUnary 2 1 := by
  convert (unary_sub.comp ((fst encUnary encUnary).prod unary_sub)).mono (d' := 2) (e' := 1)
    using 1
  funext p
  simp only [Function.comp_apply]
  omega

lemma int_head : ComputableInDegree (fun z : ℤ => ((encIntUnary z).take 1).headD false)
    encIntUnary encBool 1 1 :=
  ((headD (enc₁ := encBool) false).comp
    (ComputableInDegree.of_take_one (f := fun z : ℤ => (encIntUnary z).take 1) (encMid := encBits)
      fun _ => rfl)).mono

lemma int_tailEmpty : ComputableInDegree (fun z : ℤ => (encIntUnary z).tail.isEmpty)
    encIntUnary encBool 1 1 :=
  ((isEmpty (enc₁ := encBool)).comp
    (ComputableInDegree.of_tail (f := fun z : ℤ => (encIntUnary z).tail) (encMid := encBits)
      fun _ => rfl)).mono

/-- Whether an integer is positive. -/
public theorem int_pos :
    ComputableInDegree (fun z : ℤ => decide (0 < z)) encIntUnary encBool 1 0 := by
  convert ((of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    (fun t : Bool × Bool => !t.1 && !t.2)).comp (int_head.prod int_tailEmpty)).mono
      (d' := 1) (e' := 0) using 1
  funext z
  rcases z with (_ | n) | n <;> simp

/-- Whether an integer is negative. -/
public theorem int_neg :
    ComputableInDegree (fun z : ℤ => decide (z < 0)) encIntUnary encBool 1 1 := by
  convert int_head using 1
  funext z
  rcases z with n | n <;> simp

/-- A list of `n` copies of an element. -/
public theorem replicate (enc : α ↪ List Bool) :
    ComputableInDegree (fun p : ℕ × α => List.replicate p.1 p.2) (encProd encUnary enc)
      (encList enc) 3 2 := by
  have h (a : α) (m : List Bool) (acc : List α) :
      m.foldl (fun acc _ => acc ++ [a]) acc = acc ++ List.replicate m.length a := by
    induction m generalizing acc with
    | nil => simp
    | cons b m ih => simp [ih, List.replicate_succ]
  have hq := fst (encProd enc (encList enc)) encBool
  have hfold := foldlWith (encL := encBits) (encB := encList enc) (encP := enc)
    (par := fun p : ℕ × α => p.2) (list := fun p => List.replicate p.1 true)
    (init := fun _ => []) (step := fun a acc _ => acc ++ [a]) (snd encUnary enc)
    ((of_eq (f := fun n => List.replicate n true) (encIn := encUnary) (encMid := encBits)
      fun _ => rfl).comp (fst encUnary enc)) (const [])
    ((snoc enc).comp (hq.snd'.prod hq.fst'))
    (B := fun p => (encProd encUnary enc p).length * (2 * (encProd encUnary enc p).length + 1))
    (DegreeBounded.self.mul ((DegreeBounded.self.smul 2).add_const 1)) (fun p i hi => by
      rw [h]
      refine (length_encList_le enc _ (b := (enc p.2).length) fun b hb => by
        rw [List.eq_of_mem_replicate hb]).trans (Nat.mul_le_mul ?_ ?_)
      · enc_len [List.length_take, encProd_apply, List.nil_append]
      · simp only [length_encProd]
        omega)
  convert hfold.mono (d' := 3) (e' := 2) using 1
  funext p
  rw [h]
  simp

end ComputableInDegree

end Turing.MultiTapeTM
