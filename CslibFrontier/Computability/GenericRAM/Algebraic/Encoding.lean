/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Algebraic
public import CslibFrontier.Computability.GenericRAM.Encoding
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FixedWidth
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Value encodings for algebraic RAMs

Words, field elements and Boolean tags occupy one cell each. Products concatenate the
fields in order. Lists prefix the concatenation with the number of elements; finite vectors
of a known dimension omit this header. Sums and options use a one-word constructor tag.
-/

public section

namespace Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {α β : Type*}

/-- One natural word. -/
def encWord : ValueEncoding (model K less) ℕ :=
  .ofFixedLength (fun n => [.inl n]) 1 (fun _ => rfl) (by
    intro a b h
    simpa using h)

/-- One natural word on the exact Real RAM. -/
noncomputable abbrev encRealWord : ValueEncoding real ℕ := encWord

/-- One exact field element. -/
def encField : ValueEncoding (model K less) K :=
  .ofFixedLength (fun x => [.inr x]) 1 (fun _ => rfl) (by
    intro a b h
    simpa using h)

/-- One exact real element. -/
noncomputable abbrev encReal : ValueEncoding real ℝ := encField

/-- The word zero for false, one for true. -/
def encBool : ValueEncoding (model K less) Bool :=
  (encWord (less := less)).comap Bool.toNat (by decide)

/-- A one-word Boolean tag on the exact Real RAM. -/
noncomputable abbrev encRealBool : ValueEncoding real Bool := encBool

/-- The left code followed by the right code. -/
def encProd (a : ValueEncoding (model K less) α) (b : ValueEncoding (model K less) β) :
    ValueEncoding (model K less) (α × β) where
  encode x := a.encode x.1 ++ b.encode x.2
  append_inj {x y xs ys} h := by
    simp only [List.append_assoc] at h
    obtain ⟨hleft, h⟩ := a.append_inj h
    obtain ⟨hright, htail⟩ := b.append_inj h
    exact ⟨Prod.ext hleft hright, htail⟩

/-- The element count in one word followed by the concatenation of element codes. -/
def encList (e : ValueEncoding (model K less) α) : ValueEncoding (model K less) (List α) where
  encode l := .inl l.length :: l.flatMap e.encode
  append_inj {l l' xs ys} h := by
    change _ :: _ = _ :: _ at h
    obtain ⟨hlen, htail⟩ := List.cons.inj h
    exact ForMathlib.List.flatMap_append_inj_of_length_eq (fun _ _ _ _ => e.append_inj)
      (Sum.inl.inj hlen) htail

/-- One word tag, zero for `none` and one for `some`, followed by the payload when present. -/
def encOption (e : ValueEncoding (model K less) α) : ValueEncoding (model K less) (Option α) where
  encode
    | none => [.inl 0]
    | some a => .inl 1 :: e.encode a
  append_inj {a b xs ys} h := by
    cases a <;> cases b
    · exact ⟨rfl, (List.cons.inj h).2⟩
    · cases (List.cons.inj h).1
    · cases (List.cons.inj h).1
    · obtain ⟨rfl, htail⟩ := e.append_inj (List.cons.inj h).2
      exact ⟨rfl, htail⟩

/-- The word zero for the left arm or one for the right arm, followed by the payload. -/
def encSum (a : ValueEncoding (model K less) α) (b : ValueEncoding (model K less) β) :
    ValueEncoding (model K less) (α ⊕ β) where
  encode
    | .inl x => .inl 0 :: a.encode x
    | .inr y => .inl 1 :: b.encode y
  append_inj {x y xs ys} h := by
    cases x <;> cases y
    · obtain ⟨rfl, htail⟩ := a.append_inj (List.cons.inj h).2
      exact ⟨rfl, htail⟩
    · cases (List.cons.inj h).1
    · cases (List.cons.inj h).1
    · obtain ⟨rfl, htail⟩ := b.append_inj (List.cons.inj h).2
      exact ⟨rfl, htail⟩

/-- Concatenate the codes of exactly `d` entries in index order, with no header. -/
def encFinVec (e : ValueEncoding (model K less) α) (d : ℕ) :
    ValueEncoding (model K less) (Fin d → α) where
  encode v := (List.ofFn v).flatMap e.encode
  append_inj h := by
    obtain ⟨hv, ht⟩ := ForMathlib.List.flatMap_append_inj_of_length_eq (fun _ _ _ _ => e.append_inj)
      (by simp) h
    exact ⟨List.ofFn_injective hv, ht⟩

/-- One exact real cell per coordinate, in index order, with no header. -/
noncomputable def encEuclidean (d : ℕ) : ValueEncoding real (EuclideanSpace ℝ (Fin d)) :=
  (encFinVec encReal d).comap WithLp.ofLp (WithLp.ofLp_injective 2)

@[simp] theorem encWord_encode (n : ℕ) :
    (encWord (less := less)).encode n = [.inl n] := by
  unfold encWord
  exact ValueEncoding.encode_ofFixedLength _ _ _ _ _

@[simp] theorem encField_encode (x : K) :
    (encField (less := less)).encode x = [.inr x] := by
  unfold encField
  exact ValueEncoding.encode_ofFixedLength _ _ _ _ _

@[simp] theorem encBool_encode (b : Bool) :
    (encBool (less := less)).encode b = [.inl b.toNat] := by
  rw [encBool, ValueEncoding.encode_comap, encWord_encode]

@[simp] theorem encProd_encode (a : ValueEncoding (model K less) α)
    (b : ValueEncoding (model K less) β) (x : α × β) :
    (encProd a b).encode x = a.encode x.1 ++ b.encode x.2 := by rfl

@[simp] theorem encWord_size (n : ℕ) : (encWord (less := less)).size n = 1 := by
  simp [ValueEncoding.size]

@[simp] theorem encField_size (x : K) : (encField (less := less)).size x = 1 := by
  simp [ValueEncoding.size]

@[simp] theorem encBool_size (b : Bool) : (encBool (less := less)).size b = 1 := by
  simp [ValueEncoding.size]

@[simp] theorem encProd_size (a : ValueEncoding (model K less) α)
    (b : ValueEncoding (model K less) β) (x : α × β) :
    (encProd a b).size x = a.size x.1 + b.size x.2 := by
  simp [ValueEncoding.size]

@[simp] theorem encList_encode (e : ValueEncoding (model K less) α) (l : List α) :
    (encList e).encode l = .inl l.length :: l.flatMap e.encode := by rfl

theorem encList_getElem_zero (e : ValueEncoding (model K less) α) (l : List α) :
    ((encList e).encode l)[0]'(by
      rw [encList_encode]
      exact Nat.zero_lt_succ _) = .inl l.length := by rfl

/-- The size of a list with a one-word header and fixed-size elements. -/
theorem encList_size_of_fixedLength (e : ValueEncoding (model K less) α) {n : ℕ}
    (h : ∀ a, e.size a = n) (l : List α) :
    (encList e).size l = l.length * n + 1 := by
  change (.inl l.length :: l.flatMap e.encode : List (ℕ ⊕ K)).length = _
  rw [List.length_cons, List.length_flatMap_of_forall_length_eq fun a _ => h a]

/-- After the length header, a fixed-size element's cells can be addressed by stride. -/
theorem encList_getElem?_of_fixedLength (e : ValueEncoding (model K less) α) {n : ℕ}
    (h : ∀ a, e.size a = n) (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < n) :
    ((encList e).encode l)[i * n + j + 1]? = (e.encode l[i])[j]? := by
  rw [encList_encode, List.getElem?_cons_succ]
  exact List.getElem?_flatMap_mul_add l e.encode n (fun a _ => h a) hi hj

@[simp] theorem encOption_encode_none (e : ValueEncoding (model K less) α) :
    (encOption e).encode none = [.inl 0] := by rfl

@[simp] theorem encOption_encode_some (e : ValueEncoding (model K less) α) (x : α) :
    (encOption e).encode (some x) = .inl 1 :: e.encode x := by rfl

@[simp] theorem encSum_encode_inl (a : ValueEncoding (model K less) α)
    (b : ValueEncoding (model K less) β) (x : α) :
    (encSum a b).encode (.inl x) = .inl 0 :: a.encode x := by rfl

@[simp] theorem encSum_encode_inr (a : ValueEncoding (model K less) α)
    (b : ValueEncoding (model K less) β) (y : β) :
    (encSum a b).encode (.inr y) = .inl 1 :: b.encode y := by rfl

@[simp] theorem encFinVec_encode (e : ValueEncoding (model K less) α) {d : ℕ} (v : Fin d → α) :
    (encFinVec e d).encode v = (List.ofFn v).flatMap e.encode := by rfl

@[simp] theorem encEuclidean_encode {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (encEuclidean d).encode v = List.ofFn (fun i : Fin d => .inr (v i)) := by
  rw [encEuclidean, ValueEncoding.encode_comap, encFinVec_encode]
  have hfield : encReal.encode = (fun x => [Sum.inr (α := ℕ) x]) :=
    funext fun x => encField_encode x
  rw [hfield]
  change (List.ofFn fun i : Fin d => v i).flatMap (fun x => [Sum.inr (α := ℕ) x]) = _
  simp only [← List.map_eq_flatMap, List.map_ofFn, Function.comp_def]

@[simp] theorem encEuclidean_size {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (encEuclidean d).size v = d := by
  simp [ValueEncoding.size]

/-- The standard flat encoding of a type for the exact real RAM. -/
abbrev RealEncodable (α : Type*) := HasValueEncoding real α

noncomputable instance : RealEncodable ℕ := ⟨encRealWord⟩
noncomputable instance : RealEncodable ℝ := ⟨encReal⟩
noncomputable instance : RealEncodable Bool := ⟨encRealBool⟩
noncomputable instance [a : RealEncodable α] [b : RealEncodable β] :
    RealEncodable (α × β) := ⟨encProd a.encoding b.encoding⟩
noncomputable instance [a : RealEncodable α] : RealEncodable (List α) := ⟨encList a.encoding⟩
noncomputable instance [a : RealEncodable α] : RealEncodable (Option α) := ⟨encOption a.encoding⟩
noncomputable instance [a : RealEncodable α] [b : RealEncodable β] :
    RealEncodable (α ⊕ β) := ⟨encSum a.encoding b.encoding⟩
noncomputable instance {d : ℕ} : RealEncodable (EuclideanSpace ℝ (Fin d)) := ⟨encEuclidean d⟩

end Cslib.GenericRAM.Algebraic
