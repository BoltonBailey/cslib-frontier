/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Defs

/-!
# Flat encodings in Generic RAM values

A value encoding is self-delimiting: reading the code at the start of a memory slice
determines both the encoded value and where the next code starts. This lets products
and fixed-length sequences concatenate codes without extra delimiters. Each cell is a
value of the model, even when that value has no finite binary representation.
-/

public section

namespace Cslib.GenericRAM

variable {M : Model} {α β : Type*} {r : ℕ}

/-- An encoding in model values that can be identified at the start of a slice. -/
structure ValueEncoding (M : Model) (α : Type*) where
  /-- The values in consecutive cells, in increasing address order. -/
  encode : α → List M.Value
  /-- Concatenations agree only if both the encoded object and the remaining cells agree. -/
  append_inj {a b : α} {xs ys : List M.Value} :
    encode a ++ xs = encode b ++ ys → a = b ∧ xs = ys

/-- A default value encoding, for interfaces that explicitly request instance synthesis.
Use an explicit `ValueEncoding` to choose a different layout. -/
class HasValueEncoding (M : Model) (α : Type*) where
  /-- The encoding selected by this instance. -/
  encoding : ValueEncoding M α

namespace ValueEncoding

/-- Size in memory cells. -/
abbrev size (e : ValueEncoding M α) (a : α) : ℕ := (e.encode a).length

theorem injective (e : ValueEncoding M α) : Function.Injective e.encode :=
  fun _ _ h => (e.append_inj (xs := []) (ys := []) (by simpa using h)).1

@[simp] theorem encode_inj (e : ValueEncoding M α) {a b : α} :
    e.encode a = e.encode b ↔ a = b :=
  e.injective.eq_iff

/-- An injective encoding of a common length is self-delimiting. -/
def ofFixedLength (encode : α → List M.Value) (n : ℕ) (hlen : ∀ a, (encode a).length = n)
    (hinj : Function.Injective encode) : ValueEncoding M α where
  encode := encode
  append_inj {a b _xs _ys} h :=
    let ⟨hab, hrest⟩ := List.append_inj h ((hlen a).trans (hlen b).symm)
    ⟨hinj hab, hrest⟩

@[simp] theorem encode_ofFixedLength (encode : α → List M.Value) (n : ℕ)
    (hlen : ∀ a, (encode a).length = n) (hinj : Function.Injective encode) (a : α) :
    (ofFixedLength encode n hlen hinj).encode a = encode a := by rfl

/-- Encode through an injective map, for example from a record to its fields. -/
def comap (e : ValueEncoding M β) (f : α → β) (hf : Function.Injective f) : ValueEncoding M α where
  encode a := e.encode (f a)
  append_inj h :=
    let ⟨hab, hrest⟩ := e.append_inj h
    ⟨hf hab, hrest⟩

@[simp] theorem encode_comap (e : ValueEncoding M β) (f : α → β) (hf : Function.Injective f)
    (a : α) : (e.comap f hf).encode a = e.encode (f a) := by rfl

end ValueEncoding

/-- The contiguous region starting at `outPtr` stores the supplied values in order. -/
@[expose]
def OutputsSlice {V : Type*} (mem : ℕ → V) (outPtr : ℕ) (output : List V) : Prop :=
  ∀ i (hi : i < output.length), mem (outPtr + i) = output[i]'hi

@[simp] theorem outputsSlice_nil {V : Type*} {mem : ℕ → V} {ptr : ℕ} :
    OutputsSlice mem ptr [] := by
  simp [OutputsSlice]

@[simp] theorem outputsSlice_cons {V : Type*} {mem : ℕ → V} {ptr : ℕ} {v : V} {vs : List V} :
    OutputsSlice mem ptr (v :: vs) ↔ mem ptr = v ∧ OutputsSlice mem (ptr + 1) vs := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), ?_⟩
    intro i hi
    rw [show ptr + 1 + i = ptr + (i + 1) by omega]
    simpa only [List.getElem_cons_succ] using
      h (i + 1) (Nat.succ_lt_succ hi)
  · rintro ⟨hv, hvs⟩ (i | i) hi
    · simpa using hv
    · rw [show ptr + (i + 1) = ptr + 1 + i by omega]
      simpa only [List.getElem_cons_succ] using
        hvs i (Nat.lt_of_succ_lt_succ hi)

/-- A concatenated output occupies two adjacent slices. -/
@[simp] theorem outputsSlice_append {V : Type*} {mem : ℕ → V} {ptr : ℕ} {xs ys : List V} :
    OutputsSlice mem ptr (xs ++ ys) ↔
      OutputsSlice mem ptr xs ∧ OutputsSlice mem (ptr + xs.length) ys := by
  induction xs generalizing ptr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, outputsSlice_cons, ih, List.length_cons, and_assoc]
    rw [show ptr + 1 + xs.length = ptr + (xs.length + 1) by omega]

/-- Changing memory outside the output interval preserves the slice. -/
theorem OutputsSlice.congr {V : Type*} {mem mem' : ℕ → V} {ptr : ℕ} {xs : List V}
    (h : OutputsSlice mem ptr xs)
    (heq : ∀ j, ptr ≤ j → j < ptr + xs.length → mem' j = mem j) :
    OutputsSlice mem' ptr xs :=
  fun i hi => (heq (ptr + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)).trans (h i hi)

/-- Indexing a list with fallback `default` places its elements in consecutive cells starting at
zero. -/
theorem outputsSlice_getD {V : Type*} (input : List V) (default : V) :
    OutputsSlice (fun i => input.getD i default) 0 input := by
  intro i hi
  simp [hi]

/-- Start at instruction zero, writing the input into consecutive cells starting at zero.
All registers and all other addresses contain `default`. -/
@[expose]
def State.initList (default : M.Value) (input : List M.Value)
    (address_eq : M.Address = ℕ := by rfl) : State M r :=
  ⟨0, Data.init default (fun a => input.getD (cast address_eq a) default)⟩

@[simp] theorem State.initList_pc (default : M.Value) (input : List M.Value)
    (address_eq : M.Address = ℕ) :
    (State.initList (r := r) default input address_eq).pc = 0 := rfl

@[simp] theorem State.initList_regs (default : M.Value) (input : List M.Value)
    (address_eq : M.Address = ℕ) (i : Fin r) :
    (State.initList default input address_eq).data.regs i = default := rfl

@[simp] theorem State.initList_mem (default : M.Value) (input : List M.Value)
    (address_eq : M.Address = ℕ) (i : ℕ) :
    (State.initList (r := r) default input address_eq).data.mem (cast address_eq.symm i) =
      input.getD i default := by
  simp [initList, Data.init]

/-- Reading a cell inside the initialized slice retrieves the corresponding input value. -/
theorem State.initList_mem_getElem (default : M.Value) (input : List M.Value)
    (address_eq : M.Address = ℕ) {i : ℕ} (hi : i < input.length) :
    (State.initList (r := r) default input address_eq).data.mem (cast address_eq.symm i) =
      input[i] := by
  simp [hi]

/-- The input slice is present in the initial memory. -/
theorem State.outputsSlice_initList (default : M.Value) (input : List M.Value)
    (address_eq : M.Address = ℕ) :
    OutputsSlice (fun i => (State.initList (r := r) default input address_eq).data.mem
      (cast address_eq.symm i)) 0 input := by
  simpa only [initList_mem] using outputsSlice_getD input default

end Cslib.GenericRAM
