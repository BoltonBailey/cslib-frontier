/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Algebraic.Encoding
public import CslibFrontier.Computability.WordRAM.Time

/-!
# Functions and search by an output slice

A program halts with an address. The final memory stores the output code there, within the
addressable range, and the halt counts as an instruction. Input encodings are placed at address
zero with no extra header. The input encoding and the selection of code from a width-indexed
family are uncharged. The algebraic predicates admit only widths at which the input fits and
require at least one such width for each valid input. A logarithmic lower threshold permits larger
widths when the encoded words require them. A search solution can depend on the input and must be
the same at every admitted fitting width. The time bound may depend on width. The asymptotic
bound is in input size alone and its constants are shared across widths.
-/

public section

namespace Cslib.GenericRAM

variable {M : Model} {r : ℕ}

/-- Halting after exactly `n` instructions, returning the base address of a readable output
slice in the final memory. Output values must be valid to move, and each cell must be addressable.
An empty slice still requires a valid base pointer. -/
@[expose]
def ExecutesSlice (k : M.Config) (p : Program M r) (s : State M r) (out : List M.Value) (n : ℕ)
    (address_eq : M.Address = ℕ := by rfl) : Prop :=
  ∃ t m v ptr, Runs k p s t m ∧ step k p t = .halt v ∧ n = m + 1 ∧
    M.address k v = some (cast address_eq.symm ptr) ∧
    OutputsSlice (fun i => t.data.mem (cast address_eq.symm i)) ptr out ∧
    ∀ i (hi : i < out.length), M.validMove k out[i] = true ∧
      ∃ cell, M.address k cell = some (cast address_eq.symm (ptr + i))

/-- A slice execution also returns a scalar pointer in the ordinary halting semantics. -/
theorem ExecutesSlice.executes {k : M.Config} {p : Program M r} {s : State M r}
    {out : List M.Value} {n : ℕ} {address_eq : M.Address = ℕ}
    (h : ExecutesSlice k p s out n address_eq) : ∃ v, Executes k p s v n := by
  obtain ⟨t, m, v, _, hr, hh, hn, _⟩ := h
  exact ⟨v, t, m, hr, hh, hn⟩

namespace Algebraic

variable {K : Type*}

/-- A run ending in a halt with a word pointer and a fitting output slice gives a counted
slice execution. The bound on the end address is exclusive. -/
theorem executesSlice_of_runs [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {w ptr m : ℕ} {p : Program (model K less) r}
    {s t : State (model K less) r} {out : List (ℕ ⊕ K)}
    (hr : Runs w p s t m) (hh : step w p t = .halt (.inl ptr)) (hp : ptr < 2 ^ w)
    (hroom : ptr + out.length ≤ 2 ^ w) (hmem : OutputsSlice t.data.mem ptr out)
    (hvalues : ∀ v ∈ out, admissible w v = true) : ExecutesSlice w p s out (m + 1) := by
  refine ⟨t, m, .inl ptr, ptr, hr, hh, rfl, ?_, hmem, ?_⟩
  · change address w (.inl ptr : ℕ ⊕ K) = some ptr
    simp [address, hp]
  · intro i hi
    refine ⟨hvalues _ (List.getElem_mem hi), .inl (ptr + i), ?_⟩
    have haddr : ptr + i < 2 ^ w := by omega
    change address w (.inl (ptr + i) : ℕ ⊕ K) = some (ptr + i)
    simp [address, haddr]

/-- Every input cell has an address and every natural word fits. Field elements fit at every
width. A length header, if any, is part of `input`. -/
@[expose]
def InputFits (w : ℕ) (input : List (ℕ ⊕ K)) : Prop :=
  input.length ≤ 2 ^ w ∧ ∀ v ∈ input, admissible w v = true

theorem InputFits.mono {w w' : ℕ} {input : List (ℕ ⊕ K)} (h : InputFits w input)
    (hw : w ≤ w') : InputFits w' input := by
  have hp : (2 : ℕ) ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right (by decide) hw
  refine ⟨h.1.trans hp, ?_⟩
  intro v hv
  have hfit := h.2 v hv
  cases v with
  | inl n =>
    simp only [admissible, decide_eq_true_eq] at hfit ⊢
    exact hfit.trans_le hp
  | inr _ => rfl

/-- A finite input fits at some width above any prescribed lower threshold. -/
theorem InputFits.exists_ge (input : List (ℕ ⊕ K)) (lower : ℕ) :
    ∃ w, lower ≤ w ∧ InputFits w input := by
  induction input with
  | nil => exact ⟨lower, le_rfl, by simp [InputFits]⟩
  | cons v input ih =>
    obtain ⟨w, hw, hfit⟩ := ih
    let bound := max w (input.length + 1)
    let width := max bound (v.elim id (fun _ => 0))
    have hw' : w ≤ width := (le_max_left _ _).trans (le_max_left _ _)
    refine ⟨width, hw.trans hw', ?_, ?_⟩
    · have hpow : width < 2 ^ width := Nat.lt_two_pow_self
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans hpow.le
    · intro u hu
      rcases List.mem_cons.1 hu with huv | hu
      · subst u
        cases v with
        | inl n =>
          have hpow : width < 2 ^ width := Nat.lt_two_pow_self
          simpa only [admissible, decide_eq_true_eq] using
            (le_max_right bound n).trans_lt hpow
        | inr _ => rfl
      · exact (hfit.mono hw').2 u hu

variable [Field K] [DecidableEq K] {less : K → K → Option Bool} {α β : Type*}
variable (encIn : ValueEncoding (model K less) α) (encOut : ValueEncoding (model K less) β)

/-- A family indexed by word width solves the relation within the given time bound. Each valid
input admits a fitting width, and its output is shared across all admitted fitting widths. -/
@[expose]
def ProgramsSolveInTime (P : ℕ → Program (model K less) r) (valid : α → Prop)
    (R : α → β → Prop) (time : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∀ a, valid a →
    (∃ w, allowed a w ∧ InputFits w (encIn.encode a)) ∧
    ∃ b, R a b ∧ ∀ w, allowed a w → InputFits w (encIn.encode a) →
      ∃ n, ExecutesSlice w (P w) (.initList (.inl 0) (encIn.encode a)) (encOut.encode b) n ∧
        n ≤ time a w

/-- A width-indexed program family of bounded code length solves the search relation on valid
inputs, with the same output across all admitted fitting widths for each input. -/
@[expose]
def SearchComputableInTime (valid : α → Prop) (R : α → β → Prop) (time : α → ℕ → ℕ)
    (allowed : α → ℕ → Prop) : Prop :=
  ∃ r, ∃ P : ℕ → Program (model K less) r,
    (∃ L, ∀ w, (P w).length ≤ L) ∧ ProgramsSolveInTime encIn encOut P valid R time allowed

/-- A single program solves the search relation at all admitted fitting widths of valid inputs. -/
@[expose]
def UniformSearchComputableInTime (valid : α → Prop) (R : α → β → Prop) (time : α → ℕ → ℕ)
    (allowed : α → ℕ → Prop) : Prop :=
  ∃ r, ∃ p : Program (model K less) r,
    ProgramsSolveInTime encIn encOut (fun _ => p) valid R time allowed

/-- A bounded-code width-indexed family computes the encoded function. -/
@[fun_prop]
abbrev ComputableInTime (f : α → β) (time : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  SearchComputableInTime encIn encOut (fun _ => True) (fun a b => b = f a) time allowed

/-- A single program computes the encoded function. -/
@[fun_prop]
abbrev UniformComputableInTime (f : α → β) (time : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  UniformSearchComputableInTime encIn encOut (fun _ => True) (fun a b => b = f a) time allowed

/-- Uniform search with a shared eventual bound `c * T (size a)` across all admitted fitting
widths. The program must still terminate correctly on smaller valid inputs. -/
@[expose]
def UniformSearchComputableInO (valid : α → Prop) (R : α → β → Prop) (size : α → ℕ)
    (T : ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∃ time, UniformSearchComputableInTime encIn encOut valid R time allowed ∧
    ∃ c n₀, 0 < c ∧ ∀ a w, valid a → n₀ ≤ size a → allowed a w →
      InputFits w (encIn.encode a) → time a w ≤ c * T (size a)

/-- Uniform function computation in asymptotic time with constants shared across widths. -/
@[fun_prop]
abbrev UniformComputableInO (f : α → β) (size : α → ℕ) (T : ℕ → ℕ)
    (allowed : α → ℕ → Prop) : Prop :=
  UniformSearchComputableInO encIn encOut (fun _ => True) (fun a b => b = f a) size T allowed

/-- Uniform asymptotic search at every fitting width above a positive logarithmic threshold. -/
abbrev UniformSearchComputableInOLogWord (valid : α → Prop) (R : α → β → Prop)
    (size : α → ℕ) (T : ℕ → ℕ) : Prop :=
  ∃ k, 0 < k ∧ UniformSearchComputableInO encIn encOut valid R size T
    (fun a w => WordRAM.logWidth k (size a) ≤ w)

/-- Uniform asymptotic function computation above a positive logarithmic word threshold. -/
@[fun_prop]
abbrev UniformComputableInOLogWord (f : α → β) (size : α → ℕ) (T : ℕ → ℕ) : Prop :=
  UniformSearchComputableInOLogWord encIn encOut (fun _ => True) (fun a b => b = f a) size T

variable {encIn encOut}

/-- Certify logarithmic-width search directly with one program and a bound valid on every
input size. A fitting width above the threshold exists automatically. -/
theorem UniformSearchComputableInOLogWord.of_program {valid : α → Prop} {R : α → β → Prop}
    {size : α → ℕ} {T : ℕ → ℕ} {k c : ℕ} (p : Program (model K less) r)
    (hk : 0 < k) (hc : 0 < c)
    (h : ∀ a, valid a → ∃ b, R a b ∧
      ∀ w, WordRAM.logWidth k (size a) ≤ w → InputFits w (encIn.encode a) →
        ∃ n, ExecutesSlice w p (.initList (.inl 0) (encIn.encode a)) (encOut.encode b) n ∧
          n ≤ c * T (size a)) :
    UniformSearchComputableInOLogWord encIn encOut valid R size T :=
  ⟨k, hk, fun a _ => c * T (size a),
    ⟨r, p, fun a ha => ⟨InputFits.exists_ge _ _, h a ha⟩⟩,
    c, 0, hc, fun _ _ _ _ _ _ => le_rfl⟩

/-- Certify logarithmic-width function computation directly with one program and a time bound
valid on every input size. -/
theorem UniformComputableInOLogWord.of_program {f : α → β} {size : α → ℕ} {T : ℕ → ℕ}
    {k c : ℕ} (p : Program (model K less) r) (hk : 0 < k) (hc : 0 < c)
    (h : ∀ a w, WordRAM.logWidth k (size a) ≤ w → InputFits w (encIn.encode a) →
      ∃ n, ExecutesSlice w p (.initList (.inl 0) (encIn.encode a)) (encOut.encode (f a)) n ∧
        n ≤ c * T (size a)) :
    UniformComputableInOLogWord encIn encOut f size T :=
  UniformSearchComputableInOLogWord.of_program p hk hc fun a _ => ⟨f a, rfl, h a⟩

/-- Exact Real RAM function computation with the standard encodings and a logarithmic word
threshold. Size defaults to the number of encoded input cells. -/
@[fun_prop]
abbrev RealComputableInO [a : RealEncodable α] [b : RealEncodable β] (f : α → β) (T : ℕ → ℕ)
    (size : α → ℕ := a.encoding.size) : Prop :=
  UniformComputableInOLogWord a.encoding b.encoding f size T

/-- Exact Real RAM search on inputs satisfying `valid`, with the standard encodings and a
logarithmic word threshold. Size defaults to the number of encoded input cells. -/
abbrev RealSearchComputableInO [a : RealEncodable α] [b : RealEncodable β] (valid : α → Prop)
    (R : α → β → Prop) (T : ℕ → ℕ) (size : α → ℕ := a.encoding.size) : Prop :=
  UniformSearchComputableInOLogWord a.encoding b.encoding valid R size T

end Algebraic

end Cslib.GenericRAM
