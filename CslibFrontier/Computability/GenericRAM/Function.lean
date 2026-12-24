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
zero with no extra header, registers start at `.inl 0`, and addresses beyond the encoded input
start with arbitrary width-admissible values (`InitialMemory`), so programs may return or overwrite
slices inside the input prefix without pre-zeroed cells beyond the input acting as uncharged
output. The input encoding and, in nonuniform predicates, the selection of code and width-dependent
literals from a width-indexed family are uncharged advice; both uniform and nonuniform predicates
require width-bounded literals (`ProgramLiteralsFit`) at every admitted fitting width. The algebraic
predicates admit only widths at which the input fits and require at least one such width for each
valid input. A logarithmic lower threshold permits larger widths when the encoded words require
them. A search solution can depend on the input and must be the same across all admitted fitting
widths and admissible initial memories. The time bound may depend on width. The uniform asymptotic
bound `c * (T (size a) + 1)` applies on every valid input with constants shared across widths.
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

/-- An initial memory at width `w` places `input` starting at address zero and fills all cells
beyond `input.length` with arbitrary `w`-admissible values. Quantifying over all such memories
prevents unwritten cells beyond the input from acting as pre-zeroed output while allowing in-place
reuse of the input slice. -/
@[expose]
def InitialMemory (w : ℕ) (input : List (ℕ ⊕ K)) (mem : ℕ → ℕ ⊕ K) : Prop :=
  OutputsSlice mem 0 input ∧ ∀ i, input.length ≤ i → admissible w (mem i) = true

/-- Within the input prefix, any valid initial memory agrees with `input`. -/
theorem InitialMemory.mem_eq_getElem {w : ℕ} {input : List (ℕ ⊕ K)} {mem : ℕ → ℕ ⊕ K}
    (h : InitialMemory w input mem) {i : ℕ} (hi : i < input.length) :
    mem i = input[i] := by
  simpa only [zero_add] using h.1 i hi

/-- Padding cells beyond `input` with any `w`-admissible default value yields an admissible initial
memory. -/
theorem InitialMemory.getD {w : ℕ} (input : List (ℕ ⊕ K)) {default : ℕ ⊕ K}
    (hdefault : admissible w default = true) :
    InitialMemory w input (fun i => input.getD i default) :=
  ⟨outputsSlice_getD input default, fun _ hi => by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]
      using hdefault⟩

/-- Zero-padded initial memory (`State.initList (.inl 0) input`) is an admissible initial memory at
every width. -/
theorem InitialMemory.initList (w : ℕ) (input : List (ℕ ⊕ K)) :
    InitialMemory w input (fun i => input.getD i (.inl 0)) :=
  InitialMemory.getD input (by simp only [admissible, decide_eq_true_eq, Nat.two_pow_pos])

/-- Padding cells beyond `input` with a field element yields an admissible initial memory at every
width, witnessing that unwritten cells beyond the input need not contain `.inl 0`. -/
theorem InitialMemory.padField (w : ℕ) (input : List (ℕ ⊕ K)) (x : K) :
    InitialMemory w input (fun i => input.getD i (.inr x)) :=
  InitialMemory.getD input rfl

/-- A literal constant fits width `w` when natural-word literals, rational numerators in magnitude,
and rational denominators are strictly below `2 ^ w`. -/
@[expose]
def Const.Fits (w : ℕ) : Const → Prop
  | .word n => n < 2 ^ w
  | .rational q => q.num.natAbs < 2 ^ w ∧ q.den < 2 ^ w

/-- Literal fitting is monotone in the word width. -/
theorem Const.Fits.mono {w w' : ℕ} {c : Const} (h : c.Fits w) (hw : w ≤ w') : c.Fits w' := by
  have hp : (2 : ℕ) ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right (by decide) hw
  cases c with
  | word n => exact h.trans_le hp
  | rational q => exact ⟨h.1.trans_le hp, h.2.trans_le hp⟩

variable [Field K] [DecidableEq K] {less : K → K → Option Bool} {α β : Type*}

/-- An instruction uses only width-`w` literals (`Const.Fits w`). -/
@[expose]
def InstrLiteralsFit (w : ℕ) : Instr (model K less) r → Prop
  | .op (.const _ c) => c.Fits w
  | _ => True

/-- Instruction literal fitting is monotone in the word width. -/
theorem InstrLiteralsFit.mono {w w' : ℕ} {instr : Instr (model K less) r}
    (h : InstrLiteralsFit w instr) (hw : w ≤ w') : InstrLiteralsFit w' instr := by
  cases instr with
  | op o =>
    cases o with
    | const _ c => exact Const.Fits.mono h hw
    | _ => trivial
  | _ => trivial

/-- Every constant instruction in `p` uses literals fitting width `w`. -/
@[expose]
def ProgramLiteralsFit (w : ℕ) (p : Program (model K less) r) : Prop :=
  ∀ instr ∈ p, InstrLiteralsFit w instr

/-- Program literal fitting is monotone in the word width. -/
theorem ProgramLiteralsFit.mono {w w' : ℕ} {p : Program (model K less) r}
    (h : ProgramLiteralsFit w p) (hw : w ≤ w') : ProgramLiteralsFit w' p :=
  fun instr hin => (h instr hin).mono hw

variable (encIn : ValueEncoding (model K less) α) (encOut : ValueEncoding (model K less) β)

/-- A family indexed by word width solves the relation within the given time bound across every
admissible initial memory extending the input slice. Each valid input admits a fitting width, and
at every admitted fitting width the selected program uses width-bounded literals
(`ProgramLiteralsFit`) and produces the same output across all admissible initial memories. -/
@[expose]
def ProgramsSolveInTime (P : ℕ → Program (model K less) r) (valid : α → Prop)
    (R : α → β → Prop) (time : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∀ a, valid a →
    (∃ w, allowed a w ∧ InputFits w (encIn.encode a)) ∧
    ∃ b, R a b ∧ ∀ w, allowed a w → InputFits w (encIn.encode a) →
      ProgramLiteralsFit w (P w) ∧
      ∀ mem, InitialMemory w (encIn.encode a) mem →
        ∃ n, ExecutesSlice w (P w) ⟨0, Data.init (.inl 0) mem⟩ (encOut.encode b) n ∧
          n ≤ time a w

/-- Nonuniform search: a width-indexed program family of bounded code length solves the search
relation on valid inputs with width-bounded literals (`ProgramLiteralsFit`) and the same output
across all admitted fitting widths and admissible initial memories for each input. Selecting `P w`
and its width-dependent literals is uncharged nonuniform advice; no computability of `w ↦ P w` is
asserted. -/
@[expose]
def SearchComputableInTime (valid : α → Prop) (R : α → β → Prop) (time : α → ℕ → ℕ)
    (allowed : α → ℕ → Prop) : Prop :=
  ∃ r, ∃ P : ℕ → Program (model K less) r,
    (∃ L, ∀ w, (P w).length ≤ L) ∧
    ProgramsSolveInTime encIn encOut P valid R time allowed

/-- A single fixed program with width-bounded literals solves the search relation at all admitted
fitting widths and admissible initial memories of valid inputs. -/
@[expose]
def UniformSearchComputableInTime (valid : α → Prop) (R : α → β → Prop) (time : α → ℕ → ℕ)
    (allowed : α → ℕ → Prop) : Prop :=
  ∃ r, ∃ p : Program (model K less) r,
    ProgramsSolveInTime encIn encOut (fun _ => p) valid R time allowed

/-- Nonuniform function computation by a width-indexed family of bounded code length and
width-bounded literals. Code selection and width-dependent literals are uncharged nonuniform
advice. -/
@[fun_prop]
abbrev ComputableInTime (f : α → β) (time : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  SearchComputableInTime encIn encOut (fun _ => True) (fun a b => b = f a) time allowed

/-- A single fixed program computes the encoded function across all admitted fitting widths and
admissible initial memories. -/
@[fun_prop]
abbrev UniformComputableInTime (f : α → β) (time : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  UniformSearchComputableInTime encIn encOut (fun _ => True) (fun a b => b = f a) time allowed

/-- Uniform search with a shared all-input bound `c * (T (size a) + 1)` across all admitted fitting
widths. Bounding every valid input rather than only inputs above an unguarded size cutoff prevents
unbounded runtime on infinite fixed-size fibers when cells store arbitrary field elements. -/
@[expose]
def UniformSearchComputableInO (valid : α → Prop) (R : α → β → Prop) (size : α → ℕ)
    (T : ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∃ time, UniformSearchComputableInTime encIn encOut valid R time allowed ∧
    ∃ c, 0 < c ∧ ∀ a w, valid a → allowed a w →
      InputFits w (encIn.encode a) → time a w ≤ c * (T (size a) + 1)

/-- Uniform function computation in all-input asymptotic time `c * (T (size a) + 1)` with constants
shared across widths. -/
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

/-- A uniform search certificate gives a nonuniform search certificate using a constant family. -/
theorem UniformSearchComputableInTime.searchComputableInTime {valid : α → Prop}
    {R : α → β → Prop} {time : α → ℕ → ℕ} {allowed : α → ℕ → Prop}
    (h : UniformSearchComputableInTime encIn encOut valid R time allowed) :
    SearchComputableInTime encIn encOut valid R time allowed := by
  obtain ⟨r, p, hp⟩ := h
  exact ⟨r, fun _ => p, ⟨p.length, fun _ => le_rfl⟩, hp⟩

/-- A uniform function certificate gives a nonuniform function certificate using a constant
family. -/
theorem UniformComputableInTime.computableInTime {f : α → β} {time : α → ℕ → ℕ}
    {allowed : α → ℕ → Prop}
    (h : UniformComputableInTime encIn encOut f time allowed) :
    ComputableInTime encIn encOut f time allowed :=
  UniformSearchComputableInTime.searchComputableInTime h

/-- Certify logarithmic-width search directly with one program whose literals fit width `k` and an
all-input bound `c * (T (size a) + 1)` valid across every admissible initial memory. A fitting
width above the threshold exists automatically. -/
theorem UniformSearchComputableInOLogWord.of_program {valid : α → Prop} {R : α → β → Prop}
    {size : α → ℕ} {T : ℕ → ℕ} {k c : ℕ} (p : Program (model K less) r)
    (hk : 0 < k) (hc : 0 < c) (hfit : ProgramLiteralsFit k p)
    (h : ∀ a, valid a → ∃ b, R a b ∧
      ∀ w, WordRAM.logWidth k (size a) ≤ w → InputFits w (encIn.encode a) →
        ∀ mem, InitialMemory w (encIn.encode a) mem →
          ∃ n, ExecutesSlice w p ⟨0, Data.init (.inl 0) mem⟩ (encOut.encode b) n ∧
            n ≤ c * (T (size a) + 1)) :
    UniformSearchComputableInOLogWord encIn encOut valid R size T :=
  ⟨k, hk, fun a _ => c * (T (size a) + 1),
    ⟨r, p, fun a ha =>
      let ⟨b, hR, hrun⟩ := h a ha
      ⟨InputFits.exists_ge _ _, b, hR, fun w hw hi =>
        ⟨hfit.mono ((Nat.le_mul_of_pos_right k (Nat.succ_pos _)).trans hw), hrun w hw hi⟩⟩⟩,
    c, hc, fun _ _ _ _ _ => le_rfl⟩

/-- Certify logarithmic-width function computation directly with one program whose literals fit
width `k` and an all-input time bound `c * (T (size a) + 1)` valid across every admissible initial
memory. -/
theorem UniformComputableInOLogWord.of_program {f : α → β} {size : α → ℕ} {T : ℕ → ℕ}
    {k c : ℕ} (p : Program (model K less) r) (hk : 0 < k) (hc : 0 < c)
    (hfit : ProgramLiteralsFit k p)
    (h : ∀ a w, WordRAM.logWidth k (size a) ≤ w → InputFits w (encIn.encode a) →
      ∀ mem, InitialMemory w (encIn.encode a) mem →
        ∃ n, ExecutesSlice w p ⟨0, Data.init (.inl 0) mem⟩ (encOut.encode (f a)) n ∧
          n ≤ c * (T (size a) + 1)) :
    UniformComputableInOLogWord encIn encOut f size T :=
  UniformSearchComputableInOLogWord.of_program p hk hc hfit fun a _ => ⟨f a, rfl, h a⟩

/-- Exact Real RAM function computation with the standard encodings, a logarithmic word threshold,
and an all-input bound `c * (T (size x) + 1)` across every admissible initial memory extending the
input slice. Size defaults to the number of encoded input cells (`a.encoding.size`); on
fixed-cell-count types such as `ℕ` (size `1`), `ℝ` (size `1`), `EuclideanSpace ℝ (Fin d)`
(size `d`), and `List (EuclideanSpace ℝ (Fin 0))` (size `1`), the default `size` requires a single
constant instruction bound across all values, so magnitude- or length-dependent bounds must supply
an explicit `size`. -/
@[fun_prop]
abbrev RealComputableInO [a : RealEncodable α] [b : RealEncodable β] (f : α → β) (T : ℕ → ℕ)
    (size : α → ℕ := a.encoding.size) : Prop :=
  UniformComputableInOLogWord a.encoding b.encoding f size T

/-- Exact Real RAM search on inputs satisfying `valid`, with the standard encodings, a logarithmic
word threshold, and an all-input bound `c * (T (size x) + 1)` across every admissible initial
memory extending the input slice. Size defaults to `a.encoding.size`, which is constant on
fixed-cell-count types (`ℕ`, `ℝ`, `EuclideanSpace ℝ (Fin d)`, and
`List (EuclideanSpace ℝ (Fin 0))`), requiring a single constant step bound unless an explicit
`size` is supplied. -/
abbrev RealSearchComputableInO [a : RealEncodable α] [b : RealEncodable β] (valid : α → Prop)
    (R : α → β → Prop) (T : ℕ → ℕ) (size : α → ℕ := a.encoding.size) : Prop :=
  UniformSearchComputableInOLogWord a.encoding b.encoding valid R size T

end Algebraic

end Cslib.GenericRAM
