/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0DNF
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Tactic.LogSpace

/-!
# Core definitions, `AC⁰` wrappers, `LayeredTCSpec`, and frame parsing for `MAX` uniformity

Defines `MaxInstance`, `BoundedMaxInstance`, their encodings and replicator vector fields,
proves `maxField_uniform` and `maxDecode_uniform` in `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1`,
provides the reusable layered `TC⁰` circuit compiler `LayeredTCSpec`, and establishes pure
frame-parsing, binary comparison, and rational encoding lemmas.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 1: `MAX` instances, encodings, and target problems -/

/-- An instance of the integer maximum-finding problem (`MAX`): a list of at least two positive
integers with a unique maximum entry at `maxIdx`. -/
structure MaxInstance where
  /-- The input list of positive integers `c₀, ..., c_{m-1}`. -/
  entries : List ℤ
  /-- At least two entries (ensuring a non-degenerate simplex comparison). -/
  two_le_length : 2 ≤ entries.length
  /-- Every entry is strictly positive (ensuring negative radial Jacobian eigenvalue `-c_k < 0`). -/
  pos : ∀ i : Fin entries.length, 0 < entries[i]
  /-- Index of the unique maximum entry. -/
  maxIdx : Fin entries.length
  /-- Strict maximality of `entries[maxIdx]`. -/
  strict_max : ∀ j : Fin entries.length, j ≠ maxIdx → entries[j] < entries[maxIdx]

/-- Two `MaxInstance`s with equal entry lists are equal (the unique maximum index is determined). -/
theorem MaxInstance.ext_entries {a b : MaxInstance} (h : a.entries = b.entries) : a = b := by
  cases a with
  | mk ea _ _ ia hsa =>
    cases b with
    | mk eb _ _ ib hsb =>
      dsimp only at h
      subst h
      have hi : ia = ib := by
        by_contra hne
        have := hsa ib (Ne.symm hne)
        have := hsb ia hne
        omega
      subst hi
      rfl

/-- Binary encoding of arbitrary-bit-width `MaxInstance` via `encIntList`. -/
@[expose] def encMaxInstance : MaxInstance ↪ List Bool where
  toFun a := encIntList a.entries
  inj' _ _ h := MaxInstance.ext_entries (encIntList.injective h)

/-- The target function of general arbitrary-bit-width `MAX`: return `a.maxIdx.val`. -/
@[expose] def maxIndexFun (a : MaxInstance) : ℕ :=
  a.maxIdx.val

/-- Decision version of `MAX`: whether the unique maximum entry is at index `0`. -/
@[expose] def maxZeroLang : Set MaxInstance :=
  {a | a.maxIdx.val = 0}

/-- Bounded-entry `MAX` instance whose positive integer entries are bounded above by `B`.
For any fixed `B ≥ 2`, this retains arbitrary list lengths `m ≥ 2` and all unit-gap
`[1, ..., 1, 2]` instances exhibiting `Θ(log m)` halting time while satisfying
`ContinuousTimeSystem`'s uniform parameter, speed, and spectral bounds. -/
structure BoundedMaxInstance (B : ℕ) extends MaxInstance where
  /-- Uniform upper bound `entries[i] ≤ B` on all entries. -/
  le_bound : ∀ i : Fin entries.length, entries[i] ≤ B

/-- Two `BoundedMaxInstance B` values with equal entry lists are equal. -/
theorem BoundedMaxInstance.ext_entries {B : ℕ} {a b : BoundedMaxInstance B}
    (h : a.entries = b.entries) : a = b := by
  cases a
  cases b
  cases MaxInstance.ext_entries h
  rfl

/-- Binary encoding of `BoundedMaxInstance B` using the integer-list encoding `encIntList`. -/
@[expose] def encBoundedMaxInstance (B : ℕ) : BoundedMaxInstance B ↪ List Bool where
  toFun a := encIntList a.entries
  inj' _ _ h := BoundedMaxInstance.ext_entries (encIntList.injective h)

/-- The target function of bounded-entry `MAX`: return the index `a.maxIdx.val` of the unique
maximum entry. -/
@[expose] def boundedMaxIndexFun (B : ℕ) (a : BoundedMaxInstance B) : ℕ :=
  a.maxIdx.val

/-- Decision version of bounded-entry `MAX`: whether the unique maximum is at index `0`. -/
@[expose] def boundedMaxZeroLang (B : ℕ) : Set (BoundedMaxInstance B) :=
  {a | a.maxIdx.val = 0}

/-- Rational parameters extracted directly from a `MaxInstance`. -/
@[expose] def maxParams (a : MaxInstance) : Fin a.entries.length → ℚ :=
  fun i => (a.entries[i] : ℚ)

/-- Unique-maximum indicator parameters into `{2, 3}` for arbitrary-bit-width `MAX`: `3` at
`a.maxIdx` and `2` at all other coordinates. Unlike `boundedMaxIndex_mem_FCLOG`, which feeds raw
`a.entries` directly into the replicator ODE, `maxIndex_mem_FCLOG` precomputes this indicator in
`nc1Discipline.paramClass = LogspaceUniformNC 1` (`maxIndicatorParams_uniform`) so parameter,
speed, and spectral bounds stay `≤ 3` with unit gap `3 - 2 = 1` regardless of integer bit
width. -/
@[expose] def maxIndicatorParams (a : MaxInstance) : Fin a.entries.length → ℚ :=
  fun i => if i = a.maxIdx then 3 else 2

/-- The open standard `(m - 1)`-simplex `{x ∈ ℝ^m | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}`. -/
@[expose] def openSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

/-- The simplex replicator vector field for `MAX` ([BenHurSiegelmannFishman2002]):
for `m ≥ 2`, `F_i(x; c) = x_i * (c_i - ∑_j c_j * x_j)`; for `m = 1`, `1 - x₀`. -/
@[expose] def maxVectorField (m : ℕ) : VectorFieldFormula m m :=
  if m = 1 then
    fun i => VectorFieldExpr.sub (.const 1) (.var i)
  else
    fun i => .mul (.var i) (.sub (.param i) (.sum m fun j => .mul (.param j) (.var j)))

/-! ### Part 2: `LogspaceUniformAC 0` wrappers, `maxField_uniform`, and `maxDecode_uniform` -/

private theorem bitComputableIn_AC0_of_logSpace_unary {β : Type} {encOut : β ↪ List Bool}
    (f : ℕ → β) (hf : ComputableInLogSpace f encUnary encOut) :
    BitComputableIn (LogspaceUniformAC 0) encUnary encOut f := by
  obtain ⟨c, d, hlen⟩ := hf.polyBounded_length.exists_le
  have harg : ComputableInLogSpace (fun p : ℕ × ℕ => encOut (f p.2))
      (encProd encUnary encUnary) encBits :=
    hf.encoding_comp.comp' (by logspace)
  have memQuery : ∀ (P : ℕ → ℕ → Bool) (A : Language Bool),
      ComputableInLogSpace (fun p : ℕ × ℕ => P p.1 p.2) (encProd encUnary encUnary) encBool →
      A = {w | ∃ j m : ℕ, w = encProd encUnary encUnary (j, m) ∧ P j m = true} →
      A ∈ LogspaceUniformAC 0 := by
    intro P A hP hlang
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_unaryQuery P hP
  refine ⟨⟨fun n => c * (n + 1) ^ d, PolynomiallyBounded.of_forall_le c d fun _ => le_rfl,
      fun m => ?_⟩, ?_, ?_⟩
  · simpa only [encUnary_apply, List.length_replicate] using hlen m
  · refine memQuery (fun j m => ((encOut (f m)).drop j).headD false) _ (by logspace) ?_
    ext w
    simp only [outputBitLanguage, encBitQuery]
    refine ⟨fun ⟨m, j, hw, hj⟩ => ⟨j, m, hw, by simp [List.head?_drop, hj]⟩,
      fun ⟨j, m, hw, hj⟩ => ⟨m, j, hw, ?_⟩⟩
    rw [List.headD_eq_head?, List.head?_drop] at hj
    cases hget : (encOut (f m))[j]? with
    | none => simp [hget] at hj
    | some b => cases b <;> simp [hget] at hj ⊢
  · refine memQuery (fun j m => decide (j < (encOut (f m)).length)) _ (by logspace) ?_
    ext w
    simp only [outputLenLanguage, encBitQuery, decide_eq_true_eq]
    exact ⟨fun ⟨m, j, hw, hj⟩ => ⟨j, m, hw, hj⟩, fun ⟨j, m, hw, hj⟩ => ⟨m, j, hw, hj⟩⟩

private noncomputable def maxFieldTokPrefix (n i : ℕ) : List ExprToken :=
  [.mul, .var i, .add, .param i, .neg, .sum n]

private def maxFieldTokPair (j : ℕ) : List ExprToken :=
  [.mul, .param j, .var j]

private theorem maxVectorField_tokens_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (maxVectorField n i).tokens =
      maxFieldTokPrefix n i.val ++
        (List.range n).flatMap maxFieldTokPair := by
  have hne : n ≠ 1 := by omega
  simp only [maxVectorField, hne, ↓reduceIte, VectorFieldExpr.sub, VectorFieldExpr.tokens,
    maxFieldTokPrefix, List.cons_append, List.nil_append]
  congr 6
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  rfl

private theorem computableInLogSpace_exprToken_tag (tag : List Bool) (f : ℕ → ExprToken)
    (hf : ∀ n, encExprToken (f n) = tag ++ encNat n) :
    ComputableInLogSpace f encUnary encExprToken :=
  ((ComputableInLogSpace.const (encIn := encUnary) (encMid := encBits) tag).bitsAppend
    (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.id (encIn := encUnary))).encoding_comp).congr
    fun n => hf n

private theorem computableInLogSpace_maxFieldExprTokens :
    ComputableInLogSpace
      (fun p : ℕ × ℕ =>
        maxFieldTokPrefix p.1 p.2 ++ (List.range p.1).flatMap maxFieldTokPair)
      (encProd encUnary encUnary) (encList encExprToken) := by
  have hvar := computableInLogSpace_exprToken_tag [false, false, false] ExprToken.var fun _ => rfl
  have hpar := computableInLogSpace_exprToken_tag [false, false, true] ExprToken.param fun _ => rfl
  have hsum := computableInLogSpace_exprToken_tag [true, true, false] ExprToken.sum fun _ => rfl
  have hpref : ComputableInLogSpace (fun p : ℕ × ℕ => maxFieldTokPrefix p.1 p.2)
      (encProd encUnary encUnary) (encList encExprToken) := by
    unfold maxFieldTokPrefix
    logspace
  have hpair : ComputableInLogSpace (fun q : (ℕ × ℕ) × ℕ => maxFieldTokPair q.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encExprToken) := by
    unfold maxFieldTokPair
    logspace
  exact ComputableInLogSpace.listAppend hpref
    ((ComputableInLogSpace.fst encUnary encUnary).flatMap_range_of_logSpace hpair)

private noncomputable def maxFieldTokCode (m : ℕ) : List Bool :=
  delimit (encUnary m) ++ delimit (encUnary m) ++
    encList (encList encExprToken)
      ((List.range m).map fun i =>
        maxFieldTokPrefix m i ++ (List.range m).flatMap maxFieldTokPair)

private theorem encList_encExpr_eq (d p : ℕ) (l : List (VectorFieldExpr d p)) :
    encList (encExpr d p) l = encList (encList encExprToken) (l.map VectorFieldExpr.tokens) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [encList_cons, List.map_cons, encList_cons, ih]
    rfl

/-- Uniform `NC¹` generation of `maxVectorField (max m 1)` (`LogspaceUniformAC 0 ⊆
LogspaceUniformNC 1`). -/
theorem maxField_uniform :
    BitComputableIn nc1Discipline.fieldClass encUnary encFieldSpec
      (fun m => ⟨max m 1, max m 1, maxVectorField (max m 1)⟩) := by
  refine (bitComputableIn_AC0_of_logSpace_unary _ ?_).of_ac0_to_nc1
  have hge2 : ComputableInLogSpace maxFieldTokCode encUnary encBits := by
    have hf : ComputableInLogSpace
        (fun m : ℕ => (List.range m).map fun i =>
          maxFieldTokPrefix m i ++ (List.range m).flatMap maxFieldTokPair)
        encUnary (encList (encList encExprToken)) :=
      ComputableInLogSpace.map_range (ComputableInLogSpace.id (encIn := encUnary))
        computableInLogSpace_maxFieldExprTokens
    have hpre := ComputableInLogSpace.delimit.comp (ComputableInLogSpace.id (encIn := encUnary))
    exact (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.bitsAppend hpre hpre)
      hf.encoding_comp).congr fun _ => rfl
  have hite : ComputableInLogSpace
      (fun m : ℕ => if decide (m ≤ 1) then
        encFieldSpec ⟨1, 1, maxVectorField 1⟩
      else maxFieldTokCode m)
      encUnary encBits :=
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryLeConst 1
      (ComputableInLogSpace.id (encIn := encUnary)))
      (ComputableInLogSpace.const _) hge2
  refine hite.congr fun m => ?_
  by_cases hm : m ≤ 1
  · rw [ite_eq_left (decide_eq_true hm)]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rfl
  · have hmax : max m 1 = m := max_eq_left (by omega)
    have hspec : encFieldSpec ⟨max m 1, max m 1, maxVectorField (max m 1)⟩ =
        encFieldSpec ⟨m, m, maxVectorField m⟩ :=
      congrArg (fun d => encFieldSpec ⟨d, d, maxVectorField d⟩) hmax
    rw [ite_eq_right (by simp [hm]), hspec]
    simp only [encFieldSpec, encSigma_apply, encVectorFieldFormula, encList_encExpr_eq,
      maxFieldTokCode, encBits_apply, Function.Embedding.coeFn_mk]
    rw [List.append_assoc]
    refine congrArg (fun xs => delimit (encUnary m) ++ (delimit (encUnary m) ++
        encList (encList encExprToken) xs)) ?_
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    have hi : i < m := by simpa using hi₁
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    exact maxVectorField_tokens_of_two_le (by omega) ⟨i, hi⟩

private theorem findIdx_id_eq_iff (bs : List Bool) (k : ℕ) :
    bs.findIdx id = k ↔
      k ≤ bs.length ∧ (∀ j (hj : j < bs.length), j < k → bs[j] = false) ∧
        (∀ hk : k < bs.length, bs[k] = true) := by
  induction bs generalizing k with
  | nil => cases k <;> simp
  | cons b bs ih =>
    cases b with
    | true =>
      cases k with
      | zero => simp [List.findIdx_cons]
      | succ k =>
        simp only [List.findIdx_cons, id_eq, ↓reduceIte, List.length_cons]
        exact ⟨by omega, fun ⟨_, h0, _⟩ =>
          Bool.noConfusion (h0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ k))⟩
    | false =>
      cases k with
      | zero =>
        simp only [List.findIdx_cons, id_eq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          Nat.zero_le, true_and, Nat.not_lt_zero, false_implies, implies_true,
          List.getElem_cons_zero, Bool.false_eq_true]
        exact ⟨by omega, fun h => False.elim (h (Nat.zero_lt_succ bs.length))⟩
      | succ k =>
        simp only [List.findIdx_cons, id_eq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          Nat.add_right_cancel_iff, ih k]
        refine ⟨fun ⟨hle, h0, hk⟩ => ⟨Nat.succ_le_succ hle, fun j hj hjk => ?_,
            fun hk' => hk (Nat.lt_of_succ_lt_succ hk')⟩,
          fun ⟨hle, h0, hk⟩ => ⟨Nat.le_of_succ_le_succ hle,
            fun j hj hjk => h0 (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjk),
            fun hk' => hk (Nat.succ_lt_succ hk')⟩⟩
        cases j with
        | zero => rfl
        | succ j => exact h0 j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjk)

private theorem getElem?_bits_eq_some_true_iff (n j : ℕ) :
    n.bits[j]? = some true ↔ n.testBit j = true := by
  rw [← BinarySub.bits_getD, List.getD_eq_getElem?_getD]
  cases n.bits[j]? with
  | none => simp
  | some b => cases b <;> simp

private def decodeClauseLen (N idx : ℕ) : ℕ :=
  min (2 * (idx / (N + 1)) + 1 + idx % (N + 1) + 1) N

private def decodeClausePol (j k r : ℕ) : Bool :=
  if r < 2 * j then true else if r < 2 * j + 1 + k then false else true

private def decodeClauseLitWire (N idx r : ℕ) : ℕ :=
  let j := idx / (N + 1)
  let k := idx % (N + 1)
  if decide (r < 2 * j) then r
  else if decide (r < 2 * j + 1 + k) then N + r
  else r

private def decodeClauseAct (P : ℕ → ℕ → Bool) (N idx : ℕ) : Bool :=
  P (idx / (N + 1)) (idx % (N + 1)) &&
    decide (2 * (idx / (N + 1)) < N) &&
    decide (idx % (N + 1) ≤ N - (2 * (idx / (N + 1)) + 1))

private def decodeClauseLits (N idx : ℕ) : List (Fin N × Bool) :=
  List.ofFn fun r : Fin (decodeClauseLen N idx) =>
    (⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)⟩,
      decodeClausePol (idx / (N + 1)) (idx % (N + 1)) r.val)

private theorem computableInLogSpace_decodeClauseLen :
    ComputableInLogSpace (fun p : ℕ × ℕ => decodeClauseLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold decodeClauseLen
  logspace

private theorem computableInLogSpace_decodeClauseLitWire :
    ComputableInLogSpace (fun q : (ℕ × ℕ) × ℕ => decodeClauseLitWire q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat := by
  unfold decodeClauseLitWire
  exact ComputableInLogSpace.unaryToBinary (by logspace)

private theorem decode_dnf_clause_logspace (active : ℕ → ℕ → Bool)
    (hact : ComputableInLogSpace (fun p : ℕ × ℕ => active p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ComputableInLogSpace
      (fun p : ℕ × ℕ => Unbounded.dnfClauseRow (active p.1 p.2) (decodeClauseLits p.1 p.2))
      (encProd encUnary encUnary) (Circuit.encGate Unbounded.encOp) := by
  have hop : ComputableInLogSpace (fun p : ℕ × ℕ => Unbounded.Op.and (decodeClauseLen p.1 p.2))
      (encProd encUnary encUnary) Unbounded.encOp :=
    (show ComputableInLogSpace (fun p : ℕ × ℕ => 2 * decodeClauseLen p.1 p.2 + 1)
        (encProd encUnary encUnary) encUnary by
      have h := computableInLogSpace_decodeClauseLen
      logspace).congr fun _ => rfl
  have hwires := ComputableInLogSpace.map_range
    computableInLogSpace_decodeClauseLen computableInLogSpace_decodeClauseLitWire
  refine (ComputableInLogSpace.ite hact (ComputableInLogSpace.pair hop hwires)
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun fun p => ?_
  dsimp only
  cases active p.1 p.2 with
  | false => simp [Unbounded.dnfClauseRow]
  | true =>
    simp only [Unbounded.dnfClauseRow, decodeClauseLits, ↓reduceIte,
      List.length_ofFn, Prod.mk.injEq, true_and]
    refine List.ext_getElem (by simp) fun r _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range,
      decodeClauseLitWire, decodeClausePol, decide_eq_true_eq]
    by_cases h1 : r < 2 * (p.2 / (p.1 + 1))
    · simp [h1]
    · by_cases h2 : r < 2 * (p.2 / (p.1 + 1)) + 1 + p.2 % (p.1 + 1) <;> simp [h1, h2]

/-- Soundness of the bounded-index DNF clause encoding for `bs.findIdx id`. -/
private theorem decode_dnf_mp (P : ℕ → ℕ → Bool) (N : ℕ) (x : BitString N)
    (h : ∃ idx < N * (N + 1), decodeClauseAct P N idx = true ∧
      ∀ p ∈ decodeClauseLits N idx, x p.1 = p.2) :
    ∃ bs : List Bool, ∃ j : ℕ,
      List.ofFn x = encProd encUnary encBits (j, bs) ∧ P j (bs.findIdx id) = true := by
  rcases h with ⟨idx, _, hact, hall⟩
  simp only [decodeClauseAct, Bool.and_eq_true, decide_eq_true_eq] at hact
  rcases hact with ⟨⟨hP, hjN⟩, hklen⟩
  let j := idx / (N + 1)
  let k := idx % (N + 1)
  let bs := (List.ofFn x).drop (2 * j + 1)
  have hpol : ∀ r (hr : r < decodeClauseLen N idx),
      x ⟨r, lt_of_lt_of_le hr (Nat.min_le_right _ _)⟩ = decodeClausePol j k r := fun r hr =>
    hall _ (List.mem_ofFn.mpr ⟨⟨r, hr⟩, rfl⟩)
  have hx_eq : List.ofFn x = encProd encUnary encBits (j, bs) := by
    refine (ofFn_eq_encProd_encUnary_encBits_iff x j bs).mpr ⟨hjN, fun r hr => ?_, ?_, rfl⟩
    · simpa [decodeClausePol, hr] using hpol r.val (lt_min (by omega) r.isLt)
    · simpa [decodeClausePol, show 2 * j < 2 * j + 1 + k by omega] using
        hpol (2 * j) (lt_min (by omega) hjN)
  have hfind : bs.findIdx id = k := by
    have hlen_bs : bs.length = N - (2 * j + 1) := by simp [bs]
    refine (findIdx_id_eq_iff bs k).mpr ⟨by omega, fun t htl ht => ?_, fun hkt => ?_⟩
    · have h0 := hpol (2 * j + 1 + t) (by dsimp [decodeClauseLen]; omega)
      simp only [decodeClausePol, show ¬ (2 * j + 1 + t < 2 * j) by omega,
        show 2 * j + 1 + t < 2 * j + 1 + k by omega, ↓reduceIte] at h0
      simpa [bs, List.getElem_drop, List.getElem_ofFn] using h0
    · have h0 := hpol (2 * j + 1 + k) (by dsimp [decodeClauseLen]; omega)
      simp only [decodeClausePol, show ¬ (2 * j + 1 + k < 2 * j) by omega, lt_irrefl,
        ↓reduceIte] at h0
      simpa [bs, List.getElem_drop, List.getElem_ofFn] using h0
  exact ⟨bs, j, hx_eq, hfind ▸ hP⟩

/-- Completeness of the bounded-index DNF clause encoding for `bs.findIdx id`. -/
private theorem decode_dnf_mpr (P : ℕ → ℕ → Bool) (N : ℕ) (x : BitString N)
    (h : ∃ bs : List Bool, ∃ j : ℕ,
      List.ofFn x = encProd encUnary encBits (j, bs) ∧ P j (bs.findIdx id) = true) :
    ∃ idx < N * (N + 1), decodeClauseAct P N idx = true ∧
      ∀ p ∈ decodeClauseLits N idx, x p.1 = p.2 := by
  rcases h with ⟨bs, j, hxeq, hP⟩
  obtain ⟨hjN, hones, hzero, hdrop⟩ := (ofFn_eq_encProd_encUnary_encBits_iff x j bs).mp hxeq
  let k := bs.findIdx id
  have hN : bs.length = N - (2 * j + 1) := by simpa using congrArg List.length hdrop
  have hk_le : k ≤ N - (2 * j + 1) := hN ▸ List.findIdx_le_length
  have hfind := (findIdx_id_eq_iff bs k).mp rfl
  let idx := k + (N + 1) * j
  have hj_eq : idx / (N + 1) = j := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hk_eq : idx % (N + 1) = k := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hidx_lt : idx < N * (N + 1) := by
    have hmul : (j + 1) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_comm] at hmul
    omega
  refine ⟨idx, hidx_lt, by
      simpa [decodeClauseAct, hj_eq, hk_eq, hjN, hk_le] using hP, ?_⟩
  simp only [decodeClauseLits, decodeClausePol, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, hj_eq, hk_eq]
  intro r
  have hrN : r.val < N := lt_of_lt_of_le r.isLt (Nat.min_le_right _ _)
  have hrk : r.val < 2 * j + 1 + k + 1 := by
    have hlt := r.isLt
    simp only [decodeClauseLen, hj_eq, hk_eq, lt_min_iff] at hlt
    exact hlt.1
  by_cases hr1 : r.val < 2 * j
  · simpa [hr1] using hones ⟨r.val, hrN⟩ hr1
  · by_cases hr2 : r.val = 2 * j
    · simpa [hr1, hr2, show 2 * j < 2 * j + 1 + k by omega,
        show (⟨r.val, hrN⟩ : Fin N) = ⟨2 * j, hjN⟩ from Fin.ext hr2] using hzero
    · have hget : x ⟨r.val, hrN⟩ = bs[r.val - (2 * j + 1)]'(by omega) := by
        have := congrArg (fun l : List Bool => l[r.val - (2 * j + 1)]?) hdrop
        rw [List.getElem?_drop, show 2 * j + 1 + (r.val - (2 * j + 1)) = r.val by omega,
          List.getElem?_ofFn, dite_eq_left hrN,
          List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        exact this.symm
      by_cases hr3 : r.val < 2 * j + 1 + k
      · simpa [hr1, hr3, hget] using hfind.2.1 _ (by omega) (by omega)
      · simpa [hr1, hr3, hget, show r.val - (2 * j + 1) = k by omega] using
          hfind.2.2 (by omega)

private theorem mem_LogspaceUniformAC_zero_findIdx_query (P : ℕ → ℕ → Bool)
    (hP : ComputableInLogSpace (fun p : ℕ × ℕ => P p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ({w : List Bool | ∃ (bs : List Bool) (j : ℕ),
      w = encProd encUnary encBits (j, bs) ∧ P j (bs.findIdx id) = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  refine mem_LogspaceUniformAC_zero_of_dnf_range _ (fun N => N * (N + 1))
    (decodeClauseAct P) decodeClauseLits (by logspace)
    (decode_dnf_clause_logspace (decodeClauseAct P) ?_)
    (fun N x => ⟨decode_dnf_mp P N x, decode_dnf_mpr P N x⟩)
  have hj : ComputableInLogSpace (fun p : ℕ × ℕ => p.2 / (p.1 + 1))
      (encProd encUnary encUnary) encUnary := by logspace
  have hk : ComputableInLogSpace (fun p : ℕ × ℕ => p.2 % (p.1 + 1))
      (encProd encUnary encUnary) encUnary := by logspace
  have hp := hP.comp' (ComputableInLogSpace.pair hj hk)
  unfold decodeClauseAct
  exact ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and hp (by logspace))
    (by logspace)

/-- Logspace test-bit query `(k, n) ↦ n.testBit k` on unary inputs. -/
private theorem computableInLogSpace_unaryTestBit :
    ComputableInLogSpace (fun p : ℕ × ℕ => p.2.testBit p.1)
      (encProd encUnary encUnary) encBool := by
  have hbin : ComputableInLogSpace (fun p : ℕ × ℕ => (p.2).bits)
      (encProd encUnary encUnary) encBits :=
    (ComputableInLogSpace.unaryToBinary (by logspace :
      ComputableInLogSpace (fun p : ℕ × ℕ => p.2)
        (encProd encUnary encUnary) encUnary)).encoding_comp
  exact (show ComputableInLogSpace (fun p : ℕ × ℕ => ((p.2).bits.drop p.1).headD false)
      (encProd encUnary encUnary) encBool by logspace).congr_fun fun p => by
    simp only [List.headD_eq_head?, List.head?_drop, ← List.getD_eq_getElem?_getD,
      BinarySub.bits_getD]

/-- Uniform `NC¹` decoding of `bs.findIdx id` (`LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1`). -/
theorem maxDecode_uniform :
    BitComputableIn nc1Discipline.paramClass encBits encNat (fun bs => bs.findIdx id) := by
  refine BitComputableIn.of_ac0_to_nc1 ⟨⟨fun L => L + 1, by fun_prop, fun bs => ?_⟩, ?_, ?_⟩
  · simp only [encNat_apply, Nat.size_eq_bits_len, encBits_apply]
    have h1 : (bs.findIdx id).size ≤ bs.findIdx id + 1 :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
    have hle_len : bs.findIdx id ≤ bs.length := List.findIdx_le_length
    exact h1.trans (Nat.add_le_add_right hle_len 1)
  · have hlang : outputBitLanguage encBits encNat (fun bs => bs.findIdx id) =
        {w | ∃ (bs : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, bs) ∧ (bs.findIdx id).testBit j = true} := by
      ext w
      simp only [outputBitLanguage, encBitQuery, encNat_apply, getElem?_bits_eq_some_true_iff]
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_findIdx_query (fun j k => k.testBit j)
      computableInLogSpace_unaryTestBit
  · have hQ : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.1 < p.2.size))
        (encProd encUnary encUnary) encBool := by logspace
    have hlang : outputLenLanguage encBits encNat (fun bs => bs.findIdx id) =
        {w | ∃ (bs : List Bool) (j : ℕ),
          w = encProd encUnary encBits (j, bs) ∧ decide (j < (bs.findIdx id).size) = true} := by
      ext w
      simp only [outputLenLanguage, encBitQuery, encNat_apply, Nat.size_eq_bits_len,
        decide_eq_true_eq]
    rw [hlang]
    exact mem_LogspaceUniformAC_zero_findIdx_query (fun j k => decide (j < k.size)) hQ

/-! ### Part 3: Reusable layered `TC⁰` circuit compiler (`LayeredTCSpec`) -/

private theorem toNat_wires_congr {σ : Signature} {n g : ℕ} {l₁ l₂ : Line σ n g}
    (h : l₁ = l₂) (j : Fin (σ.Arity l₁.op)) :
    (l₁.wires j).toNat =
      (l₂.wires (Fin.cast (congrArg (fun l => σ.Arity l.op) h) j)).toNat := by
  subst h
  rfl

private theorem wire_eq_input_of_toNat {n g : ℕ} (w : Wire n g) {i : ℕ} (hi : i < n)
    (hw : w.toNat = i) : w = .input ⟨i, hi⟩ :=
  Wire.toNat_injective (hw.trans (Wire.toNat_input ⟨i, hi⟩).symm)

private theorem wire_eq_gate_of_toNat {n g : ℕ} (w : Wire n g) {k : ℕ} (hk : n ≤ k)
    (hk' : k < n + g) (hw : w.toNat = k) : w = .gate ⟨k - n, by omega⟩ :=
  Wire.toNat_injective (by simp [hw, show n + (k - n) = k by omega])

/-- Reusable layered `TC⁰` circuit specification of depth at most `D`. -/
structure LayeredTCSpec (D : ℕ) where
  /-- Number of gates as a function of input length `n`. -/
  numG : ℕ → ℕ
  /-- Upper bound on the wire-slot budget at input length `n`. -/
  maxSlot : ℕ → ℕ
  /-- Output wire index at input length `n`. -/
  outW : ℕ → ℕ
  /-- Gate operation at input length `n` and gate index `g`. -/
  op : ℕ → ℕ → Unbounded.ExtOp
  /-- Input wire index for gate `g`'s `j`-th input at input length `n`. -/
  wireAt : ℕ → ℕ → ℕ → ℕ
  /-- Topological layer number (in `1 .. D`) for gate `g` at input length `n`. -/
  layer : ℕ → ℕ → ℕ
  /-- Polynomial bound on the gate count `numG`. -/
  polyG : PolynomiallyBounded numG
  /-- Polynomial bound on the slot budget `maxSlot`. -/
  polyS : PolynomiallyBounded maxSlot
  /-- Output wire index lies below `n + numG n`. -/
  outW_lt : ∀ n, outW n < n + numG n
  /-- Every gate wire points strictly earlier than the gate itself. -/
  wireAt_lt : ∀ n (g : Fin (numG n)) (j : Fin (op n g.val).arity),
    wireAt n g.val j.val < n + g.val
  /-- Every gate operation code and arity fits within `maxSlot n`. -/
  slot_le : ∀ n, ∀ g < numG n, (op n g).toNat + (op n g).arity + 2 ≤ maxSlot n
  /-- Every gate lies in layer `≥ 1`. -/
  layer_pos : ∀ n g, g < numG n → 1 ≤ layer n g
  /-- Every gate lies in layer `≤ D`. -/
  layer_le : ∀ n g, g < numG n → layer n g ≤ D
  /-- Non-input wires point strictly to earlier layers. -/
  wire_layer_lt : ∀ n (g : Fin (numG n)) (j : Fin (op n g.val).arity),
    n ≤ wireAt n g.val j.val → layer n (wireAt n g.val j.val - n) < layer n g.val
  /-- Space-bounded computability of `numG`. -/
  hnumG : ComputableInSpaceWithOutput numG encNat encNat fun n => (encNat n).length
  /-- Space-bounded computability of `maxSlot`. -/
  hmaxSlot : ComputableInSpaceWithOutput maxSlot encNat encNat fun n => (encNat n).length
  /-- Space-bounded computability of `outW`. -/
  houtW : ComputableInSpaceWithOutput outW encNat encNat fun n => (encNat n).length
  /-- Space-bounded computability of `(op p.1 p.2).toNat`. -/
  hopNum : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (op p.1 p.2).toNat)
    (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length
  /-- Space-bounded computability of `(op p.1 p.2).arity`. -/
  harity : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (op p.1 p.2).arity)
    (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length
  /-- Space-bounded computability of `wireAt`. -/
  hwireAt : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => wireAt p.1.1 p.1.2 p.2)
    (encProd (encProd encNat encNat) encNat) encNat
    fun p => (encProd (encProd encNat encNat) encNat p).length

private def LayeredTCSpec.toCircuit {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) :
    Circuit Unbounded.extSignature n 1 where
  size := S.numG n
  program := Program.ofLines fun k : Fin (S.numG n) =>
    ⟨S.op n k.val, fun j => Wire.ofNat (S.wireAt n k.val j.val) (S.wireAt_lt n k j)⟩
  outputs := fun _ => Wire.ofNat (S.outW n) (S.outW_lt n)

private theorem ofLines_op {σ : Signature} {n m : ℕ}
    (f : (k : Fin m) → Line σ n k.val) (k : Fin m) :
    ((Program.ofLines f).lines k).op = (f k).op := by
  rw [Program.lines_ofLines]
  rfl

private theorem ofLines_wires_toNat {σ : Signature} {n m : ℕ}
    (f : (k : Fin m) → Line σ n k.val) (k : Fin m)
    (j : Fin (σ.Arity ((Program.ofLines f).lines k).op)) :
    (((Program.ofLines f).lines k).wires j).toNat =
      ((f k).wires (Fin.cast (congrArg (fun l => σ.Arity l.op)
        (Program.lines_ofLines f k)) j)).toNat := by
  rw [toNat_wires_congr (Program.lines_ofLines f k) j]
  dsimp only [Line.mapWires, Function.comp_apply]
  exact Wire.toNat_castLE k.isLt.le _

private theorem LayeredTCSpec.toCircuit_lines_op {D : ℕ} (S : LayeredTCSpec D) (n : ℕ)
    (g : Fin (S.toCircuit n).size) :
    ((S.toCircuit n).program.lines g).op = S.op n g.val :=
  ofLines_op (fun k : Fin (S.numG n) =>
    (⟨S.op n k.val, fun i => Wire.ofNat (S.wireAt n k.val i.val)
      (S.wireAt_lt n k i)⟩ : Line Unbounded.extSignature n k.val)) g

private theorem LayeredTCSpec.toCircuit_lines_wires_toNat {D : ℕ} (S : LayeredTCSpec D)
    (n : ℕ) (g : Fin (S.toCircuit n).size)
    (j : Fin (Unbounded.extSignature.Arity ((S.toCircuit n).program.lines g).op)) :
    (((S.toCircuit n).program.lines g).wires j).toNat = S.wireAt n g.val j.val :=
  (ofLines_wires_toNat (fun k : Fin (S.numG n) =>
    (⟨S.op n k.val, fun i => Wire.ofNat (S.wireAt n k.val i.val)
      (S.wireAt_lt n k i)⟩ : Line Unbounded.extSignature n k.val))
    g j).trans (Wire.toNat_ofNat _ _)

private theorem LayeredTCSpec.isLogspaceUniform {D : ℕ} (S : LayeredTCSpec D) :
    Circuit.IsLogspaceUniform Unbounded.encExtOp S.toCircuit :=
  @Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots
    Unbounded.extSignature Unbounded.encExtOp S.toCircuit
    S.numG S.maxSlot S.outW (fun n g => (S.op n g).toNat) (fun n g => (S.op n g).arity)
    S.wireAt S.polyG S.polyS (fun _ => rfl) (fun n => Wire.toNat_ofNat _ (S.outW_lt n))
    (fun n g => by rw [S.toCircuit_lines_op n g]; rfl)
    (fun n g => by rw [S.toCircuit_lines_op n g])
    (fun n g j => S.toCircuit_lines_wires_toNat n g j)
    S.slot_le S.hnumG S.hmaxSlot S.houtW S.hopNum S.harity S.hwireAt

private theorem LayeredTCSpec.depths_le_layer {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) :
    ∀ g (hg : g < (S.toCircuit n).size),
      (S.toCircuit n).program.depths ⟨g, hg⟩ ≤ S.layer n g := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro hg
    have hg' : g < S.numG n := hg
    have h1 : 1 ≤ S.layer n g := S.layer_pos n g hg'
    rw [Program.depths_eq_depth_lines, ← Line.depthWith_one, Line.depthWith_eq_sup]
    simp only [Pi.one_apply]
    have hsup : Finset.univ.sup (fun a => (S.toCircuit n).program.wireDepths
        (((S.toCircuit n).program.lines ⟨g, hg⟩).wires a)) ≤ S.layer n g - 1 := by
      refine Finset.sup_le fun a _ => ?_
      let k : Fin (S.numG n) := ⟨g, hg'⟩
      let j : Fin (S.op n k.val).arity :=
        Fin.cast (congrArg Unbounded.ExtOp.arity (S.toCircuit_lines_op n ⟨g, hg⟩)) a
      have hwa : (((S.toCircuit n).program.lines ⟨g, hg⟩).wires a).toNat =
          S.wireAt n g j.val := S.toCircuit_lines_wires_toNat n ⟨g, hg⟩ a
      have hjlt : S.wireAt n g j.val < n + g := S.wireAt_lt n k j
      by_cases hn : S.wireAt n g j.val < n
      · rw [wire_eq_input_of_toNat _ hn hwa]; simp [Program.wireDepths]
      · have hge : n ≤ S.wireAt n g j.val := Nat.le_of_not_lt hn
        rw [wire_eq_gate_of_toNat _ hge (hjlt.trans (Nat.add_lt_add_left hg n)) hwa]
        simp only [Program.wireDepths, Wire.elim_gate]
        have hltg : S.wireAt n g j.val - n < g := by omega
        have hlay : S.layer n (S.wireAt n g j.val - n) < S.layer n g := S.wire_layer_lt n k j hge
        exact (ih (S.wireAt n g j.val - n) hltg (hltg.trans hg)).trans (by omega)
    exact (Nat.add_le_add_right hsup 1).trans (by omega)

private theorem LayeredTCSpec.depth_le {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) :
    (S.toCircuit n).depth ≤ D := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro j
  rw [Program.wireDepthsWith_one]
  dsimp [toCircuit]
  by_cases hn : S.outW n < n
  · rw [wire_eq_input_of_toNat _ hn (Wire.toNat_ofNat _ _)]; simp [Program.wireDepths]
  · have hge : n ≤ S.outW n := Nat.le_of_not_lt hn
    have hout_lt := S.outW_lt n
    have hsz : (S.toCircuit n).size = S.numG n := rfl
    rw [wire_eq_gate_of_toNat _ hge hout_lt (Wire.toNat_ofNat _ _)]
    simp only [Program.wireDepths, Wire.elim_gate]
    exact (S.depths_le_layer n (S.outW n - n) (by omega)).trans (S.layer_le n _ (by omega))

private theorem extInterpretation_op_eq (G : ∀ m, BooleanFunction m)
    {op₁ op₂ : Unbounded.ExtOp} (hop : op₁ = op₂) (f : ℕ → Bool) :
    Unbounded.extInterpretation G op₁ (fun j => f j.val) =
      Unbounded.extInterpretation G op₂ (fun j => f j.val) := by
  subst hop
  rfl

private theorem LayeredTCSpec.trace_eq {D : ℕ} (S : LayeredTCSpec D) (n : ℕ) (x : BitString n)
    (val : ℕ → Bool) (hval_in : ∀ i : Fin n, val i.val = x i)
    (hval_gate : ∀ g : Fin (S.numG n), val (n + g.val) =
      Unbounded.extInterpretation majority (S.op n g.val)
        (fun j => val (S.wireAt n g.val j.val))) :
    ∀ w (hw : w < n + (S.toCircuit n).size),
      (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
        (Wire.ofNat w hw) = val w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hn : w < n
    · rw [wire_eq_input_of_toNat _ hn (Wire.toNat_ofNat _ _)]
      simpa [Program.trace] using (hval_in ⟨w, hn⟩).symm
    · have hge : n ≤ w := Nat.le_of_not_lt hn
      let g : Fin (S.toCircuit n).size := ⟨w - n, by omega⟩
      have hg : n + g.val = w := Nat.add_sub_of_le hge
      rw [wire_eq_gate_of_toNat _ hge hw (Wire.toNat_ofNat _ _), Program.trace_gate]
      have h1 : ∀ j, (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
          (((S.toCircuit n).program.lines g).wires j) = val (S.wireAt n g.val j.val) :=
        fun j => by
          have hj_ar : j.val < (S.op n g.val).arity :=
            lt_of_lt_of_eq j.isLt (congrArg Unbounded.ExtOp.arity (S.toCircuit_lines_op n g))
          have hltw : S.wireAt n g.val j.val < w :=
            (S.wireAt_lt n ⟨g.val, g.isLt⟩ ⟨j.val, hj_ar⟩).trans_eq hg
          have hw_eq : ((S.toCircuit n).program.lines g).wires j =
              Wire.ofNat (S.wireAt n g.val j.val) (hltw.trans hw) :=
            Wire.toNat_injective
              ((S.toCircuit_lines_wires_toNat n g j).trans (Wire.toNat_ofNat _ _).symm)
          rw [hw_eq]
          exact ih _ hltw (hltw.trans hw)
      have hsz : (S.toCircuit n).size = S.numG n := rfl
      have hstep := hval_gate ⟨w - n, by omega⟩
      rw [show n + (⟨w - n, _⟩ : Fin (S.numG n)).val = w from hg] at hstep
      rw [funext h1]
      exact (extInterpretation_op_eq majority (S.toCircuit_lines_op n g)
        (fun k => val (S.wireAt n g.val k))).trans hstep.symm

/-- A `LayeredTCSpec D` with semantic wire valuation `val` puts `L` in `LogspaceUniformTC 0`. -/
theorem LayeredTCSpec.mem_logspaceUniformTC_zero {D : ℕ} (S : LayeredTCSpec D)
    (L : Language Bool) (val : ∀ n, BitString n → ℕ → Bool)
    (hval_in : ∀ n (x : BitString n) (i : Fin n), val n x i.val = x i)
    (hval_gate : ∀ n (x : BitString n) (g : Fin (S.numG n)), val n x (n + g.val) =
      Unbounded.extInterpretation majority (S.op n g.val)
        (fun j => val n x (S.wireAt n g.val j.val)))
    (hout : ∀ n (x : BitString n), val n x (S.outW n) = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 := by
  refine ⟨S.toCircuit, S.isLogspaceUniform, D, fun n => ⟨?_, ?_⟩⟩
  · refine Circuit.computes_single_iff.mpr fun x => ?_
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, ← hout n x]
    change (S.toCircuit n).program.trace (Unbounded.extInterpretation majority) x
        (Wire.ofNat (S.outW n) (S.outW_lt n)) = true ↔ _
    rw [S.trace_eq n x (val n x) (hval_in n x) (hval_gate n x) (S.outW n) (S.outW_lt n)]
  · simpa using S.depth_le n

/-! ### Part 4: Pure frame parsing, binary comparison, and rational encoding lemmas -/

/-- Explicit bitwise formula for `delimit w`. -/
theorem delimit_eq_ofFn_bits {w : List Bool} :
    delimit w = (List.ofFn fun i : Fin (2 * w.length + 1) =>
      if i.val = 2 * w.length then false
      else if i.val % 2 = 0 then true
      else w.getD (i.val / 2) false) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [delimit_cons, ih]
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
    have hr : r < 2 * (w.length + 1) + 1 := by
      simpa only [List.length_ofFn, List.length_cons] using hr₂
    rcases r with _ | _ | r
    · simp
    · simp [show 1 ≠ 2 * (w.length + 1) by omega]
    · simp only [List.length_cons, List.getElem_cons_succ, List.getElem_ofFn]
      have h1 : (r + 2 = 2 * (w.length + 1)) ↔ (r = 2 * w.length) := by omega
      have h2 : ((r + 2) % 2 = 0) ↔ (r % 2 = 0) := by omega
      have h3 : (r + 2) / 2 = r / 2 + 1 := by omega
      simp only [h1, h2, h3]
      split_ifs with ha hb <;> simp [List.getD_eq_getElem?_getD]

/-- 1-indexed bit lookup on a framed bit list `u`, returning `false` at index `0`. -/
@[expose] def uBit (u : List Bool) (i : ℕ) : Bool :=
  if i = 0 then false else u.getD (i - 1) false

private theorem uBit_of_pos {u : List Bool} {i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ u.length) :
    uBit u i = u[i - 1]'(by omega) := by
  simp only [uBit, show i ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i - 1 < u.length), Option.getD_some]

private theorem uBit_drop {u : List Bool} {p t : ℕ} (ht : 1 ≤ t) :
    uBit (u.drop p) t = uBit u (p + t) := by
  simp only [uBit, show t ≠ 0 by omega, show p + t ≠ 0 by omega, ↓reduceIte,
    List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

/-- Predicate marking frame-end index `p` in a 1-indexed delimited stream `u`. -/
@[expose] def IsTerm1 (u : List Bool) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ u.length ∧ uBit u p = false ∧
    ∃ q < p, uBit u q = false ∧ (∀ r, q < r → r < p → uBit u r = true) ∧ (p - q) % 2 = 1

private theorem exists_last_false_uBit (u : List Bool) {r : ℕ} (hr : 1 ≤ r) :
    ∃ q < r, uBit u q = false ∧ ∀ t, q < t → t < r → uBit u t = true := by
  let S : Finset ℕ := (Finset.range r).filter fun q => uBit u q = false
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, rfl⟩
  let q := S.max' ⟨0, h0⟩
  obtain ⟨hqr, hqf⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)
  refine ⟨q, Finset.mem_range.mp hqr, hqf, fun t hqt htr => ?_⟩
  by_contra ht
  exact Nat.not_lt.mpr (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htr,
    Bool.eq_false_iff.mpr ht⟩)) hqt

private theorem isTerm1_prefix_even (u : List Bool) {p : ℕ}
    (hmin : ∀ r, 1 ≤ r → r < p → ¬ IsTerm1 u r) (hpL : p ≤ u.length) :
    ∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hrp hodd
    by_contra hfalse
    have hrf : uBit u r = false := Bool.eq_false_iff.mpr hfalse
    obtain ⟨q, hqr, hqf, hbtw⟩ := exists_last_false_uBit u hr1
    have hqpar : q % 2 = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · by_contra hq1
        exact absurd (ih q hqr (by omega) (hqr.trans hrp) (by omega)) (by simp [hqf])
    exact hmin r hr1 hrp ⟨hr1, hrp.le.trans hpL, hrf, q, hqr, hqf, hbtw, by omega⟩

private theorem isTerm1_prefix_frame (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hmin : ∀ r, 1 ≤ r → r < p → ¬ IsTerm1 u r) :
    p % 2 = 1 ∧ (∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true) ∧
      ∀ j, p < j → j ≤ u.length → (IsTerm1 u j ↔ IsTerm1 (u.drop p) (j - p)) := by
  have heven := isTerm1_prefix_even u hmin hp.2.1
  obtain ⟨hp1, hpL, hpf, q, hqp, hqf, _, hpar⟩ := hp
  have hqpar : q % 2 = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_contra hq1
      exact absurd (heven q (by omega) hqp (by omega)) (by simp [hqf])
  refine ⟨by omega, heven, fun j hjp hjL => ?_⟩
  have drop_uBit : ∀ t, p ≤ t → uBit u t = uBit (u.drop p) (t - p) := fun t hpt => by
    by_cases htp : t = p
    · subst htp
      rw [Nat.sub_self]
      exact hpf
    · rw [uBit_drop (by omega), Nat.add_sub_cancel' hpt]
  constructor
  · rintro ⟨_, _, hjf, q', hq'j, hq'f, hq'b, hq'p⟩
    have hpq' : p ≤ q' := by
      by_contra hlt
      exact absurd (hq'b p (by omega) hjp) (by simp [hpf])
    refine ⟨by omega, by simp; omega, by rwa [← drop_uBit j hjp.le], q' - p, by omega,
      by rwa [← drop_uBit q' hpq'], fun t ht1 ht2 => ?_, by omega⟩
    have := hq'b (p + t) (by omega) (by omega)
    rwa [drop_uBit (p + t) (by omega), Nat.add_sub_cancel_left] at this
  · rintro ⟨_, _, hjf, q', hq'j, hq'f, hq'b, hq'p⟩
    refine ⟨by omega, hjL, by rwa [drop_uBit j hjp.le], p + q', by omega,
      by rw [drop_uBit (p + q') (by omega), Nat.add_sub_cancel_left]; exact hq'f,
      fun t ht1 ht2 => ?_, by omega⟩
    have := hq'b (t - p) (by omega) (by omega)
    rwa [← drop_uBit t (by omega)] at this

private theorem take_eq_delimit_of_prefix_frame (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hp_odd : p % 2 = 1) (heven : ∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true) :
    u.take p = delimit (List.ofFn fun i : Fin ((p - 1) / 2) => u[2 * i.val + 1]'(by
      have := hp.2.1; omega)) := by
  have hp1 := hp.1
  have hpL := hp.2.1
  have h2w : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [delimit_eq_ofFn_bits]
  refine List.ext_getElem (by simp; omega) fun r hr₁ _ => ?_
  have hrp : r < p := by simp only [List.length_take, lt_min_iff] at hr₁; exact hr₁.1
  simp only [List.getElem_take, List.getElem_ofFn, List.length_ofFn, h2w, Fin.val_cast,
    List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · have hup := hp.2.2.1
    rw [uBit_of_pos hp1 hpL] at hup
    subst h1
    exact hup
  · have hur := heven (r + 1) (by omega) (by omega) (by omega)
    rw [uBit_of_pos (by omega) (by omega)] at hur
    simpa using hur
  · rw [List.getElem?_ofFn, dite_eq_left (by omega : r / 2 < (p - 1) / 2), Option.getD_some]
    dsimp only
    congr 1
    omega

private theorem prefix_word_eq_encIntBin (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1)
    (heven : ∀ r, 1 ≤ r → r < p → r % 2 = 1 → uBit u r = true)
    (hw0 : uBit u 2 = false) (hwlast : uBit u (p - 1) = true) :
    ∃ m : ℕ, 0 < m ∧ u.take p = delimit (encIntBin (m : ℤ)) := by
  have hpL := hp.2.1
  let d := (p - 1) / 2
  let front : List Bool := List.ofFn fun i : Fin (d - 2) => u[2 * i.val + 3]'(by omega)
  refine ⟨front.foldr Nat.bit 1, Nat.pos_of_ne_zero (Nat.foldr_bit_one_ne_zero front),
    (take_eq_delimit_of_prefix_frame u hp hp_odd heven).trans (congrArg delimit ?_)⟩
  rw [encIntBin_natCast, Nat.bits_foldr_bit_one front]
  refine List.ext_getElem (by simp [front, d]; omega) fun i hi₁ _ => ?_
  have hid : i < d := by simpa [d] using hi₁
  rcases i with _ | i
  · rw [uBit_of_pos (by omega) (by omega)] at hw0
    simpa using hw0
  · by_cases hilt : i < d - 2
    · simp [front, List.getElem_append_left, hilt, show 2 * (i + 1) + 1 = 2 * i + 3 by omega]
    · obtain rfl : i = d - 2 := by omega
      have hfr : front.length = d - 2 := List.length_ofFn
      rw [uBit_of_pos (by omega) (by omega)] at hwlast
      simp only [List.getElem_cons_succ, List.getElem_append_right hfr.le, hfr, Nat.sub_self,
        List.getElem_singleton, List.getElem_ofFn]
      simpa [show 2 * (d - 2 + 1) + 1 = p - 1 - 1 by omega] using hwlast

private theorem drop_good_of_prefix (u : List Bool) {p : ℕ} (hp : IsTerm1 u p)
    (hshift : ∀ j, p < j → j ≤ u.length → (IsTerm1 u j ↔ IsTerm1 (u.drop p) (j - p)))
    (hgood : ∀ s p', s ≤ p' → (s = 1 ∨ IsTerm1 u (s - 1)) → IsTerm1 u p' →
      (∀ r, s ≤ r → r < p' → ¬ IsTerm1 u r) →
      s + 4 ≤ p' ∧ uBit u (s + 1) = false ∧ uBit u (p' - 1) = true) :
    ∀ s' p', s' ≤ p' → (s' = 1 ∨ IsTerm1 (u.drop p) (s' - 1)) → IsTerm1 (u.drop p) p' →
      (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (u.drop p) r') →
      s' + 4 ≤ p' ∧ uBit (u.drop p) (s' + 1) = false ∧ uBit (u.drop p) (p' - 1) = true := by
  intro s' p' hs'p' hs' hp' hmin'
  have hp'_le := hp'.2.1
  have hp_pos := hp.1
  have hp_le := hp.2.1
  have hs'_pos : 1 ≤ s' := hs'.elim (fun h => h ▸ le_rfl) fun h => by have := h.1; omega
  have hg := hgood (p + s') (p + p') (by omega)
    (hs'.elim (fun h => Or.inr (by simpa [h] using hp)) fun h =>
      have h1 := h.1
      Or.inr ((hshift (p + s' - 1) (by omega)
        (by rw [List.length_drop] at hp'_le; omega)).mpr
        (by simpa [show p + s' - 1 - p = s' - 1 by omega] using h)))
    ((hshift (p + p') (by have := hp'.1; omega) (by rw [List.length_drop] at hp'_le; omega)).mpr
      (by simpa using hp'))
    fun r hr1 hr2 htr => hmin' (r - p) (by omega) (by omega)
      ((hshift r (by omega) (by rw [List.length_drop] at hp'_le; omega)).mp htr)
  exact ⟨by omega, (uBit_drop (by omega)).trans (by simpa [Nat.add_assoc] using hg.2.1),
    (uBit_drop (by omega)).trans (by simpa [show p + (p' - 1) = p + p' - 1 by omega] using hg.2.2)⟩

/-- Parsing a well-formed 1-indexed frame stream `u` as a nonempty list of positive integers. -/
theorem parse_encIntList_of_isTerm1 :
    ∀ n (u : List Bool), u.length = n → u ≠ [] → IsTerm1 u u.length →
      (∀ s p, s ≤ p → (s = 1 ∨ IsTerm1 u (s - 1)) → IsTerm1 u p →
        (∀ r, s ≤ r → r < p → ¬ IsTerm1 u r) →
        s + 4 ≤ p ∧ uBit u (s + 1) = false ∧ uBit u (p - 1) = true) →
      ∃ entries : List ℤ,
        entries ≠ [] ∧ (∀ z ∈ entries, 0 < z) ∧ u = encIntList entries := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu_len hne hend hgood
    classical
    let S : Finset ℕ := (Finset.Icc 1 u.length).filter (fun p => IsTerm1 u p)
    have hS : S.Nonempty :=
      ⟨u.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hend.1, le_rfl⟩, hend⟩⟩
    let p := S.min' hS
    have hp : IsTerm1 u p := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hmin : ∀ r, 1 ≤ r → r < p → ¬ IsTerm1 u r := fun r hr1 hrp htr =>
      Nat.not_lt.mpr (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1,
        hrp.le.trans hp.2.1⟩, htr⟩)) hrp
    obtain ⟨hp_odd, heven, hshift⟩ := isTerm1_prefix_frame u hp hmin
    have hgp := hgood 1 p hp.1 (Or.inl rfl) hp hmin
    obtain ⟨m, hm_pos, htake⟩ :=
      prefix_word_eq_encIntBin u hp hgp.1 hp_odd heven hgp.2.1 hgp.2.2
    by_cases hpend : p = u.length
    · refine ⟨[(m : ℤ)], List.cons_ne_nil _ _, by simp [hm_pos], ?_⟩
      rw [← List.take_of_length_le hpend.ge, htake, encIntList, encList_cons, encList_nil]
      simp
    · have hplt : p < u.length := lt_of_le_of_ne hp.2.1 hpend
      have hdrop_end : IsTerm1 (u.drop p) (u.drop p).length := by
        rw [List.length_drop, ← hshift u.length hplt le_rfl]
        exact hend
      obtain ⟨rest, _, hrest_pos, hrest_eq⟩ := ih (u.drop p).length (by simp; omega)
        (u.drop p) rfl (by simp; omega) hdrop_end (drop_good_of_prefix u hp hshift hgood)
      refine ⟨(m : ℤ) :: rest, List.cons_ne_nil _ _, fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact_mod_cast hm_pos
        · exact hrest_pos z hmem
      · rw [← List.take_append_drop p u, htake, hrest_eq, encIntList, encList_cons]

/-- `IsTerm1` characterization on `delimit w ++ rest`. -/
theorem isTerm1_delimit_append {w rest : List Bool} :
    ∀ p, IsTerm1 (delimit w ++ rest) p ↔
      p = (delimit w).length ∨
        ((delimit w).length < p ∧ IsTerm1 rest (p - (delimit w).length)) := by
  have hdw_len : (delimit w).length = 2 * w.length + 1 := length_delimit w
  have hdw_bit : ∀ r, 1 ≤ r → r ≤ (delimit w).length →
      uBit (delimit w ++ rest) r =
        if r - 1 = 2 * w.length then false
        else if (r - 1) % 2 = 0 then true else w.getD ((r - 1) / 2) false := fun r hr1 hrL => by
    rw [uBit_of_pos hr1 (by simp; omega), List.getElem_append_left (by omega)]
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn]
  have heven : ∀ r, 1 ≤ r → r < (delimit w).length → r % 2 = 1 →
      uBit (delimit w ++ rest) r = true := fun r hr1 hrL hodd => by
    rw [hdw_bit r hr1 hrL.le]
    simp [show r - 1 ≠ 2 * w.length by omega, show (r - 1) % 2 = 0 by omega]
  have hterm_dw : IsTerm1 (delimit w ++ rest) (delimit w).length := by
    obtain ⟨q, hq_lt, hqf, hbtw⟩ :=
      exists_last_false_uBit (delimit w ++ rest) (by omega : 1 ≤ (delimit w).length)
    have hq_even : q % 2 = 0 := by
      by_contra hq1
      exact Bool.noConfusion ((heven q (by omega) hq_lt (by omega)).symm.trans hqf)
    have hdw_end : uBit (delimit w ++ rest) (delimit w).length = false := by
      rw [hdw_bit (delimit w).length (by omega) le_rfl]
      simp [hdw_len]
    exact ⟨by omega, by simp, hdw_end, q, hq_lt, hqf, hbtw, by omega⟩
  have hno_early : ∀ r, 1 ≤ r → r < (delimit w).length → ¬ IsTerm1 (delimit w ++ rest) r := by
    intro r hr1 hrL ⟨_, _, hrf, q, hqr, hqf, _, hpar⟩
    have hq_even : q % 2 = 0 := by
      by_contra hq1
      exact absurd (heven q (by omega) (hqr.trans hrL) (by omega)) (by simp [hqf])
    exact absurd (heven r hr1 hrL (by omega)) (by simp [hrf])
  have hshift := (isTerm1_prefix_frame (delimit w ++ rest) hterm_dw hno_early).2.2
  intro p
  rcases lt_trichotomy p (delimit w).length with hlt | rfl | hgt
  · exact ⟨fun h => absurd h (hno_early p h.1 hlt), by rintro (h | ⟨h1, _⟩) <;> omega⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => hterm_dw⟩
  · have hdrop : (delimit w ++ rest).drop (delimit w).length = rest := List.drop_left' rfl
    refine ⟨fun h => Or.inr ⟨hgt, hdrop ▸ (hshift p hgt h.2.1).mp h⟩, ?_⟩
    rintro (h | ⟨_, hr⟩)
    · omega
    · have := hr.2.1
      rw [hshift p hgt (by rw [List.length_append]; omega), hdrop]
      exact hr

/-- Exact delimited bit encoding of `(2 : ℚ)`. -/
theorem delimit_encRat_two :
    delimit (encRat 2) =
      [true, true, true, false, true, true, true, false,
       true, true, true, true, true, false, true, true, false] := by
  have hbits : (2 : ℕ).bits = [false, true] := by decide
  simp only [encRat_apply, encRatData, encProd_apply, encIntBin_apply,
    show (2 : ℚ).num = 2 from rfl, show (2 : ℚ).den = 1 from rfl,
    show decide ((2 : ℤ) < 0) = false from rfl, show (2 : ℤ).natAbs = 2 from rfl,
    encNat_apply, hbits, show (1 : ℕ).bits = [true] from rfl, delimit_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]

/-- Exact delimited bit encoding of `(3 : ℚ)`. -/
theorem delimit_encRat_three :
    delimit (encRat 3) =
      [true, true, true, false, true, true, true, true,
       true, true, true, true, true, false, true, true, false] := by
  have hbits : (3 : ℕ).bits = [true, true] := by decide
  simp only [encRat_apply, encRatData, encProd_apply, encIntBin_apply,
    show (3 : ℚ).num = 3 from rfl, show (3 : ℚ).den = 1 from rfl,
    show decide ((3 : ℤ) < 0) = false from rfl, show (3 : ℤ).natAbs = 3 from rfl,
    encNat_apply, hbits, show (1 : ℕ).bits = [true] from rfl, delimit_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]

/-- Numerator and denominator of `(m : ℚ)⁻¹` for `0 < m`. -/
theorem rat_inv_natCast_num_den {m : ℕ} (hm : 0 < m) :
    ((m : ℚ)⁻¹).num = 1 ∧ ((m : ℚ)⁻¹).den = m := by
  let r : ℚ := ⟨1, m, hm.ne', Nat.coprime_one_left m⟩
  have hmul : r * (m : ℚ) = 1 := by
    rw [Rat.mul_def', Rat.mkRat_eq_divInt]
    change Rat.divInt (1 * (m : ℚ).num) (m * (m : ℚ).den) = 1
    simp only [Rat.num_natCast, Rat.den_natCast, one_mul, Rat.divInt_eq_div,
      Int.cast_natCast, Nat.cast_one, mul_one]
    exact div_self ((Nat.cast_ne_zero (R := ℚ)).mpr hm.ne')
  have hEq : (m : ℚ)⁻¹ = r := (eq_inv_of_mul_eq_one_left hmul).symm
  exact ⟨congrArg Rat.num hEq, congrArg Rat.den hEq⟩

/-- Bit `r` of `delimit (encRat ((m : ℚ)⁻¹))`. -/
@[expose] def invRatBit (m r : ℕ) : Bool :=
  if decide (r = 2 * m.size + 10) then false
  else if decide (r % 2 = 0) then true
  else if decide (r / 2 = 0) || decide (r / 2 = 2) || decide (r / 2 = 3) then true
  else if decide (r / 2 < 5) then false
  else m.testBit (r / 2 - 5)

end Cslib.Complexity.ContinuousTime
