/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBoundaryDescription
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Computability.WordRAM.Trace.ContiguousAdvice
import Mathlib.Tactic.FinCases

/-!
# The diagonal verifier input and its advice image

The verifier stores its program, a size header, the extra words, a seed index and
the signed column advice. A target index then completes each input. The same word
budget covers every target, including the two length headers in the graph advice.

## Main definitions

* `diagonalStore` puts the seed and both graph advice blocks after the extra words.
* `diagonalVerifierBudget` counts the program and the full input at a given size.

## Main results

* `polynomiallyBounded_diagonalVerifierBudget` lifts a polynomial allowance to the full input.
* `diagonalStore_split` locates the extra words, seed and graph advice in the serialization.
* `diagonalStore_inputs` produces ordered, word-sized advice writes whose memory agrees
  with the verifier input and is zero beyond it.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 14, 17 and 19][OpenAI2026HamiltonianPermanent]
-/

public noncomputable section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

open WordRAM WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open CartierRow Turing.MultiTapeTM

/-- Count the fixed verifier, normalized headers, public dimensions, both box indices,
and the actual cut and arithmetic data. Extra typed verifier words use their own budget. -/
@[expose] def diagonalVerifierBudget (length : ℕ) (extra : ℕ → ℕ) (M : ℕ) : ℕ :=
  5 * length + 15 + 2 * columnParameterBudget M + columnAdviceBudget M + extra M

/-- A polynomial allowance for the extra words gives a polynomial total budget. -/
@[fun_prop] theorem polynomiallyBounded_diagonalVerifierBudget (length : ℕ) {extra : ℕ → ℕ}
    (hExtra : PolynomiallyBounded extra) :
    PolynomiallyBounded (diagonalVerifierBudget length extra) := by
  unfold diagonalVerifierBudget
  fun_prop

/-- The verifier's stored instruction list, public size fields, extra words,
distinguished index, and effective graph advice. The generated initial advice writes
are outside the description that they install. -/
@[expose] def diagonalStore {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F) : Stored r v :=
  let seedWords := List.ofFn (indexWords param (Equiv.refl _) seed)
  let fixed := [n, R, s, v, H, a, L, words.length] ++ (words.map Fin.val ++ seedWords)
  ⟨program, [], fixed ++ graphColumnAdviceWords B e⟩

/-- The diagonal description stores its words, seed and graph advice after an eight-word
header following the program. -/
theorem diagonalStore_split {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F) :
    ∃ front : List ℕ, front.length = 3 + 4 * program.length + 8 ∧
      (diagonalStore n R s L program words param seed B e).serialize =
        front ++ (words.map Fin.val ++
          (List.ofFn (indexWords param (Equiv.refl _) seed) ++ graphColumnAdviceWords B e)) := by
  obtain ⟨front, size, split⟩ :=
    (diagonalStore n R s L program words param seed B e).serialize_split
  refine ⟨front ++ [n, R, s, v, H, a, L, words.length], ?_, ?_⟩
  · exact List.length_append .. ▸ size ▸ rfl
  · rw [split]
    simp only [diagonalStore, List.append_assoc]

/-- Every physical description word fits once its genuine fixed data, framed lengths,
and the source operands fit. The initial advice is external to this description. -/
private theorem Stored.description_fits {r v h a H : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Stored r v) (param : ι ≃ Fin h) (target : Index ι (Fin a) H)
    (hSize : Fits v D.serialize.length) (hSmall : 5 ≤ v)
    (hOperands : Fits v (maxOperand D.program))
    (hAdvice : D.advice = []) (hFixed : ∀ x ∈ D.fixed, Fits v x)
    (hIndex : 2 * H < 2 ^ v) (hBasis : a ≤ 2 ^ v) :
    ∀ x ∈ description D param target, Fits v x := by
  have hs : D.serialize.length = 3 + 4 * D.program.length + 2 * D.advice.length + D.fixed.length :=
    D.serialize_length
  have hp : ∀ x ∈ D.programWords, Fits v x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    let f := fields D.program[i.val / 4]?
    obtain ⟨ha, hb, hc⟩ := fields_fit_of_maxOperand hOperands (i.val / 4)
    let j : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    have ho : Fits v f.opcode :=
      (fields_opcode_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hSmall)
    have hWord (k : Fin 4) : Fits v (fieldWord f k) := by
      fin_cases k <;> first | exact ho | exact ha | exact hb | exact hc
    exact hWord j
  have ha : D.adviceWords = [] := by simp [Stored.adviceWords, hAdvice]
  simp only [description, Stored.serialize, ha, List.nil_append, List.forall_mem_append]
  refine ⟨⟨?_, hp, hFixed⟩, List.forall_mem_ofFn_iff.mpr ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hSize.of_le (by omega)
  · exact indexWords_fits param (Equiv.refl _) target v hIndex hBasis

/-- The two graph-advice headers fit with their whole input, and all subsequent
words are actual Boolean data. -/
private theorem graphColumnAdviceWords_fits {v p b : ℕ} {I F : Type} [Fintype I] [Field F]
    [Fact p.Prime] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) (e : GraphEvaluatorAdvice I F)
    (hLength : Fits v (graphColumnAdviceWords B e).length) :
    ∀ x ∈ graphColumnAdviceWords B e, Fits v x := by
  have hl := graphColumnAdviceWords_length B e
  have hOne : Fits v 1 := hLength.of_le (by omega)
  simp only [graphColumnAdviceWords, List.forall_mem_append, List.forall_mem_map]
  refine ⟨?_, (fun b _ => hOne.of_le (Bool.toNat_le b)),
    (fun b _ => hOne.of_le (Bool.toNat_le b))⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact hLength.of_le (by omega)

/-- The program and the complete input fit one budget. Each target admits a contiguous
advice image in the lower half of memory, with the same bounds and zero outside the input. -/
theorem diagonalStore_inputs
    {r v h a H M n R s L : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F]
    (program : List (Instruction .exact r)) (extra : ℕ → ℕ) (words : List (Fin (2 ^ v)))
    (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F)
    (hWords : words.length ≤ extra M) (hParam : h ≤ columnParameterBudget M)
    (hGraph : (graphColumnAdviceWords B e).length ≤ columnAdviceBudget M)
    (hBudget : 10 * diagonalVerifierBudget program.length extra M ≤ R)
    (hSizes : ∀ x ∈ [n, R, s, a, L], Fits v x)
    (hOp : Fits v (maxOperand program))
    (hH : 2 * H < 2 ^ v) :
    let store := diagonalStore n R s L program words param seed B e
    store.program.length + store.advice.length + store.fixed.length ≤
      diagonalVerifierBudget program.length extra M ∧
    ∀ target : Index ι (Fin a) H,
      let input := description store param target
      ∃ advice : List (Fin (2 ^ (v + 1)) × Fin (2 ^ v)),
        advice.length = input.length ∧
        program.length + advice.length ≤ diagonalVerifierBudget program.length extra M ∧
        10 * advice.length ≤ R ∧
        (∀ i ∈ advice, Fits v i.1.val) ∧
        (∀ x ∈ input, Fits v x) ∧
        advice.map (·.1.val) = List.range advice.length ∧
        advice.map (·.2.val) = input ∧
        Probe.adviceMemory advice = fun i => input[i]?.getD 0 := by
  intro store
  have hA := (hSizes a (by simp)).le
  let budget := diagonalVerifierBudget program.length extra M
  let seedWords := List.ofFn (indexWords param (Equiv.refl _) seed)
  let fixed := [n, R, s, v, H, a, L, words.length] ++ (words.map Fin.val ++ seedWords)
  have hFixedLength : store.fixed.length = 8 + words.length + (h + 2) +
      (graphColumnAdviceWords B e).length := by
    change (fixed ++ graphColumnAdviceWords B e).length = _
    simp only [fixed, seedWords, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_ofFn]
    omega
  have hStoreLen : store.serialize.length = 3 + 4 * program.length + store.fixed.length := by
    simpa [store, diagonalStore] using store.serialize_length
  have hCharge : program.length + (store.serialize.length + (h + 2)) ≤ budget := by
    unfold budget diagonalVerifierBudget
    omega
  have hRfit : Fits v R := hSizes R (by simp)
  have hSmall : 5 ≤ v := hRfit.lt_of_pow_le (k := 4) (by
    unfold diagonalVerifierBudget at hBudget
    omega)
  have hStoreFit : Fits v store.serialize.length := hRfit.of_le (by omega)
  have hHeader : ∀ x ∈ [n, R, s, v, H, a, L], Fits v x := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at hSizes ⊢
    obtain ⟨hn, hr, hs, rest⟩ := hSizes
    exact ⟨hn, hr, hs, Nat.lt_two_pow_self, (by omega : H < 2 ^ v), rest⟩
  have hf : ∀ x ∈ store.fixed, Fits v x := by
    refine List.forall_mem_append.mpr
      ⟨?_, graphColumnAdviceWords_fits B e (hRfit.of_le (by omega))⟩
    simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff]
    exact ⟨List.forall_mem_append.mpr
        ⟨hHeader, List.forall_mem_singleton.mpr (hRfit.of_le (by omega))⟩,
      fun i _ => i.isLt, indexWords_fits param (Equiv.refl _) seed v hH hA⟩
  refine ⟨?_, fun target => ?_⟩
  · change program.length + 0 + store.fixed.length ≤ budget
    omega
  intro input
  have hInputLength : input.length = store.serialize.length + (h + 2) := by
    simp only [input, description, List.length_append, List.length_ofFn]
  have hLen : Fits v input.length := hRfit.of_le (by omega)
  have hIn : ∀ x ∈ input, Fits v x :=
    Stored.description_fits store param target hStoreFit hSmall hOp
      rfl hf hH hA
  obtain ⟨advice, hLength, hAddr, hIdx, hVal, hMem⟩ :=
    (Probe.exists_range_advice_iff v input).mpr ⟨hLen.le, hIn⟩
  exact ⟨advice, hLength, by omega, by omega, hAddr, hIn, hIdx, hVal, hMem⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary
