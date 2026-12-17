/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphJacobian
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis

/-!
# Arithmetic circuits for the cleared graph cut equations

A cut row on a standard chart of the parse-table graph is cleared to a polynomial
`GraphCutAdvice.equation` in time and the original parameters
(`Cslib.Circuits.Arithmetic.ParseTable.GraphCutAdvice.eval_equation` gives its value).
Its only large part is one evaluation of the parse table `table m s n n (Fin.last s)` with the
parameters specialized and the variables set to powers of the compression base. This file
evaluates the whole equation by a division-free arithmetic circuit with polynomially many gates,
following the evaluator at the end of the proof of Proposition 17.2 of
[OpenAI2026HamiltonianPermanent]. The paper computes the powers of the base by binary powering
and bounds bit time. Here they are circuit constants and the bound counts gates.

The circuit evaluates the table recursion one degree at a time. Each entry of degree `d + 1` is
one sum over splits and pairs of slots of products of a parameter with two entries of smaller
degree, which are computed once and shared. This is the polynomial-size table recursion that
the paper takes from Lemma 16.1. The denominator, the numerators and the time variable then cost
a linear number of further gates.

## Main results

* `synthesis_eval₂Hom_table`: the parse table, with its parameters and variables read from
  available functions, costs `n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2))` arithmetic gates.
* `GraphCutAdvice.exists_circuit_eval_equation`: one arithmetic circuit of polynomial size
  evaluates the cleared equation of a cut row, with the parameters and the time variable read
  from any input wires.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 17.2, proof
  of Proposition 17.2, pp. 70–71][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Finset

variable {K : Type*} [CommRing K] {m s n N : ℕ}

/-- The parse-table entry of degree `d` at slot `g`, with each parameter `l` and each variable
`i` read from the functions `X l` and `Y i` of the input. -/
private noncomputable def tableValue (X : Param m s n → (Fin N → K) → K)
    (Y : Fin m → (Fin N → K) → K) (d : ℕ) (g : Fin (s + 1)) (x : Fin N → K) : K :=
  eval₂Hom (spec fun l => X l x) (fun i => Y i x) (table m s n d g)

private theorem tableValue_one (X : Param m s n → (Fin N → K) → K)
    (Y : Fin m → (Fin N → K) → K) (g : Fin (s + 1)) (x : Fin N → K) :
    tableValue X Y 1 g x = ∑ i, X (.inl (g, i)) x * Y i x := by
  simp [tableValue, table_one, spec]

private theorem tableValue_add_two (X : Param m s n → (Fin N → K) → K)
    (Y : Fin m → (Fin N → K) → K) (d : ℕ) (g : Fin (s + 1)) (x : Fin N → K) :
    tableValue X Y (d + 2) g x = ∑ p : Fin (d + 1) × Fin (s + 1) × Fin (s + 1),
      X (.inr (g, deg n (d + 2), deg n (p.1 + 1), p.2.1, p.2.2)) x *
        tableValue X Y (p.1 + 1) p.2.1 x * tableValue X Y (d + 1 - p.1) p.2.2 x := by
  simp [tableValue, table_add_two, spec, Fintype.sum_prod_type]

private def tablePrefix (X : Param m s n → (Fin N → K) → K) (Y : Fin m → (Fin N → K) → K)
    (d : ℕ) : Set ((Fin N → K) → K) :=
  {f | ∃ e ≤ d, ∃ g, f = tableValue X Y e g}

private theorem tableValue_mem_tablePrefix (X : Param m s n → (Fin N → K) → K)
    (Y : Fin m → (Fin N → K) → K) {e d : ℕ} (he : e ≤ d) (g : Fin (s + 1)) :
    tableValue X Y e g ∈ tablePrefix X Y d := ⟨e, he, g, rfl⟩

private theorem synthesis_tableValue_succ {S : Set ((Fin N → K) → K)}
    (X : Param m s n → (Fin N → K) → K) (Y : Fin m → (Fin N → K) → K)
    (hX : ∀ l, X l ∈ S) (hY : ∀ i, Y i ∈ S) (hz : (fun _ => 0) ∈ S) (d : ℕ) (hd : d + 1 ≤ n)
    (hprev : tablePrefix X Y d ⊆ S) (g : Fin (s + 1)) :
    Synthesis (arithInterpretation K) S {tableValue X Y (d + 1) g}
      (2 * m + 3 * n * (s + 1) ^ 2) := by
  cases d with
  | zero =>
    have h := Synthesis.arith_sum (constant := (id : K → K)) univ
      (fun i x => X (.inl (g, i)) x * Y i x) (fun _ : Fin m => 1) hz
      (fun i _ => Synthesis.arith_mul (hX (.inl (g, i))) (hY i))
    rw [Nat.zero_add, show tableValue X Y 1 g = fun x => ∑ i, X (.inl (g, i)) x * Y i x from
      funext (tableValue_one X Y g)]
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    rw [mul_comm m 2]
    exact Nat.le_add_right _ _
  | succ d =>
    let J := Fin (d + 1) × Fin (s + 1) × Fin (s + 1)
    let term (q : J) (x : Fin N → K) :=
      X (.inr (g, deg n (d + 2), deg n (q.1 + 1), q.2.1, q.2.2)) x *
        tableValue X Y (q.1 + 1) q.2.1 x * tableValue X Y (d + 1 - q.1) q.2.2 x
    have hterm (q : J) : Synthesis (arithInterpretation K) S {term q} 2 := by
      have hq := q.1.isLt
      have hleft := hprev (tableValue_mem_tablePrefix X Y (e := q.1 + 1) (by omega) q.2.1)
      have hright := hprev (tableValue_mem_tablePrefix X Y (e := d + 1 - q.1) (by omega) q.2.2)
      exact (Synthesis.arith_mul (constant := (id : K → K)) (hX _) hleft).trans
        (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hright))
    have h := Synthesis.arith_sum (constant := (id : K → K)) univ term
      (fun _ => 2) hz (fun q _ => hterm q)
    rw [show tableValue X Y (d + 1 + 1) g = fun x => ∑ q, term q x from
      funext (tableValue_add_two X Y d g)]
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.nsmul_eq_mul, J]
    calc
      _ = 3 * (d + 1) * (s + 1) ^ 2 := by ring
      _ ≤ 3 * n * (s + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := Nat.le_add_left _ _

private theorem synthesis_tablePrefix {S : Set ((Fin N → K) → K)}
    (X : Param m s n → (Fin N → K) → K) (Y : Fin m → (Fin N → K) → K)
    (hX : ∀ l, X l ∈ S) (hY : ∀ i, Y i ∈ S) (hz : (fun _ => 0) ∈ S) (d : ℕ) (hd : d ≤ n) :
    Synthesis (arithInterpretation K) S (tablePrefix X Y d)
      (d * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2))) := by
  induction d with
  | zero =>
    rw [Nat.zero_mul]
    apply Synthesis.of_subset
    rintro _ ⟨e, he, g, rfl⟩
    obtain rfl : e = 0 := Nat.eq_zero_of_le_zero he
    have ht : tableValue X Y 0 g = fun _ => 0 := by
      funext x
      rw [tableValue, table, map_zero]
    rw [ht]
    exact hz
  | succ d ih =>
    have hstep := Synthesis.family (I := arithInterpretation K)
      (tableValue X Y (d + 1)) (fun _ => 2 * m + 3 * n * (s + 1) ^ 2)
      (fun g => synthesis_tableValue_succ X Y (fun l => Set.mem_union_left _ (hX l))
        (fun i => Set.mem_union_left _ (hY i)) (Set.mem_union_left _ hz) d hd
        Set.subset_union_right g)
    have h := (ih (Nat.le_of_succ_le hd)).comp hstep
    refine h.mono Set.Subset.rfl ?_ ?_
    · rintro _ ⟨e, he, g, rfl⟩
      by_cases hle : e ≤ d
      · exact Set.mem_union_left _ (tableValue_mem_tablePrefix X Y hle g)
      · obtain rfl : e = d + 1 := by omega
        exact Set.mem_union_right _ ⟨g, rfl⟩
    · simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      rw [Nat.succ_mul d]

/-- The parse table of degree `n` at slot `g`, with each parameter `l` and each variable `i` set
to available functions `X l` and `Y i`, costs at most
`n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2))` arithmetic gates once zero is available. The
entries are built one degree at a time: each of the `s + 1` entries of degree `d + 1` is a sum,
over splits and pairs of slots, of a parameter times two shared entries of lower degree. -/
theorem synthesis_eval₂Hom_table {S : Set ((Fin N → K) → K)}
    (X : Param m s n → (Fin N → K) → K) (Y : Fin m → (Fin N → K) → K)
    (hX : ∀ l, X l ∈ S) (hY : ∀ i, Y i ∈ S) (hz : (fun _ => 0) ∈ S) (g : Fin (s + 1)) :
    Synthesis (arithInterpretation K) S
      {fun x => eval₂Hom (spec fun l => X l x) (fun i => Y i x) (table m s n n g)}
      (n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2))) :=
  (synthesis_tablePrefix X Y hX hY hz n le_rfl).mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr (tableValue_mem_tablePrefix X Y le_rfl g)) le_rfl

section CutEvaluator

variable {F : Type*} [Field F] [Fintype (DegreeIndex m n)]

private theorem synthesis_eval_equation (e : Option (Param m s n) → Fin N)
    (r : GraphCutAdvice (Param m s n) F) (j : Option (Param m s n)) (i : Param m s n) (v : F)
    {S : Set ((Fin N → F) → F)} (hx : inputs N ⊆ S) (hzero : (fun _ => 0) ∈ S)
    (hone : (fun _ => 1) ∈ S)
    (hT : (fun x => eval₂Hom (spec fun l => x (e (some l)))
      (fun l : Fin m => r.base ^ ((n + 1) ^ (l : ℕ))) (table m s n n (Fin.last s))) ∈ S) :
    Synthesis (arithInterpretation F) S
      {fun x => eval (x ∘ e) (r.equation j i v)} (3 * Fintype.card (Param m s n) + 12) := by
  let δ (x : Fin N → F) := j.elim 1 (x ∘ e ∘ some)
  let U (l : Param m s n) (x : Fin N → F) := if j = some l then 1 else x (e (some l))
  let Z (x : Fin N → F) := x (e none)
  have hδ : δ ∈ S := by
    cases j with
    | none => exact hone
    | some a => exact hx ⟨e (some a), rfl⟩
  have hU (l : Param m s n) : U l ∈ S := by
    by_cases h : j = some l
    · simpa [U, h] using hone
    · simpa [U, h] using hx ⟨e (some l), rfl⟩
  have hZ : Z ∈ S := hx ⟨e none, rfl⟩
  have hlinear : Synthesis (arithInterpretation F) S
      {fun x => ∑ l : Param m s n, r.linear l * U l x}
      (Fintype.card (Param m s n) * 3) := by
    change Synthesis (arithInterpretationWith F id) S {fun x => ∑ l, r.linear l * U l x}
      (Fintype.card (Param m s n) * (2 + 1))
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
      Synthesis.arith_sum (constant := id) univ (fun l x => r.linear l * U l x)
        (fun _ => 2) hzero (fun l _ =>
          (Synthesis.arith_const (constant := id) (r.linear l)).binary
            (Synthesis.of_mem (hU l)) .mul)
  have hmain := (Synthesis.of_mem hδ).binary
    ((Synthesis.of_mem hT).binary (Synthesis.arith_const (constant := id) (-r.offset)) .add) .mul
  have htail := (Synthesis.of_mem hZ).binary
    ((Synthesis.of_mem (hU i)).binary
      ((Synthesis.arith_const (constant := id) (-v)).binary (Synthesis.of_mem hδ) .mul) .add) .mul
  have hs := (hmain.binary hlinear .add).binary htail .add
  refine hs.mono Set.Subset.rfl ?_ (by omega)
  apply Set.singleton_subset_iff.mpr
  rw [Set.mem_singleton_iff]
  funext x
  have he : x ∘ e = fun o : Option (Param m s n) =>
      o.elim (Z x) (x ∘ e ∘ some) := by
    funext o
    cases o <;> rfl
  rw [he, GraphCutAdvice.eval_equation]
  simp [δ, U, Function.comp_def, sub_eq_add_neg]

/-- The cleared equation of a cut row, with time read from the input wire `e none` and each
parameter `l` from the wire `e (some l)`, is computed by a division-free arithmetic circuit.
It has `2 + m` constant gates for zero, one and the powers of the base, `(s + 1)` table entries
of each degree up to `n` with at most `2 * m + 3 * n * (s + 1) ^ 2` gates each, and a linear
number of gates for the denominator, the linear form and the time term. -/
theorem GraphCutAdvice.exists_circuit_eval_equation (e : Option (Param m s n) → Fin N)
    (r : GraphCutAdvice (Param m s n) F) (j : Option (Param m s n)) (i : Param m s n) (v : F) :
    ∃ c : Circuit (arithSignature F) N 1,
      c.Computes (arithInterpretation F) (single (fun x => eval (x ∘ e) (r.equation j i v))) ∧
      c.size ≤ 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) +
        (3 * Fintype.card (Param m s n) + 12) := by
  let Z : Set ((Fin N → F) → F) := {fun _ => 0}
  let U : Set ((Fin N → F) → F) := {fun _ => 1}
  let y (l : Fin m) := r.base ^ ((n + 1) ^ (l : ℕ))
  let Y := Set.range (fun l : Fin m => (fun _ : Fin N → F => y l))
  let S := inputs N ∪ ((Z ∪ U) ∪ Y)
  have hz : Synthesis (arithInterpretation F) (inputs N) Z 1 :=
    Synthesis.arith_const (constant := id) 0
  have hu : Synthesis (arithInterpretation F) (inputs N) U 1 :=
    Synthesis.arith_const (constant := id) 1
  have hy : Synthesis (arithInterpretation F) (inputs N) Y m := by
    simpa only [Y, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one] using
      Synthesis.family (I := arithInterpretation F) (fun l (_ : Fin N → F) => y l) (fun _ => 1)
        (fun l => Synthesis.arith_const (constant := id) (y l))
  have hx : inputs N ⊆ S := Set.subset_union_left
  have hz' : (fun _ : Fin N → F => 0) ∈ S :=
    Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl))
  have hu' : (fun _ : Fin N → F => 1) ∈ S :=
    Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl))
  have hy' (l : Fin m) : (fun _ : Fin N → F => y l) ∈ S :=
    Set.mem_union_right _ (Set.mem_union_right _ (show _ ∈ Y from ⟨l, rfl⟩))
  have htable := synthesis_eval₂Hom_table (fun l x => x (e (some l))) (fun l _ => y l)
    (fun l => hx ⟨e (some l), rfl⟩) hy' hz' (Fin.last s)
  have hh := ((hz.union hu).union hy).comp htable
  have hs := synthesis_eval_equation e r j i v (S := S ∪ {_})
    (hx.trans Set.subset_union_left) (Set.mem_union_left _ hz') (Set.mem_union_left _ hu')
    (Set.mem_union_right _ rfl)
  apply Synthesis.exists_circuit
  apply hh.trans
  simpa only [S, Set.union_assoc] using hs

end CutEvaluator

end Cslib.Circuits.Arithmetic.ParseTable
