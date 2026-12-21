/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.IPS
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
import CslibFrontier.Tactic.TotalDegree

/-!
# Polynomial Calculus and PCR simulate in linear `IPS` (`PC / PCR ≤ IPS_LIN`)

Every Polynomial Calculus (`PC`) proof `ls` from an input polynomial list `F` compiles directly,
line by line along its DAG structure, into a **linear-in-axioms Ideal Proof System (`IPS_LIN`)**
certificate (`Cslib.Logic.PL.IPS.IsLinearInAxioms`, where every supported monomial of `C(x, y)` has
total degree `1` in the axiom placeholder block `y`).

Because `PC` derivations may contain zero lines (which contribute `0` to `PC.size`), we first strip
all zero lines without increasing `PC.size` or `PC.degree`
(`Cslib.Logic.PL.PC.IsProof.exists_nonzero`), yielding a zero-free proof `ls'` whose line count
satisfies `ls'.length ≤ PC.size ls`. Compiling each axiom line to `1` placeholder input wire, each
variable multiplication to `1` input wire plus `1` multiplication gate (`2` nodes), and each scalar
linear combination `C a * p + C b * q` to `5` arithmetic gates (`2` constants, `2` multiplications,
`1` addition) adds at most `5` nodes per line and yields:

* **Direct line-count simulation (`Cslib.Logic.PL.IPS.exists_isLinearProof_of_pc_length`)**: over
  any commutative semiring `R`, every line `q ∈ ls` of a `PC.IsProof F ls` has a linear-in-axioms
  `IPS` proof `C` with `C.size ≤ 5 * ls.length` and `C.degree ≤ ls.length`.
* **Size-linear simulation (`Cslib.Logic.PL.IPS.RefutableInLinearSizeAndDegree.of_pc_size`)**: over
  any nontrivial commutative semiring `R`, every `PC` refutation of size at most `s` compiles into
  a linear-in-axioms `IPS` refutation of node size at most `5 * s` and formal degree at most `s`.
  Specializing `F` to the twin-variable PCR encoding `φ.toPCRPolys R` immediately gives the
  corresponding `PCR ≤ IPS_LIN` simulation for CNFs.

## Main definitions

* `Cslib.Logic.PL.IPS.IsLinearInAxioms`: every supported monomial of
  `P : MvPolynomial (V ⊕ Fin m) R` has total degree `1` in the axiom placeholders `Sum.inr`.
* `Cslib.Logic.PL.IPS.IsLinearProof`, `Cslib.Logic.PL.IPS.IsLinearRefutation`: linear-in-axioms
  `IPS` (`IPS_LIN`) proofs and refutations.
* `Cslib.Logic.PL.IPS.RefutableInLinearSize`,
  `Cslib.Logic.PL.IPS.RefutableInLinearSizeAndDegree`: `IPS_LIN` refutability with size and
  formal-degree budgets.

## Main results

* `Cslib.Logic.PL.PC.IsProof.exists_nonzero`: stripping zero lines from a `PC` proof gives a
  zero-free proof of length at most `PC.size ls`.
* `Cslib.Logic.PL.IPS.IsLinearInAxioms.substZero_eq_zero`: linearity in axiom placeholders implies
  `substZero P = 0`.
* `Cslib.Logic.PL.IPS.exists_isLinearProof_of_pc_length`: line-linear `PC ≤ IPS_LIN` DAG compiler.
* `Cslib.Logic.PL.IPS.RefutableInLinearSizeAndDegree.of_pc_size`: `PC / PCR ≤ IPS_LIN` simulation
  in `PC.size`.

## References

* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson,
  *Space Complexity in Propositional Calculus*][AlekhnovichBenSassonRazborovWigderson2002]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Cslib.Circuits

section ZeroFreePC

variable {V R : Type*} [CommSemiring R]

private theorem exists_nonzero_step {F ls : List (MvPolynomial V R)} {r : MvPolynomial V R}
    (ih : ∃ ls', PC.IsProof F ls' ∧ (∀ p ∈ ls, p ≠ 0 → p ∈ ls') ∧ (∀ p ∈ ls', p ≠ 0) ∧
      ls'.length ≤ PC.size ls ∧ PC.size ls' ≤ PC.size ls ∧ PC.degree ls' ≤ PC.degree ls)
    (hstep : ∀ ls', PC.IsProof F ls' → (∀ p ∈ ls, p ≠ 0 → p ∈ ls') → r ≠ 0 →
      PC.IsProof F (r :: ls')) :
    ∃ ls'', PC.IsProof F ls'' ∧
      (∀ p ∈ r :: ls, p ≠ 0 → p ∈ ls'') ∧
      (∀ p ∈ ls'', p ≠ 0) ∧
      ls''.length ≤ PC.size (r :: ls) ∧
      PC.size ls'' ≤ PC.size (r :: ls) ∧
      PC.degree ls'' ≤ PC.degree (r :: ls) := by
  obtain ⟨ls', hls', hmem, hnz, hlen, hsize, hdeg⟩ := ih
  by_cases hr0 : r = 0
  · exact ⟨ls', hls', by grind, hnz, hlen.trans (Nat.le_add_left _ _),
      hsize.trans (Nat.le_add_left _ _), hdeg.trans (le_max_right _ _)⟩
  · have := Finset.card_pos.2 (support_nonempty.2 hr0)
    exact ⟨r :: ls', hstep ls' hls' hmem hr0, by grind, by grind,
      by simp only [List.length_cons, PC.size_cons]; omega,
      Nat.add_le_add_left hsize _, max_le_max_left _ hdeg⟩

/-- Stripping zero lines from a Polynomial Calculus proof produces a zero-free proof containing
every nonzero line of the original proof, with length at most `PC.size ls` and neither size nor
degree increased. -/
theorem PC.IsProof.exists_nonzero {F ls : List (MvPolynomial V R)} (h : PC.IsProof F ls) :
    ∃ ls', PC.IsProof F ls' ∧
      (∀ p ∈ ls, p ≠ 0 → p ∈ ls') ∧
      (∀ p ∈ ls', p ≠ 0) ∧
      ls'.length ≤ PC.size ls ∧
      PC.size ls' ≤ PC.size ls ∧
      PC.degree ls' ≤ PC.degree ls := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp, le_rfl, le_rfl, le_rfl⟩
  | mem _ hp ih => exact exists_nonzero_step ih fun _ hls' _ _ => hls'.mem hp
  | @linear ls p q a b _ hp hq ih =>
    refine exists_nonzero_step ih fun _ hls' hmem hr0 => ?_
    by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0
    · simp [hp0, hq0] at hr0
    · simpa [hp0] using hls'.linear 0 b (hmem q hq hq0) (hmem q hq hq0)
    · simpa [hq0] using hls'.linear a 0 (hmem p hp hp0) (hmem p hp hp0)
    · exact hls'.linear a b (hmem p hp hp0) (hmem q hq hq0)
  | mulVar v _ hp ih =>
    exact exists_nonzero_step ih fun _ hls' hmem hr0 =>
      hls'.mulVar v (hmem _ hp fun h0 => hr0 (by simp [h0]))

end ZeroFreePC

namespace IPS

section LinearIPS

variable {V R : Type*} [CommSemiring R]

/-- A polynomial `P : MvPolynomial (V ⊕ Fin m) R` is **linear in the axiom placeholders
(`IPS_LIN`)** if every supported monomial of `P` has total degree `1` in the placeholder variables
`Sum.inr`. -/
@[expose] def IsLinearInAxioms {m : ℕ} (P : MvPolynomial (V ⊕ Fin m) R) : Prop :=
  ∀ d ∈ P.support, (∑ i : Fin m, d (Sum.inr i)) = 1

/-- Every polynomial linear in the axiom placeholders vanishes when all placeholders are set to
`0`. -/
theorem IsLinearInAxioms.substZero_eq_zero {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R}
    (hP : IsLinearInAxioms P) : substZero P = 0 := by
  classical
  rw [P.as_sum, substZero, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hP d hd).symm ▸ Nat.one_ne_zero)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod,
    Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [zero_pow hi]), mul_zero]

/-- The zero polynomial is vacuously linear in the axiom placeholders. -/
@[simp] theorem isLinearInAxioms_zero {m : ℕ} :
    IsLinearInAxioms (0 : MvPolynomial (V ⊕ Fin m) R) :=
  fun _ hd => by simp at hd

/-- A single placeholder variable `X (Sum.inr i)` is linear in the axiom placeholders. -/
theorem isLinearInAxioms_X_inr {m : ℕ} (i : Fin m) :
    IsLinearInAxioms (X (Sum.inr i) : MvPolynomial (V ⊕ Fin m) R) := by
  classical
  intro d hd
  rcases Finset.mem_singleton.1 (support_monomial_subset (a := (1 : R)) hd) with rfl
  simp [Finsupp.single_apply]

/-- Linearity in the axiom placeholders is closed under addition. -/
theorem IsLinearInAxioms.add {m : ℕ} {P Q : MvPolynomial (V ⊕ Fin m) R}
    (hP : IsLinearInAxioms P) (hQ : IsLinearInAxioms Q) : IsLinearInAxioms (P + Q) := by
  classical
  exact fun d hd => (Finset.mem_union.1 (support_add hd)).elim (hP d) (hQ d)

/-- Linearity in the axiom placeholders is closed under multiplying by any polynomial in the input
variables `V` alone (embedded via `rename Sum.inl`). -/
theorem IsLinearInAxioms.rename_inl_mul {m : ℕ} (p : MvPolynomial V R)
    {Q : MvPolynomial (V ⊕ Fin m) R} (hQ : IsLinearInAxioms Q) :
    IsLinearInAxioms (rename Sum.inl p * Q) := by
  classical
  intro d hd
  obtain ⟨_, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hd)
  obtain ⟨b, -, rfl⟩ :=
    Finset.mem_image.1 (by rwa [support_rename_of_injective Sum.inl_injective] at he₁)
  have hinr (i : Fin m) :=
    Finsupp.mapDomain_of_notMem_range (f := (Sum.inl : V → V ⊕ Fin m)) b (Sum.inr i)
      fun ⟨_, h⟩ => nomatch h
  simpa [add_apply, hinr] using hQ e₂ he₂

/-- Linearity in the axiom placeholders is closed under scalar multiplication `C a * Q`. -/
theorem IsLinearInAxioms.C_mul {m : ℕ} (a : R) {Q : MvPolynomial (V ⊕ Fin m) R}
    (hQ : IsLinearInAxioms Q) : IsLinearInAxioms (C a * Q) := by
  simpa using hQ.rename_inl_mul (C a)

/-- Linearity in the axiom placeholders is closed under multiplication by an input variable
`X (Sum.inl v)`. -/
theorem IsLinearInAxioms.X_inl_mul {m : ℕ} (v : V) {Q : MvPolynomial (V ⊕ Fin m) R}
    (hQ : IsLinearInAxioms Q) : IsLinearInAxioms (X (Sum.inl v) * Q) := by
  simpa using hQ.rename_inl_mul (X v)

/-- A **linear `IPS` (`IPS_LIN`) proof** of `q` from `F`: an `IPS` proof whose circuit polynomial
is linear in the axiom placeholders. -/
@[expose] def IsLinearProof (F : List (MvPolynomial V R)) (C : Certificate V R F.length)
    (q : MvPolynomial V R) : Prop :=
  IsProof F C q ∧ IsLinearInAxioms C.poly

/-- A **linear `IPS` (`IPS_LIN`) refutation** of `F`. -/
@[expose] def IsLinearRefutation (F : List (MvPolynomial V R)) (C : Certificate V R F.length) :
    Prop :=
  IsLinearProof F C 1

/-- `F` has a linear-in-axioms `IPS` (`IPS_LIN`) refutation of circuit node size at most `s`. -/
@[expose] def RefutableInLinearSize (F : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ C, IsLinearRefutation F C ∧ C.size ≤ s

/-- `F` has a linear-in-axioms `IPS` (`IPS_LIN`) refutation of node size at most `s` and formal
degree at most `d`. -/
@[expose] def RefutableInLinearSizeAndDegree (F : List (MvPolynomial V R)) (s d : ℕ) : Prop :=
  ∃ C, IsLinearRefutation F C ∧ C.size ≤ s ∧ C.degree ≤ d

/-- Raising the size budget preserves `IPS.RefutableInLinearSize`. -/
theorem RefutableInLinearSize.mono {F : List (MvPolynomial V R)} {s t : ℕ}
    (h : RefutableInLinearSize F s) (hst : s ≤ t) : RefutableInLinearSize F t :=
  h.imp fun _ ⟨hC, hs⟩ => ⟨hC, hs.trans hst⟩

/-- Forgetting linearity gives `IPS.RefutableInSize`. -/
theorem RefutableInLinearSize.refutableInSize {F : List (MvPolynomial V R)} {s : ℕ}
    (h : RefutableInLinearSize F s) : RefutableInSize F s :=
  h.imp fun _ ⟨hC, hs⟩ => ⟨hC.1, hs⟩

/-- Raising the size and degree budgets preserves `IPS.RefutableInLinearSizeAndDegree`. -/
theorem RefutableInLinearSizeAndDegree.mono {F : List (MvPolynomial V R)} {s s' d d' : ℕ}
    (h : RefutableInLinearSizeAndDegree F s d) (hs : s ≤ s') (hd : d ≤ d') :
    RefutableInLinearSizeAndDegree F s' d' :=
  h.imp fun _ ⟨hC, hCs, hCd⟩ => ⟨hC, hCs.trans hs, hCd.trans hd⟩

/-- Forgetting the degree bound gives `IPS.RefutableInLinearSize`. -/
theorem RefutableInLinearSizeAndDegree.refutableInLinearSize {F : List (MvPolynomial V R)}
    {s d : ℕ} (h : RefutableInLinearSizeAndDegree F s d) : RefutableInLinearSize F s :=
  h.imp fun _ ⟨hC, hs, _⟩ => ⟨hC, hs⟩

/-- Forgetting linearity gives `IPS.RefutableInSizeAndDegree`. -/
theorem RefutableInLinearSizeAndDegree.refutableInSizeAndDegree {F : List (MvPolynomial V R)}
    {s d : ℕ} (h : RefutableInLinearSizeAndDegree F s d) : RefutableInSizeAndDegree F s d :=
  h.imp fun _ ⟨hC, hs, hd⟩ => ⟨hC.1, hs, hd⟩

/-! ### Direct DAG compilation of `PC` proofs into `IPS_LIN` certificates -/

private theorem trace_mapInputs_snoc {σ : Signature} {n g : ℕ} {α U : Type*}
    (p : Program σ n g) (I : Interpretation σ U) (f : α → U) (wire : Fin n → α) (u : α)
    (w : Wire n g) :
    (p.mapInputs Fin.castSucc).trace I (f ∘ Fin.snoc wire u) (w.mapInputs Fin.castSucc) =
      p.trace I (f ∘ wire) w := by
  cases w <;>
    simp [Program.gateFunction, Program.eval_mapInputs, Function.comp_def, Fin.snoc_castSucc]

private def scaleProg {n g : ℕ} (p : Program (arithSignature R) n g) (a : R) (w : Wire n g) :
    Program (arithSignature R) n (g + 2) :=
  (p.gate ⟨.const a, Fin.elim0⟩).gate ⟨.mul, ![.gate (Fin.last g), w.castSucc]⟩

private theorem trace_scaleProg_last {m n g : ℕ} (p : Program (arithSignature R) n g) (a : R)
    (w : Wire n g) (x : Fin n → MvPolynomial (V ⊕ Fin m) R) :
    (scaleProg p a w).trace (arithInterpretationWith R C) x (.gate (Fin.last (g + 1))) =
      C a * p.trace (arithInterpretationWith R C) x w := by
  simp only [scaleProg, Program.trace_gate_last, arithInterpretationWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, Program.trace_gate_castSucc]

private theorem trace_scaleProg_castSucc {m n g : ℕ} (p : Program (arithSignature R) n g) (a : R)
    (w u : Wire n g) (x : Fin n → MvPolynomial (V ⊕ Fin m) R) :
    (scaleProg p a w).trace (arithInterpretationWith R C) x u.castSucc.castSucc =
      p.trace (arithInterpretationWith R C) x u := by
  simp [scaleProg]

/-- Compilation invariant for a `PC` derivation `ls` from `F`: a shared arithmetic program with
total node count `n + g ≤ 5 * ls.length` exposing a linear-in-axioms lift of every line of `ls`
of formal degree at most `ls.length`. -/
private def CompiledPC (F ls : List (MvPolynomial V R)) : Prop :=
  ∃ (n g : ℕ) (wire : Fin n → V ⊕ Fin F.length) (p : Program (arithSignature R) n g),
    n + g ≤ 5 * ls.length ∧
    ∀ q ∈ ls, ∃ w : Wire n g,
      let Q := p.trace (arithInterpretationWith R C) (X ∘ wire) w
      IsLinearInAxioms Q ∧ substAxioms F Q = q ∧ Q.totalDegree ≤ ls.length

private theorem CompiledPC.cons {F ls : List (MvPolynomial V R)} {n n' g g' : ℕ}
    {wire : Fin n → V ⊕ Fin F.length} (wire' : Fin n' → V ⊕ Fin F.length)
    {p : Program (arithSignature R) n g} (p' : Program (arithSignature R) n' g')
    {r : MvPolynomial V R} {Qnew : MvPolynomial (V ⊕ Fin F.length) R}
    (wnew : Wire n' g') (lift : Wire n g → Wire n' g')
    (hsize : n + g ≤ 5 * ls.length)
    (hinv : ∀ q ∈ ls, ∃ w : Wire n g,
      let Q := p.trace (arithInterpretationWith R C) (X ∘ wire) w
      IsLinearInAxioms Q ∧ substAxioms F Q = q ∧ Q.totalDegree ≤ ls.length)
    (hadd : n' + g' ≤ n + g + 5)
    (hlift : ∀ w, p'.trace (arithInterpretationWith R C) (X ∘ wire') (lift w) =
      p.trace (arithInterpretationWith R C) (X ∘ wire) w)
    (htr : p'.trace (arithInterpretationWith R C) (X ∘ wire') wnew = Qnew)
    (hlin : IsLinearInAxioms Qnew) (hsub : substAxioms F Qnew = r)
    (hdeg : Qnew.totalDegree ≤ ls.length + 1) :
    CompiledPC F (r :: ls) := by
  refine ⟨n', g', wire', p', by simp only [List.length_cons]; omega, fun q hq => ?_⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨wnew, htr.symm ▸ ⟨hlin, hsub, hdeg⟩⟩
  · obtain ⟨w, h⟩ := hinv q hq
    exact ⟨lift w, (hlift w).symm ▸ ⟨h.1, h.2.1, h.2.2.trans (Nat.le_succ _)⟩⟩

private theorem pc_compile_program {F ls : List (MvPolynomial V R)} (h : PC.IsProof F ls) :
    CompiledPC F ls := by
  induction h with
  | nil => exact ⟨0, 0, Fin.elim0, .empty, le_rfl, fun _ h => nomatch h⟩
  | mem _ hq ih =>
    obtain ⟨n, g, wire, p, hsize, hinv⟩ := ih
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hq
    exact CompiledPC.cons (Fin.snoc wire (Sum.inr idx)) (p.mapInputs Fin.castSucc)
      (.input (Fin.last n)) (Wire.mapInputs Fin.castSucc) hsize hinv (by omega)
      (trace_mapInputs_snoc p _ X wire _) (by simp [Fin.snoc_last])
      (isLinearInAxioms_X_inr idx) (substAxioms_X_inr F idx) (by total_degree)
  | linear a b _ hq₁ hq₂ ih =>
    obtain ⟨n, g, wire, p, hsize, hinv⟩ := ih
    obtain ⟨w₁, hlin₁, hsub₁, hdeg₁⟩ := hinv _ hq₁
    obtain ⟨w₂, hlin₂, hsub₂, hdeg₂⟩ := hinv _ hq₂
    let p₁ := scaleProg p a w₁
    let p₂ := scaleProg p₁ b w₂.castSucc.castSucc
    let p₃ := p₂.gate
      ⟨.add, ![(Wire.gate (Fin.last (g + 1))).castSucc.castSucc, .gate (Fin.last (g + 3))]⟩
    exact CompiledPC.cons wire p₃ (.gate (Fin.last (g + 4)))
      (fun w => w.castSucc.castSucc.castSucc.castSucc.castSucc) hsize hinv (by omega)
      (fun _ => by simp [p₃, p₂, p₁, trace_scaleProg_castSucc])
      (by simp only [p₃, p₂, p₁, Program.trace_gate_last, arithInterpretationWith,
        Matrix.cons_val_zero, Matrix.cons_val_one, trace_scaleProg_last, trace_scaleProg_castSucc])
      ((hlin₁.C_mul a).add (hlin₂.C_mul b))
      (by simpa only [substAxioms, map_add, map_mul, aeval_C, algebraMap_eq] using
        congrArg₂ (fun x y => C a * x + C b * y) hsub₁ hsub₂)
      (by total_degree)
  | mulVar v _ hq ih =>
    obtain ⟨n, g, wire, p, hsize, hinv⟩ := ih
    obtain ⟨w₁, hlin₁, hsub₁, hdeg₁⟩ := hinv _ hq
    let p₂ := (p.mapInputs Fin.castSucc).gate
      ⟨.mul, ![.input (Fin.last n), w₁.mapInputs Fin.castSucc]⟩
    exact CompiledPC.cons (Fin.snoc wire (Sum.inl v)) p₂ (.gate (Fin.last g))
      (fun w => (w.mapInputs Fin.castSucc).castSucc) hsize hinv (by omega)
      (fun _ => by simp [p₂, trace_mapInputs_snoc])
      (by simp only [p₂, Program.trace_gate_last, arithInterpretationWith, Matrix.cons_val_zero,
        Matrix.cons_val_one, Program.trace_input, Function.comp_apply, Fin.snoc_last,
        trace_mapInputs_snoc])
      (hlin₁.X_inl_mul v)
      (by simpa only [substAxioms, map_mul, aeval_X, Sum.elim_inl] using congrArg (X v * ·) hsub₁)
      (by total_degree)

/-- **Line-linear `PC ≤ IPS_LIN` DAG simulation**: over any commutative semiring `R`, every line
`q ∈ ls` of a Polynomial Calculus proof `PC.IsProof F ls` compiles into a linear-in-axioms `IPS`
certificate `C` of `q` from `F` with `C.size ≤ 5 * ls.length` and `C.degree ≤ ls.length`. -/
theorem exists_isLinearProof_of_pc_length {F ls : List (MvPolynomial V R)} (h : PC.IsProof F ls)
    {q : MvPolynomial V R} (hq : q ∈ ls) :
    ∃ C : Certificate V R F.length,
      IsLinearProof F C q ∧ C.size ≤ 5 * ls.length ∧ C.degree ≤ ls.length := by
  obtain ⟨n, g, wire, p, hsize, hinv⟩ := pc_compile_program h
  obtain ⟨w, hlin, hsub, hdeg⟩ := hinv q hq
  let cert : Certificate V R F.length := ⟨n, wire, ⟨p, fun _ => w⟩⟩
  have hpoly : cert.poly = p.trace (arithInterpretationWith R C) (X ∘ wire) w :=
    Circuit.rename_polynomial cert.circuit wire 0
  exact ⟨cert, ⟨⟨hpoly ▸ hlin.substZero_eq_zero, hpoly ▸ hsub⟩, hpoly ▸ hlin⟩, hsize,
    show cert.poly.totalDegree ≤ ls.length from hpoly ▸ hdeg⟩

/-- **`PC / PCR ≤ IPS_LIN` simulation (size and degree)** [GrochowPitassi2018]: over any nontrivial
commutative semiring `R`, every Polynomial Calculus refutation of `F` of size at most `s` compiles
into a linear-in-axioms `IPS` refutation of node size at most `5 * s` and formal degree at most `s`.
Specializing `F` to `φ.toPCRPolys R` directly yields the twin-variable `PCR ≤ IPS_LIN` simulation
for CNFs. -/
theorem RefutableInLinearSizeAndDegree.of_pc_size [Nontrivial R] {F : List (MvPolynomial V R)}
    {s : ℕ} (h : PC.RefutableInSize F s) :
    RefutableInLinearSizeAndDegree F (5 * s) s := by
  obtain ⟨ls, hls, h1, hs⟩ := h
  obtain ⟨ls', hls', hmem, -, hlen, -, -⟩ := hls.exists_nonzero
  obtain ⟨C, hC, hCs, hCd⟩ := exists_isLinearProof_of_pc_length hls' (hmem 1 h1 one_ne_zero)
  exact ⟨C, hC, hCs.trans (Nat.mul_le_mul_left 5 (hlen.trans hs)), hCd.trans (hlen.trans hs)⟩

end LinearIPS

end IPS

end Cslib.Logic.PL
