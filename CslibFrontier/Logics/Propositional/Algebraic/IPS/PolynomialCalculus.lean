/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.IPS
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
import CslibFrontier.Computability.Circuit.Program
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

private theorem exists_nonzero_step {F ls ls' : List (MvPolynomial V R)} {r : MvPolynomial V R}
    (hls' : PC.IsProof F ls') (hmem : ∀ p ∈ ls, p ≠ 0 → p ∈ ls') (hnz : ∀ p ∈ ls', p ≠ 0)
    (hlen : ls'.length ≤ PC.size ls) (hsize : PC.size ls' ≤ PC.size ls)
    (hdeg : PC.degree ls' ≤ PC.degree ls)
    (hstep : r ≠ 0 → PC.IsProof F (r :: ls')) :
    ∃ ls'', PC.IsProof F ls'' ∧
      (∀ p ∈ r :: ls, p ≠ 0 → p ∈ ls'') ∧
      (∀ p ∈ ls'', p ≠ 0) ∧
      ls''.length ≤ PC.size (r :: ls) ∧
      PC.size ls'' ≤ PC.size (r :: ls) ∧
      PC.degree ls'' ≤ PC.degree (r :: ls) := by
  by_cases hr0 : r = 0
  · refine ⟨ls', hls', fun u hu hu0 => ?_, hnz, hlen.trans (by simp), hsize.trans (by simp),
      hdeg.trans (by simp)⟩
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact absurd hr0 hu0
    · exact hmem u hu' hu0
  · have hpos : 1 ≤ r.support.card :=
      Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hr0)
    refine ⟨r :: ls', hstep hr0, fun u hu hu0 => ?_, fun u hu => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem u hu' hu0)
    · rcases List.mem_cons.1 hu with rfl | hu'
      · exact hr0
      · exact hnz u hu'
    · simp only [List.length_cons, PC.size_cons]
      omega
    · simp only [PC.size_cons]
      omega
    · simp only [PC.degree_cons]
      exact max_le_max_left _ hdeg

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
  | nil =>
    exact ⟨[], .nil, fun _ hp => by simp at hp, fun _ hp => by simp at hp,
      le_rfl, le_rfl, le_rfl⟩
  | @mem ls p _ hp ih =>
    obtain ⟨ls', hls', hmem, hnz, hlen, hsize, hdeg⟩ := ih
    exact exists_nonzero_step hls' hmem hnz hlen hsize hdeg fun _ => hls'.mem hp
  | @linear ls p q a b _ hp hq ih =>
    obtain ⟨ls', hls', hmem, hnz, hlen, hsize, hdeg⟩ := ih
    refine exists_nonzero_step hls' hmem hnz hlen hsize hdeg fun hr0 => ?_
    by_cases hp0 : p = 0
    · by_cases hq0 : q = 0
      · exact absurd (by simp [hp0, hq0]) hr0
      · have hrq : C a * p + C b * q = C 0 * q + C b * q := by simp [hp0]
        rw [hrq]
        exact hls'.linear 0 b (hmem q hq hq0) (hmem q hq hq0)
    · by_cases hq0 : q = 0
      · have hrp : C a * p + C b * q = C a * p + C 0 * p := by simp [hq0]
        rw [hrp]
        exact hls'.linear a 0 (hmem p hp hp0) (hmem p hp hp0)
      · exact hls'.linear a b (hmem p hp hp0) (hmem q hq hq0)
  | @mulVar ls p v _ hp ih =>
    obtain ⟨ls', hls', hmem, hnz, hlen, hsize, hdeg⟩ := ih
    refine exists_nonzero_step hls' hmem hnz hlen hsize hdeg fun hr0 => ?_
    have hp0 : p ≠ 0 := fun h0 => hr0 (by simp [h0])
    exact hls'.mulVar v (hmem p hp hp0)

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
  have hsum := hP d hd
  have hex : ∃ i : Fin m, d (Sum.inr i) ≠ 0 := by
    by_contra! hall
    have : (∑ i : Fin m, d (Sum.inr i)) = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨i, hi⟩ := hex
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hmem : (Sum.inr i : V ⊕ Fin m) ∈ d.support := Finsupp.mem_support_iff.2 hi
  have hzero : (∏ x ∈ d.support, (Sum.elim X (0 : Fin m → MvPolynomial V R) x) ^ d x) = 0 :=
    Finset.prod_eq_zero hmem (by simp [zero_pow hi])
  rw [hzero, mul_zero]

/-- The zero polynomial is vacuously linear in the axiom placeholders. -/
@[simp] theorem isLinearInAxioms_zero {m : ℕ} :
    IsLinearInAxioms (0 : MvPolynomial (V ⊕ Fin m) R) := fun _ hd => by
  simp at hd

/-- A single placeholder variable `X (Sum.inr i)` is linear in the axiom placeholders. -/
theorem isLinearInAxioms_X_inr {m : ℕ} (i : Fin m) :
    IsLinearInAxioms (X (Sum.inr i) : MvPolynomial (V ⊕ Fin m) R) := by
  classical
  intro d hd
  have hd_eq : d = Finsupp.single (Sum.inr i) 1 :=
    Finset.mem_singleton.1
      (support_monomial_subset (s := Finsupp.single (Sum.inr i : V ⊕ Fin m) 1) (a := (1 : R)) hd)
  subst hd_eq
  simp [Finsupp.single_apply]

/-- Linearity in the axiom placeholders is closed under addition. -/
theorem IsLinearInAxioms.add {m : ℕ} {P Q : MvPolynomial (V ⊕ Fin m) R}
    (hP : IsLinearInAxioms P) (hQ : IsLinearInAxioms Q) : IsLinearInAxioms (P + Q) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact hP d h
  · exact hQ d h

/-- Linearity in the axiom placeholders is closed under multiplying by any polynomial in the input
variables `V` alone (embedded via `rename Sum.inl`). -/
theorem IsLinearInAxioms.rename_inl_mul {m : ℕ} (p : MvPolynomial V R)
    {Q : MvPolynomial (V ⊕ Fin m) R} (hQ : IsLinearInAxioms Q) :
    IsLinearInAxioms (rename Sum.inl p * Q) := by
  classical
  intro d hd
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hd)
  rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at he₁
  obtain ⟨b, -, rfl⟩ := he₁
  have hinr (i : Fin m) :
      Finsupp.mapDomain (Sum.inl : V → V ⊕ Fin m) b (Sum.inr i) = 0 :=
    Finsupp.mapDomain_of_notMem_range b (Sum.inr i) fun ⟨_, h⟩ => nomatch h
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
  let ⟨C, hC, hs⟩ := h
  ⟨C, hC, hs.trans hst⟩

/-- Forgetting linearity gives `IPS.RefutableInSize`. -/
theorem RefutableInLinearSize.refutableInSize {F : List (MvPolynomial V R)} {s : ℕ}
    (h : RefutableInLinearSize F s) : RefutableInSize F s :=
  let ⟨C, hC, hs⟩ := h
  ⟨C, hC.1, hs⟩

/-- Raising the size and degree budgets preserves `IPS.RefutableInLinearSizeAndDegree`. -/
theorem RefutableInLinearSizeAndDegree.mono {F : List (MvPolynomial V R)} {s s' d d' : ℕ}
    (h : RefutableInLinearSizeAndDegree F s d) (hs : s ≤ s') (hd : d ≤ d') :
    RefutableInLinearSizeAndDegree F s' d' :=
  let ⟨C, hC, hCs, hCd⟩ := h
  ⟨C, hC, hCs.trans hs, hCd.trans hd⟩

/-- Forgetting the degree bound gives `IPS.RefutableInLinearSize`. -/
theorem RefutableInLinearSizeAndDegree.refutableInLinearSize {F : List (MvPolynomial V R)}
    {s d : ℕ} (h : RefutableInLinearSizeAndDegree F s d) : RefutableInLinearSize F s :=
  let ⟨C, hC, hs, _⟩ := h
  ⟨C, hC, hs⟩

/-- Forgetting linearity gives `IPS.RefutableInSizeAndDegree`. -/
theorem RefutableInLinearSizeAndDegree.refutableInSizeAndDegree {F : List (MvPolynomial V R)}
    {s d : ℕ} (h : RefutableInLinearSizeAndDegree F s d) : RefutableInSizeAndDegree F s d :=
  let ⟨C, hC, hs, hd⟩ := h
  ⟨C, hC.1, hs, hd⟩

/-! ### Direct DAG compilation of `PC` proofs into `IPS_LIN` certificates -/

private theorem trace_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) {U : Type*} (I : Interpretation σ U) (x : Fin n' → U) (w : Wire n g) :
    (p.mapInputs f).trace I x (w.mapInputs f) = p.trace I (x ∘ f) w := by
  cases w with
  | input i => rfl
  | gate k =>
    simp only [Wire.mapInputs_gate, Program.trace_gateWire, Program.gateFunction,
      Program.eval_mapInputs]

private theorem trace_mapInputs_snoc {σ : Signature} {n g : ℕ} {α U : Type*}
    (p : Program σ n g) (I : Interpretation σ U) (f : α → U) (wire : Fin n → α) (u : α)
    (w : Wire n g) :
    (p.mapInputs Fin.castSucc).trace I (f ∘ Fin.snoc wire u) (w.mapInputs Fin.castSucc) =
      p.trace I (f ∘ wire) w := by
  rw [trace_mapInputs]
  congr 1
  funext i
  simp [Fin.snoc_castSucc]

/-- Compilation invariant for a `PC` derivation `ls` from `F`: a shared arithmetic program with
total node count `n + g ≤ 5 * ls.length` exposing a linear-in-axioms lift of every line of `ls`
of formal degree at most `ls.length`. -/
private def CompiledPC (F ls : List (MvPolynomial V R)) : Prop :=
  ∃ (n g : ℕ) (wire : Fin n → V ⊕ Fin F.length) (p : Program (arithSignature R) n g)
    (out : Fin ls.length → Wire n g),
    n + g ≤ 5 * ls.length ∧
    ∀ k : Fin ls.length,
      let Q := p.trace (arithInterpretationWith R C) (X ∘ wire) (out k)
      IsLinearInAxioms Q ∧ substAxioms F Q = ls.get k ∧ Q.totalDegree ≤ ls.length

private theorem compiledPC_mem {F ls : List (MvPolynomial V R)} {q : MvPolynomial V R}
    (ih : CompiledPC F ls) (hq : q ∈ F) : CompiledPC F (q :: ls) := by
  obtain ⟨n, g, wire, p, out, hsize, hinv⟩ := ih
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hq
  let out' : Fin (q :: ls).length → Wire (n + 1) g :=
    Fin.cases (.input (Fin.last n)) (fun k => (out k).mapInputs Fin.castSucc)
  refine ⟨n + 1, g, Fin.snoc wire (Sum.inr idx), p.mapInputs Fin.castSucc, out', ?_, fun k => ?_⟩
  · rw [List.length_cons]
    omega
  refine Fin.cases ?_ (fun k' => ?_) k
  · dsimp only [out', Fin.cases_zero]
    rw [Program.trace_input, Function.comp_apply, Fin.snoc_last]
    refine ⟨isLinearInAxioms_X_inr idx, ?_, by total_degree⟩
    simpa using hidx
  · dsimp only [out', Fin.cases_succ]
    rw [trace_mapInputs_snoc]
    obtain ⟨hlin, hsub, hdeg⟩ := hinv k'
    exact ⟨hlin, hsub, hdeg.trans (Nat.le_succ _)⟩

private theorem compiledPC_linear {F ls : List (MvPolynomial V R)} {q₁ q₂ : MvPolynomial V R}
    (a b : R) (ih : CompiledPC F ls) (hq₁ : q₁ ∈ ls) (hq₂ : q₂ ∈ ls) :
    CompiledPC F ((C a * q₁ + C b * q₂) :: ls) := by
  obtain ⟨n, g, wire, p, out, hsize, hinv⟩ := ih
  set I : Interpretation (arithSignature R) (MvPolynomial (V ⊕ Fin F.length) R) :=
    arithInterpretationWith R C
  obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.1 hq₁
  obtain ⟨k₂, hk₂⟩ := List.mem_iff_get.1 hq₂
  let p₁ := p.gate ⟨.const a, Fin.elim0⟩
  let wa : Wire n (g + 1) := .gate (Fin.last g)
  let p₂ := p₁.gate ⟨.mul, ![wa, (out k₁).castSucc]⟩
  let wmul₁ : Wire n (g + 2) := .gate (Fin.last (g + 1))
  let p₃ := p₂.gate ⟨.const b, Fin.elim0⟩
  let wb : Wire n (g + 3) := .gate (Fin.last (g + 2))
  let p₄ := p₃.gate ⟨.mul, ![wb, (out k₂).castSucc.castSucc.castSucc]⟩
  let wmul₂ : Wire n (g + 4) := .gate (Fin.last (g + 3))
  let p₅ := p₄.gate ⟨.add, ![wmul₁.castSucc.castSucc, wmul₂]⟩
  let liftWire (w : Wire n g) : Wire n (g + 5) :=
    w.castSucc.castSucc.castSucc.castSucc.castSucc
  have htr_lift (w : Wire n g) :
      p₅.trace I (X ∘ wire) (liftWire w) = p.trace I (X ∘ wire) w := by
    simp only [liftWire, p₅, p₄, p₃, p₂, p₁, Program.trace_gate_castSucc]
  have htr_new :
      p₅.trace I (X ∘ wire) (.gate (Fin.last (g + 4))) =
        C a * p.trace I (X ∘ wire) (out k₁) + C b * p.trace I (X ∘ wire) (out k₂) := by
    have ha : p₁.trace I (X ∘ wire) wa = C a := by
      simp [p₁, wa, I, Line.eval, arithInterpretationWith]
    have hmul₁ : p₂.trace I (X ∘ wire) wmul₁ = C a * p.trace I (X ∘ wire) (out k₁) := by
      simp only [p₂, wmul₁, Program.trace_gate_last, I, arithInterpretationWith,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ha,
        Program.trace_gate_castSucc, p₁]
    have hb : p₃.trace I (X ∘ wire) wb = C b := by
      simp [p₃, wb, I, Line.eval, arithInterpretationWith]
    have hmul₂ : p₄.trace I (X ∘ wire) wmul₂ = C b * p.trace I (X ∘ wire) (out k₂) := by
      simp only [p₄, wmul₂, Program.trace_gate_last, I, arithInterpretationWith,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb,
        Program.trace_gate_castSucc, p₃, p₂, p₁]
    simp only [p₅, Program.trace_gate_last, I, arithInterpretationWith, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Program.trace_gate_castSucc, hmul₁, hmul₂,
      p₄, p₃]
  let out' : Fin ((C a * q₁ + C b * q₂) :: ls).length → Wire n (g + 5) :=
    Fin.cases (.gate (Fin.last (g + 4))) (fun k => liftWire (out k))
  refine ⟨n, g + 5, wire, p₅, out', ?_, fun k => ?_⟩
  · rw [List.length_cons]
    omega
  refine Fin.cases ?_ (fun k' => ?_) k
  · dsimp only [out', Fin.cases_zero]
    rw [htr_new]
    obtain ⟨hlin₁, hsub₁, hdeg₁⟩ := hinv k₁
    obtain ⟨hlin₂, hsub₂, hdeg₂⟩ := hinv k₂
    refine ⟨(hlin₁.C_mul a).add (hlin₂.C_mul b), ?_, ?_⟩
    · simp only [substAxioms, map_add, map_mul, aeval_C, algebraMap_eq]
      change C a * substAxioms F (p.trace I (X ∘ wire) (out k₁)) +
        C b * substAxioms F (p.trace I (X ∘ wire) (out k₂)) = _
      rw [hsub₁, hsub₂, hk₁, hk₂]
      rfl
    · total_degree
  · dsimp only [out', Fin.cases_succ]
    rw [htr_lift]
    obtain ⟨hlin, hsub, hdeg⟩ := hinv k'
    exact ⟨hlin, hsub, hdeg.trans (Nat.le_succ _)⟩

private theorem compiledPC_mulVar {F ls : List (MvPolynomial V R)} {q : MvPolynomial V R}
    (v : V) (ih : CompiledPC F ls) (hq : q ∈ ls) : CompiledPC F ((X v * q) :: ls) := by
  obtain ⟨n, g, wire, p, out, hsize, hinv⟩ := ih
  set I : Interpretation (arithSignature R) (MvPolynomial (V ⊕ Fin F.length) R) :=
    arithInterpretationWith R C
  obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.1 hq
  let p₂ : Program (arithSignature R) (n + 1) (g + 1) :=
    (p.mapInputs Fin.castSucc).gate ⟨.mul, ![.input (Fin.last n), (out k₁).mapInputs Fin.castSucc]⟩
  let out' : Fin ((X v * q) :: ls).length → Wire (n + 1) (g + 1) :=
    Fin.cases (.gate (Fin.last g)) (fun k => ((out k).mapInputs Fin.castSucc).castSucc)
  refine ⟨n + 1, g + 1, Fin.snoc wire (Sum.inl v), p₂, out', ?_, fun k => ?_⟩
  · rw [List.length_cons]
    omega
  refine Fin.cases ?_ (fun k' => ?_) k
  · dsimp only [out', Fin.cases_zero]
    have htr : p₂.trace I (X ∘ Fin.snoc wire (Sum.inl v)) (.gate (Fin.last g)) =
        X (Sum.inl v) * p.trace I (X ∘ wire) (out k₁) := by
      simp only [p₂, Program.trace_gate_last, I, arithInterpretationWith, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Program.trace_input, Function.comp_apply,
        Fin.snoc_last, trace_mapInputs_snoc]
    rw [htr]
    obtain ⟨hlin₁, hsub₁, hdeg₁⟩ := hinv k₁
    refine ⟨hlin₁.X_inl_mul v, ?_, ?_⟩
    · simp only [substAxioms, map_mul, aeval_X, Sum.elim_inl]
      change X v * substAxioms F (p.trace I (X ∘ wire) (out k₁)) = _
      rw [hsub₁, hk₁]
      rfl
    · total_degree
  · dsimp only [out', Fin.cases_succ]
    rw [Program.trace_gate_castSucc, trace_mapInputs_snoc]
    obtain ⟨hlin, hsub, hdeg⟩ := hinv k'
    exact ⟨hlin, hsub, hdeg.trans (Nat.le_succ _)⟩

private theorem pc_compile_program {F ls : List (MvPolynomial V R)} (h : PC.IsProof F ls) :
    CompiledPC F ls := by
  induction h with
  | nil => exact ⟨0, 0, Fin.elim0, .empty, fun k => k.elim0, le_rfl, fun k => k.elim0⟩
  | mem _ hq ih => exact compiledPC_mem ih hq
  | linear a b _ hq₁ hq₂ ih => exact compiledPC_linear a b ih hq₁ hq₂
  | mulVar v _ hq ih => exact compiledPC_mulVar v ih hq

/-- **Line-linear `PC ≤ IPS_LIN` DAG simulation**: over any commutative semiring `R`, every line
`q ∈ ls` of a Polynomial Calculus proof `PC.IsProof F ls` compiles into a linear-in-axioms `IPS`
certificate `C` of `q` from `F` with `C.size ≤ 5 * ls.length` and `C.degree ≤ ls.length`. -/
theorem exists_isLinearProof_of_pc_length {F ls : List (MvPolynomial V R)} (h : PC.IsProof F ls)
    {q : MvPolynomial V R} (hq : q ∈ ls) :
    ∃ C : Certificate V R F.length,
      IsLinearProof F C q ∧ C.size ≤ 5 * ls.length ∧ C.degree ≤ ls.length := by
  obtain ⟨n, g, wire, p, out, hsize, hinv⟩ := pc_compile_program h
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hq
  let cert : Certificate V R F.length := ⟨n, wire, { program := p, outputs := fun _ => out k }⟩
  have hpoly : cert.poly = p.trace (arithInterpretationWith R C) (X ∘ wire) (out k) := by
    simp only [Certificate.poly, Circuit.rename_polynomial, Circuit.eval, Function.comp_apply, cert]
  obtain ⟨hlin, hsub, hdeg⟩ := hinv k
  refine ⟨cert, ⟨⟨?_, ?_⟩, ?_⟩, hsize, ?_⟩
  · rw [hpoly]
    exact hlin.substZero_eq_zero
  · rw [hpoly, hsub, hk]
  · rw [hpoly]
    exact hlin
  · unfold Certificate.degree
    rw [hpoly]
    exact hdeg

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
