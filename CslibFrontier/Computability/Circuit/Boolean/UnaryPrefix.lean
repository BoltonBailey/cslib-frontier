/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.List.UnaryCode
public import Mathlib.Logic.Equiv.Fin.Basic
import Cslib.Computability.Circuit.Boolean.Synthesis
import Cslib.Computability.Circuit.Full
import CslibFrontier.Computability.Circuit.Boolean.Synthesis

/-!
# Circuits for optionally present unary fields

An enabled field of value `k` consumes `1ᵏ0`. A disabled field consumes no bits. The input
may have an arbitrary suffix after the last field. The circuit reads one-hot field selectors
and checks that the proposed one-hot cursors delimit every field in order.

This is the unary prefix step of the signed program verifier in [OpenAI2026HamiltonianPermanent].
The source is the November 24, 2026 release of `openai/math` at
`3344da59991ed94f9ba711217b29c1d760badfa6`, under
`OAI/LinearAlgebra/SpectralBooks/SignedProgram`. The local cursor check follows
`SignedProgram.Unary.existsUnique_marks_iff`. The circuit uses the same legal transitions as
`SignedProgram.Unary.check_correct` and derives its own gate bound for input wire selectors
using the native circuit synthesis API.

## Main results

* `exists_verifier`: a full-basis circuit checking arbitrary cursor rows against the fields.
* `exists_packed_verifier`: rejection outside the prefix language and a unique witness within it.
-/

public section

namespace Cslib.Circuits.Boolean.UnaryPrefix

variable {n s m : ℕ}

/-- The empty word for an absent field, or the delimiter-terminated unary code of its value. -/
@[expose] def emit : Option (Fin (n + 1)) → List Bool
  | none => []
  | some k => List.unaryCode k

/-- Input wire selectors for a unary prefix verifier. -/
structure Wires (n s m : ℕ) where
  /-- The bits to parse. -/
  input : Fin n → Fin m
  /-- One selector for each value and one for absence, for each slot. -/
  field : Fin s → Option (Fin (n + 1)) → Fin m
  /-- One mark for each candidate cursor position in each row. -/
  cursor : Fin (s + 1) → Fin (n + 1) → Fin m

private def Step (x : List Bool) (z : Option (Fin (n + 1))) (b e : Fin (n + 1)) : Prop :=
  e.val = b.val + (emit z).length ∧ emit z <+: x.drop b

private def Trace (x : List Bool) (f : Fin s → Option (Fin (n + 1)))
    (b : Fin (n + 1)) (e : Fin (s + 1) → Fin (n + 1)) : Prop :=
  e 0 = b ∧ ∀ i, Step x (f i) (e i.castSucc) (e i.succ)

private theorem trace_exists (x : List Bool) (hx : x.length = n)
    (f : Fin s → Option (Fin (n + 1))) (b : Fin (n + 1)) :
    (∃ e, Trace x f b e) ↔ (List.ofFn f).flatMap emit <+: x.drop b := by
  induction s generalizing b with
  | zero =>
    simp only [List.ofFn_zero, List.flatMap_nil, List.nil_prefix, iff_true]
    exact ⟨fun _ => b, rfl, fun i => i.elim0⟩
  | succ s ih =>
    let p := emit (f 0)
    let q := (List.ofFn (Fin.tail f)).flatMap emit
    have hsplit : p ++ q <+: x.drop b ↔ p <+: x.drop b ∧ q <+: x.drop (b.val + p.length) := by
      rw [← List.drop_drop]
      constructor
      · rintro ⟨t, ht⟩
        rw [← ht, List.append_assoc, List.drop_left]
        exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩
      · rintro ⟨⟨t, ht⟩, hq⟩
        rw [← ht, List.drop_left] at hq
        obtain ⟨u, hu⟩ := hq
        exact ⟨u, (List.append_assoc _ _ _).trans (hu ▸ ht)⟩
    rw [List.ofFn_succ, List.flatMap_cons]
    change _ ↔ p ++ q <+: x.drop b
    rw [hsplit]
    constructor
    · rintro ⟨e, he⟩
      have hstep := he.2 0
      change Step x (f 0) (e 0) (e 1) at hstep
      rw [he.1] at hstep
      refine ⟨hstep.2, ?_⟩
      rw [← hstep.1]
      exact (ih (Fin.tail f) (e 1)).mp ⟨Fin.tail e, rfl, fun i => he.2 i.succ⟩
    · rintro ⟨hp, hq⟩
      have hb := b.isLt
      have hl := hp.length_le
      rw [List.length_drop, hx] at hl
      let next : Fin (n + 1) := ⟨b.val + p.length, by lia⟩
      obtain ⟨t, ht⟩ := (ih (Fin.tail f) next).mpr hq
      refine ⟨Fin.cons b t, rfl, Fin.cases ?_ (fun i => ht.2 i)⟩
      simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one, ht.1]
        using (show Step x (f 0) b next from ⟨rfl, hp⟩)

private theorem trace_unique {x : List Bool} {f : Fin s → Option (Fin (n + 1))}
    {b : Fin (n + 1)} {e e' : Fin (s + 1) → Fin (n + 1)}
    (he : Trace x f b e) (he' : Trace x f b e') : e = e' := by
  funext j
  induction j using Fin.induction with
  | zero => exact he.1.trans he'.1.symm
  | succ i ih => exact Fin.ext ((he.2 i).1.trans (ih ▸ (he'.2 i).1.symm))

private def Marked (x : List Bool) (f : Fin s → Option (Fin (n + 1)))
    (mark : Fin (s + 1) → Fin (n + 1) → Bool) : Prop :=
  (∀ j, mark 0 j = true ↔ j = 0) ∧
    ∀ i, ∃ b e, mark i.castSucc b = true ∧ Step x (f i) b e ∧
      ∀ j, mark i.succ j = true ↔ j = e

private theorem marked_iff (x : List Bool) (f : Fin s → Option (Fin (n + 1)))
    (mark : Fin (s + 1) → Fin (n + 1) → Bool) :
    Marked x f mark ↔ ∃ e, Trace x f 0 e ∧ ∀ i j, mark i j = true ↔ j = e i := by
  constructor
  · rintro ⟨hz, hs⟩
    have h : ∀ i, ∃ b, ∀ j, mark i j = true ↔ j = b := by
      refine Fin.cases ⟨0, hz⟩ (fun i => ?_)
      obtain ⟨_, e, _, _, he⟩ := hs i
      exact ⟨e, he⟩
    choose e he using h
    refine ⟨e, ⟨?_, fun i => ?_⟩, he⟩
    · exact ((he 0 0).mp ((hz 0).mpr rfl)).symm
    · obtain ⟨b, t, hb, ht, hm⟩ := hs i
      rwa [← (he _ b).mp hb, ← (he _ t).mp ((hm t).mpr rfl)]
  · rintro ⟨e, ht, he⟩
    exact ⟨fun j => by simpa only [ht.1] using he 0 j,
      fun i => ⟨_, _, (he _ _).mpr rfl, ht.2 i, he _⟩⟩

private def row (u : Fin (n + 1) → Fin m) (e : Fin (n + 1)) :
    List (Fin m × Bool) :=
  List.ofFn fun j => (u j, decide (j = e))

private def clause (W : Wires n s m) (i : Fin s) (b : Fin (n + 1))
    (z : Option (Fin (n + 1))) (h : b.val + (emit z).length ≤ n) :
    List (Fin m × Bool) :=
  (W.cursor i.castSucc b, true) :: (W.field i z, true) ::
    ((List.ofFn fun j : Fin (emit z).length =>
      (W.input ⟨b.val + j.val, by have := j.isLt; lia⟩, (emit z)[j.val])) ++
      row (W.cursor i.succ) ⟨_, Nat.lt_succ_iff.mpr h⟩)

private def test (x : BitString m) (l : List (Fin m × Bool)) : Bool :=
  l.all fun a => decide (x a.1 = a.2)

private theorem test_row (x : BitString m) (u : Fin (n + 1) → Fin m) (e : Fin (n + 1)) :
    test x (row u e) = true ↔ ∀ j, x (u j) = true ↔ j = e := by
  simp only [test, row, List.all_eq_true, List.mem_ofFn, forall_exists_index]
  constructor
  · intro h j
    exact (Bool.eq_iff_iff.mp (of_decide_eq_true (h _ j rfl))).trans decide_eq_true_iff
  · rintro h _ j rfl
    exact decide_eq_true (Bool.eq_iff_iff.mpr ((h j).trans decide_eq_true_iff.symm))

private theorem test_clause (W : Wires n s m) (x : BitString m) (i : Fin s)
    (b : Fin (n + 1)) (z : Option (Fin (n + 1))) (h : b.val + (emit z).length ≤ n) :
    test x (clause W i b z h) = true ↔
      x (W.cursor i.castSucc b) = true ∧ x (W.field i z) = true ∧
      emit z <+: (List.ofFn (x ∘ W.input)).drop b ∧
      ∀ j, x (W.cursor i.succ j) = true ↔ j.val = b.val + (emit z).length := by
  simp only [clause, test, List.all_cons, List.all_append, Bool.and_eq_true, decide_eq_true_eq]
  have hword :
      (List.ofFn fun j : Fin (emit z).length =>
        (W.input ⟨b.val + j.val, by have := j.isLt; lia⟩, (emit z)[j.val])).all
          (fun a => decide (x a.1 = a.2)) = true ↔
        emit z <+: (List.ofFn (x ∘ W.input)).drop b := by
    rw [List.prefix_iff_getElem]
    simp only [List.length_drop, List.length_ofFn]
    have hle : (emit z).length ≤ n - b.val := by lia
    simp only [hle, exists_true_left, List.getElem_drop, List.getElem_ofFn, Function.comp_apply,
      List.all_eq_true, List.mem_ofFn, forall_exists_index]
    constructor
    · intro hs j hj
      exact (of_decide_eq_true (hs _ ⟨j, hj⟩ rfl)).symm
    · rintro hs _ j rfl
      exact decide_eq_true (hs j.val j.isLt).symm
  rw [hword]
  have hr : ((row (W.cursor i.succ) ⟨_, Nat.lt_succ_iff.mpr h⟩).all
      fun a => decide (x a.1 = a.2)) = true ↔
        ∀ j, x (W.cursor i.succ j) = true ↔ j.val = b.val + (emit z).length := by
    simpa only [test, Fin.ext_iff] using test_row x (W.cursor i.succ) ⟨_, Nat.lt_succ_iff.mpr h⟩
  rw [hr]

private def choices (n : ℕ) :
    Finset (Fin (n + 1) × Option (Fin (n + 1))) :=
  Finset.univ.filter fun (b, z) => b.val + (emit z).length ≤ n

private noncomputable def clauses (W : Wires n s m) (i : Fin s) : List (List (Fin m × Bool)) :=
  (choices n).attach.toList.map fun a =>
    clause W i a.val.1 a.val.2
      (Finset.mem_filter.mp (show a.val ∈ Finset.univ.filter _ from a.property)).2

private theorem test_clauses (W : Wires n s m) (x : BitString m) (i : Fin s)
    (f : Fin s → Option (Fin (n + 1)))
    (hf : ∀ z, x (W.field i z) = true ↔ z = f i) :
    (clauses W i).any (test x) = true ↔
      ∃ b e, x (W.cursor i.castSucc b) = true ∧
        Step (List.ofFn (x ∘ W.input)) (f i) b e ∧
          ∀ j, x (W.cursor i.succ j) = true ↔ j = e := by
  simp only [clauses, List.any_map, List.any_eq_true, Finset.mem_toList, Finset.mem_attach,
    true_and]
  constructor
  · rintro ⟨⟨⟨b, z⟩, hz⟩, h⟩
    obtain ⟨hb, hz', hp, he⟩ := (test_clause W x i b z _).mp h
    have hz' := (hf z).mp hz'
    subst z
    let e : Fin (n + 1) := ⟨b.val + (emit (f i)).length,
      Nat.lt_succ_iff.mpr (Finset.mem_filter.mp
        (show (b, f i) ∈ Finset.univ.filter _ from hz)).2⟩
    exact ⟨b, e, hb, ⟨rfl, hp⟩, fun j => (he j).trans (Fin.ext_iff (a := j) (b := e)).symm⟩
  · rintro ⟨b, e, hb, ⟨he, hp⟩, hm⟩
    have hn : b.val + (emit (f i)).length ≤ n := he ▸ Nat.lt_succ_iff.mp e.isLt
    refine ⟨⟨(b, f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩, ?_⟩
    exact (test_clause W x i b (f i) hn).mpr
      ⟨hb, (hf _).mpr rfl, hp, fun j => (hm j).trans (Fin.ext_iff.trans (he ▸ Iff.rfl))⟩

private theorem synthesis_test (l : List (Fin m × Bool)) :
    Synthesis interpretation (inputs m) {fun x => test x l} (2 * l.length + 1) := by
  let c := l.map fun (j, b) => ((fun x : BitString m => x j), b)
  have hc : ∀ a ∈ c, a.1 ∈ inputs m := by
    rintro _ ha
    obtain ⟨⟨j, b⟩, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨j, rfl⟩
  simpa [c, test, List.all_map, Function.comp_def] using Synthesis.all_literal hc

private theorem synthesis_slot (W : Wires n s m) (i : Fin s) :
    Synthesis interpretation (inputs m) {fun x => (clauses W i).any (test x)}
      ((n + 1) * (n + 2) * (2 * (2 * n + 3) + 2) + 1) := by
  let D := (clauses W i).map (List.map fun (j, b) => ((fun x : BitString m => x j), b))
  have hw : ∀ c ∈ D, c.length ≤ 2 * n + 3 := by
    rintro _ h
    obtain ⟨_, ha, rfl⟩ := List.mem_map.mp h
    rw [clauses] at ha
    obtain ⟨⟨⟨b, z⟩, hz⟩, _, rfl⟩ := List.mem_map.mp ha
    have hn : b.val + (emit z).length ≤ n := (Finset.mem_filter.mp hz).2
    simp only [clause, row, List.length_map, List.length_cons, List.length_append, List.length_ofFn]
    omega
  have hD : ∀ c ∈ D, ∀ l ∈ c, l.1 ∈ inputs m := by
    rintro _ h _ hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨j, b⟩, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨j, rfl⟩
  have hlen : D.length ≤ (n + 1) * (n + 2) := by
    simp only [D, clauses, List.length_map, Finset.length_toList, Finset.card_attach]
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Nat.add_assoc]
      using Finset.card_le_univ (choices n)
  have h := (Synthesis.any_all_literal hw hD).mono .rfl .rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_right (2 * (2 * n + 3) + 2) hlen) 1)
  convert h using 3
  simp only [D, List.any_map, List.all_map, Function.comp_def]
  rfl

/-- A native circuit for unary prefix verification. Its field selector rows are assumed one-hot.
For every input, the circuit checks the initial cursor, every exact successor row, and the
contents of the delimited fields. This implies that any accepted cursor array is canonical. -/
theorem exists_verifier (W : Wires n s m) :
    ∃ c : Circuit (fullSignature 2 Bool) m 1,
      c.size ≤ 2 * (n + 1) + 1 +
        (s * ((n + 1) * (n + 2) * (2 * (2 * n + 3) + 2) + 2) + 1) + 1 ∧
      ∀ (x : BitString m) (f : Fin s → Option (Fin (n + 1))),
        (∀ i z, x (W.field i z) = true ↔ z = f i) →
        (c.eval fullInterpretation x 0 = true ↔
          ∃ e : Fin (s + 1) → Fin (n + 1),
            (e 0 = 0 ∧ ∀ i,
              (e i.succ).val = (e i.castSucc).val + (emit (f i)).length ∧
              emit (f i) <+: (List.ofFn (x ∘ W.input)).drop (e i.castSucc).val) ∧
            ∀ i j, x (W.cursor i j) = true ↔ j = e i) := by
  have hrow := synthesis_test (row (W.cursor 0) 0)
  simp only [row, List.length_ofFn] at hrow
  obtain ⟨g, hg, hs⟩ := Synthesis.exists_forall_mem Finset.univ
    (fun i x => (clauses W i).any (test x)) (m := s) (by simp) fun i _ => synthesis_slot W i
  obtain ⟨d, hd, hb⟩ := (hrow.and hs).exists_circuit
  obtain ⟨c, hc, hsize⟩ := d.exists_simulation_le
    (fullInterpretation_simulatesWithCost (k := 2) interpretation
      (by intro op; cases op <;> decide +revert))
  have hle : c.size ≤ d.size := by simpa using hsize
  refine ⟨c, hle.trans hb, fun x f hf => ?_⟩
  rw [show c.eval fullInterpretation x 0 = (test x (row (W.cursor 0) 0) && g x)
    from congrFun ((congrFun hc x).trans (hd x)) 0]
  simp only [Bool.and_eq_true, test_row, hg, Finset.mem_univ, forall_const]
  simp_rw [test_clauses W x _ f (hf _)]
  exact marked_iff (List.ofFn (x ∘ W.input)) f (fun i j => x (W.cursor i j))

private def packedWires (n s : ℕ) : Wires n s (n + (s * (n + 2) + (s + 1) * (n + 1))) where
  input := Fin.castAdd _
  field i z := Fin.natAdd n (Fin.castAdd _ (finProdFinEquiv (i, (finSuccEquiv (n + 1)).symm z)))
  cursor i j := Fin.natAdd n (Fin.natAdd _ (finProdFinEquiv (i, j)))

/-- Pack the input bits, the one-hot optional field selectors in slot order, and the proposed
cursor rows in order. In each field row the first bit selects absence and subsequent bits select
values from zero upwards. Each cursor row includes positions zero through the input length. -/
@[expose] def pack (x : BitString n) (f : Fin s → Option (Fin (n + 1)))
    (mark : Fin (s + 1) → Fin (n + 1) → Bool) :
    BitString (n + (s * (n + 2) + (s + 1) * (n + 1))) :=
  Fin.append x (Fin.append
    (BitString.blocksEquiv.symm fun i j => decide (finSuccEquiv (n + 1) j = f i))
    (BitString.blocksEquiv.symm mark))

/-- The packed-input verifier accepts a unique cursor witness exactly when the concatenated
unary fields are a prefix of the input. The final equivalence identifies every cursor row
with the corresponding cumulative length. The bound counts all gates, including constants. -/
theorem exists_packed_verifier (n s : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) (n + (s * (n + 2) + (s + 1) * (n + 1))) 1,
      c.size ≤ 2 * (n + 1) + 1 +
        (s * ((n + 1) * (n + 2) * (2 * (2 * n + 3) + 2) + 2) + 1) + 1 ∧
      ∀ (x : BitString n) (f : Fin s → Option (Fin (n + 1))),
        (((∃ mark, c.eval fullInterpretation (pack x f mark) 0 = true) →
          (List.ofFn f).flatMap emit <+: List.ofFn x) ∧
        ((List.ofFn f).flatMap emit <+: List.ofFn x →
          ∃! mark, c.eval fullInterpretation (pack x f mark) 0 = true)) ∧
        ∀ mark, c.eval fullInterpretation (pack x f mark) 0 = true ↔
          ∃ e : Fin (s + 1) → Fin (n + 1),
            (e 0 = 0 ∧ ∀ i,
              (e i.succ).val = (e i.castSucc).val + (emit (f i)).length ∧
              emit (f i) <+: (List.ofFn x).drop (e i.castSucc).val) ∧
            ∀ i j, mark i j = true ↔ j = e i := by
  obtain ⟨c, hsize, hc⟩ := exists_verifier (packedWires n s)
  refine ⟨c, hsize, fun x f => ?_⟩
  have hread (mark : Fin (s + 1) → Fin (n + 1) → Bool) :
      pack x f mark ∘ (packedWires n s).input = x := by
    funext j
    simp [pack, packedWires]
  have hcheck (mark : Fin (s + 1) → Fin (n + 1) → Bool) :=
    hc (pack x f mark) f (by
      intro i z
      simp only [pack, packedWires, Fin.append_right, Fin.append_left,
        BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        decide_eq_true_eq])
  have hspec (mark : Fin (s + 1) → Fin (n + 1) → Bool) :
      c.eval fullInterpretation (pack x f mark) 0 = true ↔ Marked (List.ofFn x) f mark := by
    rw [hcheck, hread, marked_iff]
    simp only [pack, packedWires, Fin.append_right, BitString.blocksEquiv_symm_apply,
      Equiv.symm_apply_apply]
    rfl
  have htrace := trace_exists (List.ofFn x) List.length_ofFn f 0
  simp only [Fin.val_zero, List.drop_zero] at htrace
  refine ⟨?_, fun mark => (hspec mark).trans (marked_iff _ _ _)⟩
  constructor
  · rintro ⟨mark, hm⟩
    obtain ⟨e, he, _⟩ := (marked_iff _ _ _).mp ((hspec mark).mp hm)
    exact htrace.mp ⟨e, he⟩
  · intro hp
    obtain ⟨e, he⟩ := htrace.mpr hp
    refine ⟨fun i j => decide (j = e i), (hspec _).mpr
      ((marked_iff _ _ _).mpr ⟨e, he, by simp⟩), ?_⟩
    intro mark hm
    obtain ⟨e', he', hj⟩ := (marked_iff _ _ _).mp ((hspec mark).mp hm)
    rw [trace_unique he' he] at hj
    funext i j
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hj i j)

end Cslib.Circuits.Boolean.UnaryPrefix
