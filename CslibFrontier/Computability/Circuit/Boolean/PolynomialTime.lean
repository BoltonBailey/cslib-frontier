/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (redo of the withdrawn cslib PR #1101); blocked on the definitions of
-- `Complexity.P` (`ComputableInPolyTime`, built on the merged #1126)

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.BoundedError
public import CslibFrontier.Computability.Circuit.Boolean.MachineSimulation
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# P ⊆ P/poly and BPP ⊆ P/poly

A problem decided in polynomial time has circuits of polynomial size
[Arora and Barak, Theorem 6.6][AroraBarak09]: the machine deciding it writes `[true]` within
polynomially many steps exactly on the encoded members, and the inputs on which a machine does so
form a language in `P/poly` (`MachineSimulation.acceptedWithin_mem_PPoly`). With Adleman's theorem
(`PPoly.of_boundedError`), the same holds for problems decided with bounded error
[Arora and Barak, Theorem 7.14][AroraBarak09]: the verifier's circuits read `delimit x ++ r`, whose
bits are bits of `x`, bits of `r` or constants (`frameWiring`), so they are circuits for a function
of `x ++ r` of the same size up to two gates.

## Main definitions

* `Cslib.Circuits.Boolean.frameWiring`, `Cslib.Circuits.Boolean.paddingSubstitution`,
  `Cslib.Circuits.Boolean.framedSlice`: the input-and-constant substitutions building
  `delimit x ++ r` (resp. `delimit x ++ 1 ^ L`) from `x ++ r` (resp. `x`), and the slice of a
  language pulled back along that framing.

## Main results

* `Cslib.Circuits.Boolean.exists_complexity_slice_le_of_computableInTime`: the instances on which
  a Boolean function computable within time `t n` is true are the preimage of a language whose
  slices have `O((n + t n) ^ 2)` gates.
* `Cslib.Circuits.Boolean.PPoly.exists_of_polyTime`: the instances on which a Boolean function
  computable in polynomial time is true are the preimage of a language in `P/poly`.
* `Cslib.Circuits.Boolean.P_subset_PPolyOn`: `P ⊆ P/poly`, for problems with any encoding of their
  instances.
* `Cslib.Circuits.Boolean.BPP_subset_PPolyOn`, `Cslib.Circuits.Boolean.RP_subset_PPolyOn`,
  `Cslib.Circuits.Boolean.coRP_subset_PPolyOn`: `BPP, RP, coRP ⊆ P/poly`, for problems with any
  encoding of their instances.
* `Cslib.Circuits.Boolean.exists_fullBinary_circuits_of_polyTime`: compiles any polynomial-time
  two-word Boolean predicate into a polynomial-size full-binary circuit family reading a fixed
  polynomial-length second input.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.5][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*, Section 9.3][Sipser2013]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Language Turing Turing.MultiTapeTM MachineSimulation

/-- **Time `t` gives circuits with `O((n + t n) ^ 2)` gates.** The instances on which a Boolean
function computable within time `t n` is true, on instances whose encoding has length `n`, are the
preimage under the encoding of a language whose slice at length `n` has circuit complexity at
most `C (n + t n + 1) ^ 2`, for a constant `C`
(`Cslib.Circuits.Boolean.MachineSimulation.complexity_slice_acceptedWithin_le`). -/
theorem exists_complexity_slice_le_of_computableInTime {α : Type*} {enc : α ↪ List Bool}
    {f : α → Bool} {t s : ℕ → ℕ} (hf : ComputableInTimeAndSpaceOfLength f enc encBool t s) :
    ∃ (L : Language Bool) (C : ℕ), (∀ a, f a = true ↔ enc a ∈ L) ∧
      ∀ n, complexity interpretation (single (L.slice n)) ≤ C * (n + t n + 1) ^ 2 := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, hC⟩ := complexity_slice_acceptedWithin_le tm
  refine ⟨acceptedWithin tm t, C, fun a => ?_, hC t⟩
  rw [mem_acceptedWithin_iff, ((htm a).runFrom_of_le le_rfl).2, encBool_apply]
  simp [OutView.ofList]

/-- The instances on which a Boolean function computable in polynomial time is true are the
preimage, under the encoding, of a language in `P/poly`. -/
theorem PPoly.exists_of_polyTime {α : Type*} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ∃ L ∈ PPoly, ∀ a, f a = true ↔ enc a ∈ L := by
  obtain ⟨t, s, ht, -, htm⟩ := hf
  obtain ⟨L, C, hL, hC⟩ := exists_complexity_slice_le_of_computableInTime htm
  exact ⟨L, mem_PPoly.2 ((show PolynomiallyBounded fun n => C * (n + t n + 1) ^ 2 by fun_prop)
    |>.mono_of_le hC), hL⟩

/-- **P ⊆ P/poly.** A problem in `P`, with any encoding `enc` of its instances, is the preimage
under `enc` of a language in `P/poly`. -/
theorem P_subset_PPolyOn {α : Type*} {enc : α ↪ List Bool} :
    Complexity.P enc ⊆ PPolyOn enc := by
  rintro A ⟨f, hf, hA⟩
  obtain ⟨L, hL, h⟩ := PPoly.exists_of_polyTime hf
  exact ⟨L, hL, fun a => (hA a).trans (h a)⟩

/-! ### Randomised classes -/

/-- The substitution feeding a function of `2 n + 1 + P` variables with `delimit x ++ r`, from the
variables `x ++ r`. -/
def frameWiring (n P : ℕ) (j : Fin (2 * n + 1 + P)) : Fin (n + P) ⊕ Bool :=
  if h : j.val < 2 * n then
    (if j.val % 2 = 0 then .inr true else .inl (Fin.castAdd P ⟨j.val / 2, by omega⟩))
  else if h' : j.val = 2 * n then .inr false
  else .inl (Fin.natAdd n ⟨j.val - (2 * n + 1), by have := j.isLt; omega⟩)

/-- Substituting `Fin.append x r` along `frameWiring n P` produces the word
`delimit (List.ofFn x) ++ List.ofFn r`. -/
theorem ofFn_substitute_frameWiring {n P : ℕ} (x : Fin n → Bool) (r : Fin P → Bool) :
    List.ofFn (substitute (frameWiring n P) (Fin.append x r)) =
      delimit (List.ofFn x) ++ List.ofFn r := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.length_ofFn] at h₁ ⊢
  by_cases hj : j < 2 * n + 1
  · rw [List.getElem_append_left (by simpa using hj), getElem_delimit]
    simp only [substitute, frameWiring, List.length_ofFn]
    by_cases h : j < 2 * n
    · simp only [h, dite_true]
      split_ifs
      · simp [*]
      · simp only [Sum.elim_inl, List.getElem_ofFn, *]
        exact Fin.append_left x r ⟨j / 2, by omega⟩
    · obtain rfl : j = 2 * n := by omega
      simp
  · rw [List.getElem_append_right (by simpa using hj)]
    simp only [substitute, frameWiring, show ¬j < 2 * n by omega, dite_false,
      show j ≠ 2 * n by omega, length_delimit, List.length_ofFn, List.getElem_ofFn, Sum.elim_inl]
    exact Fin.append_right x r ⟨j - (2 * n + 1), by omega⟩

/-- The projection feeding the padded word `delimit x ++ 1 ^ L` from `x`: the markers and the
terminator of the frame and the padding are constants, and the odd positions below `2 * n` read the
bits of `x`. It is `frameWiring n L` followed by fixing the last `L` inputs to `true`. -/
def paddingSubstitution (n L : ℕ) : Fin (2 * n + 1 + L) → Fin n ⊕ Bool := fun j =>
  (frameWiring n L j).elim (appendInputs fun _ => true) .inr

/-- Substituting `x` along `paddingSubstitution n L` produces the padded framed word
`delimit (List.ofFn x) ++ List.replicate L true`. -/
theorem ofFn_substitute_paddingSubstitution (n L : ℕ) (x : Fin n → Bool) :
    List.ofFn (substitute (paddingSubstitution n L) x) =
      delimit (List.ofFn x) ++ List.replicate L true := by
  unfold paddingSubstitution
  rw [substitute_bind, substitute_appendInputs, ofFn_substitute_frameWiring, List.ofFn_const]

/-- The function of `x ++ r` that tests `delimit x ++ r ∈ L`. -/
noncomputable def framedSlice (L : Language Bool) (n P : ℕ) : BooleanFunction (n + P) :=
  fun y => L.slice (2 * n + 1 + P) (substitute (frameWiring n P) y)

theorem framedSlice_append_eq_true {L : Language Bool} {n P : ℕ} (x : Fin n → Bool)
    (r : Fin P → Bool) :
    framedSlice L n P (Fin.append x r) = true ↔ delimit (List.ofFn x) ++ List.ofFn r ∈ L := by
  rw [framedSlice, Language.slice_eq_true_iff, ofFn_substitute_frameWiring]

/-- Framing costs at most two gates. -/
private theorem polynomiallyBounded_complexity_framedSlice {L : Language Bool} (hL : L ∈ PPoly)
    {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    PolynomiallyBounded fun n => complexity interpretation (single (framedSlice L n (p n))) := by
  set q := fun N => complexity interpretation (single (L.slice N)) with hq
  have : PolynomiallyBounded q := hL
  exact PolynomiallyBounded.mono_of_le (g := fun n => q (2 * n + 1 + p n) + 2) (by fun_prop)
    fun n => complexity_substitute_le _ _

section Encoded

variable {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ} {V : α × List Bool → Bool}
  {L : Language Bool}

/-- The verifier on an encoded instance, as the framed slice of the language deciding it. -/
theorem verifier_eq_true_iff (hVL : ∀ y, V y = true ↔ encProd enc encBits y ∈ L) {n : ℕ}
    {x : Fin n → Bool} {a : α} (ha : enc a = List.ofFn x) (r : List Bool) {P : ℕ}
    (r' : Fin P → Bool) (hr : r = List.ofFn r') :
    V (a, r) = true ↔ framedSlice L n P (Fin.append x r') = true := by
  rw [hVL, framedSlice_append_eq_true, encProd_apply, encBits_apply, ha, hr]

/-- **BPP ⊆ P/poly.** A problem in `BPP`, with any encoding `enc` of its instances, is the
preimage under `enc` of a language in `P/poly`. -/
theorem BPP_subset_PPolyOn : Complexity.BPP enc ⊆ PPolyOn enc := by
  rintro A ⟨p, V, hV, hdec⟩
  obtain ⟨L', hL', hVL⟩ := PPoly.exists_of_polyTime hV
  obtain ⟨L, hL, hLg⟩ := PPoly.exists_of_boundedError (fun n => framedSlice L' n (p.eval n))
    (polynomiallyBounded_complexity_framedSlice hL' (by fun_prop)) (encodes enc)
    (encodesMember enc A) fun n x ⟨a, ha⟩ => by
      have h := hdec a
      dsimp only [Complexity.BoundedErrorAt] at h
      rw [ha, List.length_ofFn] at h
      have hv (r : Fin (p.eval n) → Bool) := verifier_eq_true_iff hVL ha _ r rfl
      by_cases haA : a ∈ A
      · rw [(encodesMember_eq_true_iff ha).2 haA]
        exact (h.1 haA).trans_eq (congrArg (3 * ·) (congrArg Finset.card
          (Finset.filter_congr fun r _ => hv r)))
      · rw [Bool.eq_false_iff.2 (mt (encodesMember_eq_true_iff ha).1 haA)]
        exact (h.2 haA).trans_eq (congrArg (3 * ·) (congrArg Finset.card
          (Finset.filter_congr fun r _ => by
            simpa only [← Bool.not_eq_true] using not_congr (hv r))))
  exact ⟨L, hL, mem_iff_of_slice_eq_encodesMember hLg⟩

/-- **RP ⊆ P/poly.** A problem in `RP`, with any encoding `enc` of its instances, is the preimage
under `enc` of a language in `P/poly`. -/
theorem RP_subset_PPolyOn : Complexity.RP enc ⊆ PPolyOn enc := by
  rintro A ⟨p, V, hV, hdec⟩
  obtain ⟨L', hL', hVL⟩ := PPoly.exists_of_polyTime hV
  obtain ⟨L, hL, hLg⟩ := PPoly.exists_of_oneSidedError (fun n => framedSlice L' n (p.eval n))
    (polynomiallyBounded_complexity_framedSlice hL' (by fun_prop)) (encodes enc)
    (encodesMember enc A) (fun n x ⟨a, ha⟩ hx => by
      have h := (hdec a).1 ((encodesMember_eq_true_iff ha).1 hx)
      rw [ha, List.length_ofFn] at h
      exact h.trans_eq (congrArg (2 * ·) (congrArg Finset.card
        (Finset.filter_congr fun r _ => verifier_eq_true_iff hVL ha _ r rfl))))
    fun n x ⟨a, ha⟩ hx r => by
      have h := (hdec a).2 fun haA => Bool.noConfusion (hx.symm.trans
        ((encodesMember_eq_true_iff ha).2 haA))
      rw [ha, List.length_ofFn] at h
      simpa only [← Bool.not_eq_true, ← verifier_eq_true_iff hVL ha _ r rfl] using h r
  exact ⟨L, hL, mem_iff_of_slice_eq_encodesMember hLg⟩

/-- **coRP ⊆ P/poly.** A problem in `coRP`, with any encoding `enc` of its instances, is the
preimage under `enc` of a language in `P/poly`. -/
theorem coRP_subset_PPolyOn : Complexity.coRP enc ⊆ PPolyOn enc :=
  fun _ hA => by simpa using PPolyOn.compl (RP_subset_PPolyOn hA)

/-- Any polynomial-time two-word Boolean predicate compiles to a polynomial-size family of
full-binary Boolean circuits on `n + p n` bits for any polynomially bounded second-word length
`p`. -/
theorem exists_fullBinary_circuits_of_polyTime {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧ ∀ n,
      ∃ C : Circuit (fullSignature 2 Bool) (n + p n) 1, C.size ≤ q n ∧ ∀ g,
        C.eval fullInterpretation g 0 = V
          (List.ofFn (g ∘ Fin.castAdd (p n)), List.ofFn (g ∘ Fin.natAdd n)) := by
  obtain ⟨L, hL, hVL⟩ := PPoly.exists_of_polyTime hV
  let q := fun N => complexity interpretation (single (L.slice N))
  have hq : PolynomiallyBounded q := hL
  refine ⟨fun n => q (2 * n + 1 + p n) + 2, by fun_prop, fun n => ?_⟩
  let f := framedSlice L n (p n)
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  obtain ⟨d, hd, hds⟩ := c.exists_simulation_le (fullInterpretation_simulatesWithCost
    interpretation (k := 2) (fun op => by cases op <;> simp))
  refine ⟨d, (by simpa using hds : d.size ≤ c.size).trans
    (hs.le.trans (complexity_substitute_le _ _)), fun g => ?_⟩
  let x := g ∘ Fin.castAdd (p n)
  let r := g ∘ Fin.natAdd n
  have he : Fin.append x r = g := Fin.append_castAdd_natAdd (f := g)
  have hh := verifier_eq_true_iff hVL (a := List.ofFn x) (x := x) rfl (List.ofFn r) r rfl
  rw [hd, hc]
  change f g = V (List.ofFn x, List.ofFn r)
  exact Bool.eq_iff_iff.mpr (by simpa only [he, f] using hh.symm)

end Encoded

end Cslib.Circuits.Boolean
