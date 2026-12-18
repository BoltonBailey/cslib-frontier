/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors

/-!
# Grouping repeated six-party conversions by their payload widths

Each admitted width vector has one term in the regrouped contraction. Selector
bits are added to the physical supply strings. Agreement at the six parties
forces exactly one global sequence of local map selectors. A sequence with the
stated total widths has a unique source reshaping, so regrouping introduces no
multiplicity over any commutative semiring.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum],
  “Conversion of a fixed motif,” selector grouping step.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

variable {N u s : ℕ}

section

variable {E : Type*}

/-- There is exactly one allowed assignment of the edge headers and payloads for each
sequence and its literal per-copy fields. -/
noncomputable def packedSequenceEquiv [Nonempty E] (width : Fin N → E → ℕ) (payload : E → ℕ)
    (hN : N ≤ 2 ^ s) : SequenceFields (u := u) width payload ≃
      {x : (e : E) → SelectorField u s (payload e) // ValidPacked width payload hN x} :=
  Equiv.ofBijective (fun a => ⟨packSequence width payload hN a, a.1, fun _ => rfl⟩) (by
    constructor
    · rintro ⟨selector, fields⟩ ⟨selector', fields'⟩ heq
      have hEq := congrArg Subtype.val heq
      change packSequence width payload hN ⟨selector, fields⟩ =
        packSequence width payload hN ⟨selector', fields'⟩ at hEq
      have hx : ValidPacked width payload hN (packSequence width payload hN
          ⟨selector, fields⟩) := ⟨selector, fun _ => rfl⟩
      have hSeq : selector = selector' := hx.unique.unique (fun _ => rfl) (by
        rw [hEq]
        exact fun _ => rfl)
      subst selector'
      refine congrArg (Sigma.mk selector) ?_
      funext e
      have hb := congrArg (fun x => (x e).bits) hEq
      exact (sliceAtWidth (fun i => width (selector.val i) e)
        (congrFun selector.property e)).symm.injective hb
    · rintro ⟨x, seq, hseq⟩
      let data (e : E) := (sliceAtWidth (fun i => width (seq.val i) e)
        (congrFun seq.property e)) (x e).bits
      refine ⟨⟨seq, data⟩, Subtype.ext ?_⟩
      funext e
      have hb : (packSequence width payload hN ⟨seq, data⟩ e).bits = (x e).bits :=
        (sliceAtWidth (fun i => width (seq.val i) e) (congrFun seq.property e)).symm_apply_apply _
      exact (SelectorField.mk.injEq ..).mpr ⟨(hseq e).symm, hb⟩)

end

/-- Read the entry labels at one party directly from its packed supply fields.
The labels can be evaluated with any scalar table after the selector checks. -/
def packedLocalEntry (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (payload : Supply → ℕ) (v : Party) (output : Fin u → BitString (targetWidth target v))
    (z : SourceFields (fun e => u * s + payload e) v) :
    Option (Fin u → EntryIndex width target) :=
  localEntry width target v payload
    (fun e => (SelectorField.equivBits u s (payload e.val)).symm (z e)) output

variable {R : Type*} [CommSemiring R]

/-- The physical local table acts on one complete bit string at each incident supply wire. -/
def packedLocalMap (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (payload : Supply → ℕ) (scalar : EntryIndex width target → R)
    (output : (v : Party) → Fin u → BitString (targetWidth target v)) (v : Party)
    (z : SourceFields (fun e => u * s + payload e) v) : R :=
  evalEntry scalar (packedLocalEntry (s := s) width target payload v (output v) z)

open scoped Classical in
/-- The exact contraction in one grouped outer term. Malformed selector assignments
contribute zero, and every permitted sequence contributes exactly once with its base entries. -/
theorem contract_selectors (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (payload : Supply → ℕ) (hN : N ≤ 2 ^ s) (scalar : EntryIndex width target → R)
    (output : (v : Party) → Fin u → BitString (targetWidth target v)) :
    contract (fun e => u * s + payload e)
        (packedLocalMap (s := s) width target payload scalar output) =
      ∑ x : SequenceFields (u := u) width payload,
        ∏ v : Party, ∏ i : Fin u, scalar ⟨x.1.val i, v, fun e => x.2 e.val i, output v i⟩ := by
  classical
  let : Nonempty Supply := ⟨.ac⟩
  let weight (x : (e : Supply) → SelectorField u s (payload e)) :=
    ∏ v, evalEntry scalar (localEntry width target v payload (fun e => x e.val) (output v))
  have worthless (x : (e : Supply) → SelectorField u s (payload e))
      (hx : ¬ ValidPacked width payload hN x) : weight x = 0 := by
    have hbad : ¬ ∀ v, (localEntry width target v payload (fun e => x e.val) (output v)).isSome :=
      fun h => hx (validPacked_of_localEntries width target payload hN x output h)
    obtain ⟨v, hv⟩ := not_forall.mp hbad
    exact Finset.prod_eq_zero (Finset.mem_univ v) (evalEntry_of_rejected scalar hv)
  calc
    _ = ∑ x, weight x := by
      unfold contract
      apply Fintype.sum_equiv (Equiv.piCongrRight fun e =>
        (SelectorField.equivBits u s (payload e)).symm)
      intro x
      rfl
    _ = ∑ x ∈ Finset.univ.filter (ValidPacked width payload hN), weight x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hv : ValidPacked width payload hN x
      · rw [ite_eq_left hv]
      · rw [ite_eq_right hv, worthless x hv]
    _ = ∑ x : {x // ValidPacked width payload hN x}, weight x.val :=
      Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _) weight
    _ = _ := by
      apply Fintype.sum_equiv (packedSequenceEquiv width payload hN).symm
      intro x
      have hx := (packedSequenceEquiv width payload hN).apply_symm_apply x
      let a := (packedSequenceEquiv width payload hN).symm x
      change weight x.val = ∏ v : Party, ∏ i : Fin u,
        scalar ⟨a.1.val i, v, fun e => a.2 e.val i, output v i⟩
      have hSource : packSequence width payload hN a = x.val := congrArg Subtype.val hx
      rw [← hSource]
      dsimp only [weight]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [localEntry_packSequence]
      rfl

/-- Group the payload and absorb local supply wires in either of the two actual layouts. -/
theorem absorb_selectors (first : Bool) (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (payload : Supply → ℕ) (hN : N ≤ 2 ^ s) (scalar : EntryIndex width target → R)
    (output : (v : Party) → Fin u → BitString (targetWidth target v)) :
    absorb first (fun e => u * s + payload e)
        (packedLocalMap (s := s) width target payload scalar output) =
      ∑ x : SequenceFields (u := u) width payload,
        ∏ v : Party, ∏ i : Fin u, scalar ⟨x.1.val i, v, fun e => x.2 e.val i, output v i⟩ :=
  (contract_eq_absorb first _ _).symm.trans
    (contract_selectors width target payload hN scalar output)

end Cslib.Circuits.Frontier.SixPartyLayout

end
