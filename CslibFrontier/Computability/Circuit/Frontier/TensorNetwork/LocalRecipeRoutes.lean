/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeCompose

/-!
# Routes for appended local recipes

`Route.ofOrders` records which upper or lower field supplies each composite
address and which lower owner supplies each old output. The lookup lemmas
follow the address numbering and the dependent sum of the lower owner counts.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe.LocalRecipe.Route

variable {X I : Type} {A : I → Type} {n m : ℕ}
  (decode : X → Option ((i : I) × A i)) (order : X ≃ Fin n)
  (owner : I → ℕ) (lower : ∀ i, A i → ℕ) (counts : Fin m → ℕ)

/-- Route recovered keys to their lower fields, retain the other upper fields,
and enumerate the composite owners in lexicographic order. -/
@[expose] def ofOrders : Route where
  fields := List.ofFn fun i : Fin n =>
    (decode (order.symm i)).elim (.inl i) fun p => .inr (owner p.1, lower p.1 p.2)
  old := List.ofFn fun k : Fin (∑ i, counts i) =>
    (((finSigmaFinEquiv.symm k).1 : ℕ), ((finSigmaFinEquiv.symm k).2 : ℕ))

/-- Lookup at a numbered address tests the decoder on that very address. -/
theorem fields_ofOrders (key : X) :
    (ofOrders decode order owner lower counts).fields[(order key : ℕ)]? =
      some ((decode key).elim (.inl (order key)) fun p => .inr (owner p.1, lower p.1 p.2)) := by
  simp [ofOrders]

/-- Lookup at the combined owner number recovers the two component numbers. -/
theorem old_ofOrders (i : Fin m) (q : Fin (counts i)) :
    (ofOrders decode order owner lower counts).old[(finSigmaFinEquiv ⟨i, q⟩ : ℕ)]? =
      some ((i : ℕ), (q : ℕ)) := by
  let k := finSigmaFinEquiv (⟨i, q⟩ : (a : Fin m) × Fin (counts a))
  have h : k.val < (ofOrders decode order owner lower counts).old.length := by
    simpa only [ofOrders, List.length_ofFn] using k.isLt
  rw [List.getElem?_eq_getElem h]
  simp only [ofOrders, List.getElem_ofFn, Fin.eta, k]
  rw [Equiv.symm_apply_apply]

/-- Appending gives the same physical route when corresponding upper addresses produce the
same optional pair of lower numbers and the lower owner counts agree. -/
theorem ofOrders_eq {X' I' : Type} {A' : I' → Type} {n' m' : ℕ}
    {decode' : X' → Option ((i : I') × A' i)} {order' : X' ≃ Fin n'}
    {owner' : I' → ℕ} {lower' : ∀ i, A' i → ℕ} {counts' : Fin m' → ℕ}
    (width : n' = n) (size : m' = m) (lengths : ∀ i, counts' i = counts (Fin.cast size i))
    (fields : ∀ i, (decode' (order'.symm i)).map (fun p => (owner' p.1, lower' p.1 p.2)) =
      (decode (order.symm (Fin.cast width i))).map (fun p => (owner p.1, lower p.1 p.2))) :
    ofOrders decode' order' owner' lower' counts' = ofOrders decode order owner lower counts := by
  subst m' n'
  obtain rfl : counts' = counts := funext lengths
  unfold ofOrders
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have eq := fields i
  simp only [Fin.cast_refl, id_eq] at eq
  revert eq
  cases decode (order.symm i) <;> cases decode' (order'.symm i) <;> simp

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe.LocalRecipe.Route
