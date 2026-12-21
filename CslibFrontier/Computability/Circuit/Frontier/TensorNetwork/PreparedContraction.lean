/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors

/-!
# Fixed hidden assignments and prepared contraction records

A terminal coefficient is the sum over one family of hidden choices. At
each choice we retain the original tensor assignments, local map occurrences
and their scalar table indices. Composing contractions uses one earlier hidden
choice per intermediate position. The tensor identity concerns values only.
Clients that read prepared fields must separately establish their address laws.

## Main definitions

* `Compressor.LocalMapParameters` describes a fixed table and its copy count.
* `Compressor.LocalMapParameters.value` multiplies the selected scalars.
* `ShrinkPacking.PreparedWord` pairs a bit field with its width.
* `ShrinkPacking.PreparedContraction` records a finite sum of products for each output.
* `PreparedContraction.identity` has one hidden choice and no maps.
* `PreparedContraction.composeFiber` identifies original owners through an intermediate vertex.
* `PreparedContraction.append` substitutes the earlier sums into the later products.
* `PreparedContraction.rekey` changes record keys without changing the tensor identity.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Compressor

/-- The fixed scalar table and copy count associated with a local map. -/
structure LocalMapParameters (K : Type) where
  /-- The number of selected copies on success. -/
  copies : ℕ
  /-- The index type of the fixed table. -/
  Parameter : Type
  /-- The value at each base-table index. -/
  scalar : Parameter → K

/-- Evaluate the selected scalar product, or zero if admission failed. -/
def LocalMapParameters.value {K : Type} [CommMonoid K] [Zero K] (P : LocalMapParameters K)
    (labels : Option (Fin P.copies → P.Parameter)) : K :=
  SixPartyLayout.evalEntry P.scalar labels

end Cslib.Circuits.Frontier.Compressor

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset Compressor

/-- A prepared bit field with its exact physical width. -/
abbrev PreparedWord := (width : ℕ) × BitString width

/-- Renumbering a family of bit strings preserves each width and word together. -/
theorem PreparedWord.reindex_eq {X Y : Type*} (f : X ≃ Y) (w : X → ℕ)
    (supplied : (b : Y) → BitString (w (f.symm b))) (a : X) :
    (⟨w a, ((Equiv.piCongrLeft' (fun x => BitString (w x)) f).symm supplied) a⟩ :
      PreparedWord) = ⟨w (f.symm (f a)), supplied (f a)⟩ := by
  rw [Equiv.piCongrLeft'_symm_apply]
  exact Sigma.ext (congrArg w (f.symm_apply_apply a).symm) (by simp)

/-- The local contraction data of a chosen physical history. -/
structure PreparedContraction {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    (N : WidthNetwork src dst K) (M : WidthNetwork src' dst' K) (place : V → W)
    (Address : W → Type) where
  /-- The recursive hidden choices at the selected terminal position. -/
  Hidden : W → Type
  /-- Finite enumeration of exactly these choices. -/
  hiddenFinite : ∀ v, Finite (Hidden v)
  /-- The map occurrences owned by this terminal position. -/
  Map : W → Type
  /-- There are finitely many map occurrences. -/
  mapFinite : ∀ v, Finite (Map v)
  /-- The actual record key of each map occurrence. -/
  mapAddress : ∀ v, Map v → Address v
  /-- Each original factor is read on its assignment within the chosen hidden word. -/
  oldAssignment : (v : W) → Hidden v → ((e : F) → BitString (M.width e)) →
    {u : V // place u = v} → ((e : E) → BitString (N.width e))
  /-- The value of an actual installed map on these arguments. -/
  mapValue : (v : W) → Hidden v → ((e : F) → BitString (M.width e)) → Map v → K
  /-- The fixed base-table alphabet for this addressed map. -/
  mapParameters : ∀ v, Map v → LocalMapParameters K
  /-- Exact base parameters selected at this occurrence on the fixed assignment. -/
  selectParameters : (v : W) → Hidden v → ((e : F) → BitString (M.width e)) →
    (m : Map v) → Option (Fin (mapParameters v m).copies → (mapParameters v m).Parameter)
  /-- The whole map factor equals the product of the selected base-table coefficients. -/
  mapValue_eq : ∀ v h bits m,
    mapValue v h bits m = (mapParameters v m).value (selectParameters v h bits m)
  /-- The word prepared at this key, when the record carries a field. -/
  prepare : (v : W) → Hidden v → ((e : F) → BitString (M.width e)) →
    Address v → Option PreparedWord
  /-- Summing the prepared products recovers the exact selected tensor. -/
  correct : ∀ v bits,
    letI := Fintype.ofFinite (Hidden v)
    letI := Fintype.ofFinite (Map v)
    letI := Fintype.ofFinite {u : V // place u = v}
    M.tensor v bits = ∑ h : Hidden v,
      (∏ u : {u : V // place u = v}, N.tensor u.val (oldAssignment v h bits u)) *
        ∏ m : Map v, mapValue v h bits m

namespace PreparedContraction

variable {V E W F U H K : Type} [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type}

/-- At depth zero there are no hidden or map words. -/
def identity [Finite V] (N : WidthNetwork src dst K) (A : V → Type) :
    PreparedContraction N N id A where
  Hidden := fun _ => Unit
  hiddenFinite _ := inferInstance
  Map := fun _ => Empty
  mapFinite _ := inferInstance
  mapAddress _ := Empty.elim
  oldAssignment _ _ bits _ := bits
  mapValue _ _ _ := Empty.elim
  mapParameters _ := Empty.elim
  selectParameters _ _ _ m := m.elim
  mapValue_eq _ _ _ m := m.elim
  prepare _ _ _ _ := none
  correct v bits := by
    let : Unique {u : V // id u = v} := Unique.subtypeEq v
    simp only [Fintype.sum_unique, Fintype.prod_empty, Fintype.prod_unique, mul_one]
    rfl

/-- The original fiber is the dependent union of all intermediate owner fibers. -/
def composeFiber (first : V → W) (last : W → U) (v : U) :
    {u : V // (last ∘ first) u = v} ≃
      (mid : {z : W // last z = v}) × {u : V // first u = mid.val} :=
  (Equiv.sigmaSubtypeFiberEquivSubtype first (p := fun u => (last ∘ first) u = v)
    (q := fun z => last z = v) fun _ => Iff.rfl).symm

/-- Compose the exact hidden choices. The later record decoder distinguishes
words owned by the preceding position from words prepared at the later stage. -/
def append [Finite V] [Finite W]
    (a : PreparedContraction N M first A) (b : PreparedContraction M T last B)
    (earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v)
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) :
    PreparedContraction N T (last ∘ first) B where
  Hidden v := b.Hidden v × ((m : {mid : W // last mid = v}) → a.Hidden m.val)
  hiddenFinite v := by
    let : Finite (b.Hidden v) := b.hiddenFinite v
    let (m : {mid : W // last mid = v}) : Finite (a.Hidden m.val) := a.hiddenFinite m.val
    infer_instance
  Map v := b.Map v ⊕ ((m : {mid : W // last mid = v}) × a.Map m.val)
  mapFinite v := by
    let : Finite (b.Map v) := b.mapFinite v
    let (m : {mid : W // last mid = v}) : Finite (a.Map m.val) := a.mapFinite m.val
    infer_instance
  mapAddress v
    | .inl m => b.mapAddress v m
    | .inr ⟨mid, m⟩ => earlierKey v mid (a.mapAddress mid.val m)
  oldAssignment v h bits u :=
    let x := composeFiber first last v u
    a.oldAssignment x.1.val (h.2 x.1) (b.oldAssignment v h.1 bits x.1) x.2
  mapValue v h bits
    | .inl m => b.mapValue v h.1 bits m
    | .inr ⟨mid, m⟩ => a.mapValue mid.val (h.2 mid) (b.oldAssignment v h.1 bits mid) m
  mapParameters v
    | .inl m => b.mapParameters v m
    | .inr ⟨mid, m⟩ => a.mapParameters mid.val m
  selectParameters v h bits
    | .inl m => b.selectParameters v h.1 bits m
    | .inr ⟨mid, m⟩ => a.selectParameters mid.val (h.2 mid) (b.oldAssignment v h.1 bits mid) m
  mapValue_eq v h bits m := by
    cases m with
    | inl m => exact b.mapValue_eq _ _ _ m
    | inr m => exact a.mapValue_eq _ _ _ m.2
  prepare v h bits key := match decode v key with
    | none => b.prepare v h.1 bits key
    | some ⟨mid, localKey⟩ =>
      a.prepare mid.val (h.2 mid) (b.oldAssignment v h.1 bits mid) localKey
  correct v bits := by
    classical
    let Mid := {mid : W // last mid = v}
    let : Fintype Mid := Fintype.ofFinite _
    let : Finite (b.Hidden v) := b.hiddenFinite v
    let : Finite (b.Map v) := b.mapFinite v
    let (m : Mid) : Finite (a.Hidden m.val) := a.hiddenFinite m.val
    let (m : Mid) : Finite (a.Map m.val) := a.mapFinite m.val
    let : Fintype (b.Hidden v) := Fintype.ofFinite _
    let : Fintype (b.Map v) := Fintype.ofFinite _
    let (m : Mid) : Fintype (a.Hidden m.val) := Fintype.ofFinite _
    let (m : Mid) : Fintype (a.Map m.val) := Fintype.ofFinite _
    let (m : Mid) : Fintype {u : V // first u = m.val} := Fintype.ofFinite _
    let : Fintype {u : V // (last ∘ first) u = v} := Fintype.ofFinite _
    let oldBits (h : b.Hidden v) (m : Mid) := b.oldAssignment v h bits m
    let prev (h : b.Hidden v) (m : Mid) (q : a.Hidden m.val) :=
      (∏ u : {u : V // first u = m.val}, N.tensor u.val (a.oldAssignment m.val q (oldBits h m) u)) *
        ∏ k : a.Map m.val, a.mapValue m.val q (oldBits h m) k
    -- Use product and sum enumerations in place of the arbitrary finite enumerations.
    let H := b.Hidden v × ((m : Mid) → a.Hidden m.val)
    let J := b.Map v ⊕ ((m : Mid) × a.Map m.val)
    rw [Subsingleton.elim (Fintype.ofFinite H) (inferInstanceAs (Fintype H)),
      Subsingleton.elim (Fintype.ofFinite J) (inferInstanceAs (Fintype J)),
      Fintype.sum_prod_type]
    refine (b.correct v bits).trans (sum_congr rfl fun h _ => ?_)
    have hMid : (∏ m : Mid, M.tensor m.val (oldBits h m)) =
        ∏ m : Mid, ∑ q, prev h m q :=
      prod_congr rfl fun m _ => a.correct m.val (oldBits h m)
    rw [hMid, Fintype.prod_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    have old : (∏ m : Mid, ∏ u : {u : V // first u = m.val},
        N.tensor u.val (a.oldAssignment m.val (q m) (oldBits h m) u)) =
        ∏ u : {u : V // (last ∘ first) u = v},
          let x := composeFiber first last v u
          N.tensor u.val (a.oldAssignment x.1.val (q x.1) (oldBits h x.1) x.2) := by
      let term (x : (m : Mid) × {u : V // first u = m.val}) :=
        N.tensor x.2.val (a.oldAssignment x.1.val (q x.1) (oldBits h x.1) x.2)
      exact (Fintype.prod_sigma term).symm.trans
        (Fintype.prod_equiv (composeFiber first last v) _ term (fun _ => rfl)).symm
    have maps : (∏ m : Mid, ∏ k : a.Map m.val, a.mapValue m.val (q m) (oldBits h m) k) =
        ∏ k : (m : Mid) × a.Map m.val, a.mapValue k.1.val (q k.1) (oldBits h k.1) k.2 := by
      let factor (k : (m : Mid) × a.Map m.val) :=
        a.mapValue k.1.val (q k.1) (oldBits h k.1) k.2
      exact (Fintype.prod_sigma factor).symm
    simp only [prev, prod_mul_distrib, Fintype.prod_sum_type]
    rw [old, maps]
    ac_rfl

/-- Relabel map addresses and look up prepared words through the supplied decoder. -/
def rekey [Finite V] (a : PreparedContraction N M first A) {A' : W → Type}
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) :
    PreparedContraction N M first A' where
  Hidden := a.Hidden
  hiddenFinite := a.hiddenFinite
  Map := a.Map
  mapFinite := a.mapFinite
  mapAddress v m := key v (a.mapAddress v m)
  oldAssignment := a.oldAssignment
  mapValue := a.mapValue
  mapParameters := a.mapParameters
  selectParameters := a.selectParameters
  mapValue_eq := a.mapValue_eq
  prepare v h bits e := (decode v e).bind (a.prepare v h bits)
  correct := a.correct

end PreparedContraction

end Cslib.Circuits.Frontier.ShrinkPacking
