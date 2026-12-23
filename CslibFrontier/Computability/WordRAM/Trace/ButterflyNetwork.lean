/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Foundations.Data.BitString.FinFlip
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The closed tensor network for a cyclic butterfly

Each position has two outgoing arcs and two incoming arcs. Each arc carries one vector
of reserved slot bits, independently of the number of slots. The cursor-zero positions
evaluate their bucket factors. The other positions check local relay equalities.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 13 and 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Circuits.Frontier

/-- Cursor and lane of a bucket or relay. -/
abbrev Position (h : ℕ) := Fin h × Fin (2 ^ h)

/-- One vector-valued stay or flip arc from each position. -/
abbrev Arc (h : ℕ) := Position h × Bool

variable {h : ℕ} {S R : Type*}
local notation "Lane" => Fin (2 ^ h)

private theorem val_prev {k : Fin h} (hk : k.val ≠ 0) :
    ((finRotate h).symm k).val = k.val - 1 := by
  have := k.neZero
  exact coe_finRotate_symm_of_ne_zero (fun e => hk (congrArg Fin.val e))

/-- Follow the selected stay or flip arc. -/
@[expose] def across (k : Fin h) (x : Lane) (flip : Bool) : Lane :=
  if flip then Cslib.BitString.finFlip x k else x

private theorem across_twice (k : Fin h) (x : Lane) (side : Bool) :
    across k (across k x side) side = x := by
  cases side <;> apply Fin.ext <;> simp [across]

private theorem across_mask (m : Lane) (k : Fin h) (x : Lane) :
    across k x (m.val.testBit k.val) = nextLane m k x := by
  apply Fin.ext
  cases hb : m.val.testBit k.val <;> simp [across, nextLane, hb]

/-- Destination cursor and lane of the physical stay or flip arc. -/
@[expose] def target : Arc h → Position h
  | ((cursor, lane), side) => (finRotate h cursor, across cursor lane side)

/-- The incoming arc on the named port at this cursor and lane. -/
@[expose] def incoming (v : Position h) (side : Bool) : Arc h :=
  (((finRotate h).symm v.1, across ((finRotate h).symm v.1) v.2 side), side)

/-- The incoming arc on a port ends at the named position. -/
theorem target_incoming (v : Position h) (side : Bool) : target (incoming v side) = v := by
  simp only [incoming, target, Equiv.apply_symm_apply, across_twice]

/-- The four arcs at a position: the outgoing stay and flip arcs, then the incoming stay and
flip arcs. -/
@[expose] def packetArc (v : Position h) : Fin 4 → Arc h :=
  ![(v, false), (v, true), incoming v false, incoming v true]

/-- Select the occupied side of each vector slot at the named cursor. -/
@[expose] def selected (mask : S → Lane) (k : Fin h) (port : Bool → S → Bool) : S → Bool :=
  fun s => port ((mask s).val.testBit k.val) s

/-- Local padding, launch and relay constraints for the two physical port pairs. -/
@[expose] def checks (mask : S → Lane) (occupied : Lane → S → Bool) (v : Position h)
    (out inc : Bool → S → Bool) : Prop :=
  (∀ s side, side ≠ (mask s).val.testBit v.1.val → out side s = false) ∧
    if v.1.val = 0 then ∀ s, occupied v.2 s = false → selected mask v.1 out s = false
    else selected mask v.1 out = selected mask ((finRotate h).symm v.1) inc

open scoped Classical in
private noncomputable def entry [Zero R] [One R] (mask : S → Lane)
    (occupied : Lane → S → Bool) (factor : Lane → (S → Bool) → (S → Bool) → R)
    (v : Position h) (out inc : Bool → S → Bool) : R :=
  if checks mask occupied v out inc then
    if v.1.val = 0 then
      factor v.2 (selected mask v.1 out) (selected mask ((finRotate h).symm v.1) inc)
    else 1
  else 0

/-- The closed cyclic butterfly. A cursor-zero factor receives its two actual physical
ports. All other tensor entries are Boolean relay tests. -/
noncomputable def network [Zero R] [One R] (mask : S → Lane) (occupied : Lane → S → Bool)
    (factor : Lane → (S → Bool) → (S → Bool) → R) :
    TensorNetwork R (S → Bool) (Position h) (Arc h) where
  src := Prod.fst
  tgt := target
  tensor v x := entry mask occupied factor v (fun b => x (v, b)) (fun b => x (incoming v b))
  tensor_congr v x y hl := by
    have ho : (fun b => x (v, b)) = fun b => y (v, b) := funext fun b => hl (v, b) (Or.inl rfl)
    have hi : (fun b => x (incoming v b)) = fun b => y (incoming v b) :=
      funext fun b => hl (incoming v b) (Or.inr (target_incoming v b))
    rw [ho, hi]

/-- A physical arc starts at the position stored with its port. -/
theorem network_src [Zero R] [One R] (mask : S → Lane) (occupied : Lane → S → Bool)
    (factor : Lane → (S → Bool) → (S → Bool) → R) :
    (network mask occupied factor).src = Prod.fst := by simp only [network]

/-- A physical arc ends at the next cursor on its stay or flip lane. -/
theorem network_tgt [Zero R] [One R] (mask : S → Lane) (occupied : Lane → S → Bool)
    (factor : Lane → (S → Bool) → (S → Bool) → R) :
    (network mask occupied factor).tgt = target := by simp only [network]

open scoped Classical in
/-- Away from cursor zero the tensor entry is the indicator of the two-port routing checks. -/
theorem tensor_of_relay [Zero R] [One R] (mask : S → Lane) (occupied : Lane → S → Bool)
    (factor : Lane → (S → Bool) → (S → Bool) → R) (v : Position h) (hv : v.1.val ≠ 0)
    (bits : Arc h → S → Bool) :
    (network mask occupied factor).tensor v bits =
      if checks mask occupied v (fun b => bits (v, b)) (fun b => bits (incoming v b)) then 1
      else 0 := by
  simp only [network, entry, ite_eq_right hv]

open scoped Classical in
/-- At cursor zero, the network checks physical padding and applies the local factor
to the two vectors reconstructed from their scheduled sides. -/
theorem tensor_of_bucket [Zero R] [One R] (mask : S → Lane) (occupied : Lane → S → Bool)
    (factor : Lane → (S → Bool) → (S → Bool) → R) (v : Position h) (hv : v.1.val = 0)
    (bits : Arc h → S → Bool) :
    (network mask occupied factor).tensor v bits =
      if checks mask occupied v (fun b => bits (v, b)) (fun b => bits (incoming v b)) then
        factor v.2 (selected mask v.1 (fun b => bits (v, b)))
          (selected mask ((finRotate h).symm v.1) (fun b => bits (incoming v b)))
      else 0 := by
  simp only [network, entry, ite_eq_left hv]

/-- Every physical position has exactly two outgoing and two incoming vector-valued arcs,
including when the cursor cycle has length one. -/
theorem card_ports [Zero R] [One R] (mask : S → Lane) (occupied : Lane → S → Bool)
    (factor : Lane → (S → Bool) → (S → Bool) → R) (v : Position h) :
    let N := network mask occupied factor
    Nat.card {e : Arc h // N.src e = v} = 2 ∧ Nat.card {e : Arc h // N.tgt e = v} = 2 := by
  let out : {e : Arc h // e.1 = v} ≃ Bool := {
    toFun := fun e => e.val.2
    invFun := fun b => ⟨(v, b), rfl⟩
    left_inv := by
      rintro ⟨⟨x, b⟩, rfl⟩
      rfl
    right_inv := fun _ => rfl }
  let inc : {e : Arc h // target e = v} ≃ Bool := {
    toFun := fun e => e.val.2
    invFun := fun b => ⟨incoming v b, target_incoming v b⟩
    left_inv := by
      rintro ⟨⟨⟨k, l⟩, b⟩, hv⟩
      apply Subtype.ext
      subst v
      simp only [target, incoming, Equiv.symm_apply_apply, across_twice]
    right_inv := fun _ => rfl }
  exact ⟨(Nat.card_congr out).trans (by simp), (Nat.card_congr inc).trans (by simp)⟩

private abbrev unpack (x : Arc h → S → Bool) : ArcBits h S := fun k l b => x ((k, l), b)

private theorem checks_iff (hh : 0 < h) (mask : S → Lane) (occupied : Lane → S → Bool)
    (x : Arc h → S → Bool) :
    (∀ v, checks mask occupied v (fun b => x (v, b)) (fun b => x (incoming v b))) ↔
      Local hh mask occupied (unpack x) := by
  constructor
  · intro ok
    constructor
    · intro lane s hv
      exact (ite_eq_left rfl ▸ (ok (⟨0, hh⟩, lane)).2) s hv
    · intro k j hj lane s
      let dst := nextLane (mask s) k lane
      have hz : j.val ≠ 0 := by omega
      have hp : (finRotate h).symm j = k := by
        apply Fin.ext
        rw [val_prev hz]
        omega
      have he := (ite_eq_right hz ▸ (ok (j, dst)).2)
      have hs := congrFun he s
      simpa [selected, unpack, incoming, hp, across_mask, dst, nextLane_twice] using hs
    · intro k lane side s hs
      exact (ok (k, lane)).1 s side hs
  · intro ok v
    refine ⟨fun s side hs => ok.padding v.1 v.2 side s hs, ?_⟩
    by_cases hz : v.1.val = 0
    · rw [ite_eq_left hz]
      have hv : v.1 = ⟨0, hh⟩ := Fin.ext hz
      intro s hs
      change x ((v.1, v.2), (mask s).val.testBit v.1.val) s = false
      rw [hv]
      exact ok.vacant v.2 s hs
    · rw [ite_eq_right hz]
      let k := (finRotate h).symm v.1
      have ht : v.1.val = k.val + 1 := by
        dsimp [k]
        rw [val_prev hz]
        omega
      funext s
      have he := ok.relay k v.1 ht (nextLane (mask s) k v.2) s
      simpa [incoming, selected, across_mask, nextLane_twice, k, unpack] using he

private def validEquiv (hh : 0 < h) (mask : S → Lane) (occupied : Lane → S → Bool) :
    {x : Arc h → S → Bool // Local hh mask occupied (unpack x)} ≃
      {a : ArcBits h S // Local hh mask occupied a} where
  toFun x := ⟨unpack x.val, x.property⟩
  invFun a := ⟨fun ⟨⟨k, l⟩, b⟩ => a.val k l b, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem product_valid [CommSemiring R] (hh : 0 < h) (mask : S → Lane)
    (occupied : Lane → S → Bool) (factor : Lane → (S → Bool) → (S → Bool) → R)
    (x : Arc h → S → Bool) (hx : Local hh mask occupied (unpack x)) :
    ∏ v : Position h, (network mask occupied factor).tensor v x =
      ∏ l : Lane, factor l (launchBit hh mask (unpack x) l) (arrivalBit hh mask (unpack x) l) := by
  classical
  have hall := (checks_iff hh mask occupied x).mpr hx
  rw [Fintype.prod_prod_type]
  let zero : Fin h := ⟨0, hh⟩
  rw [Finset.prod_eq_single zero]
  · apply Finset.prod_congr rfl
    intro l _
    change entry mask occupied factor (zero, l) _ _ = _
    rw [entry, ite_eq_left (hall _), ite_eq_left rfl]
    congr 1
    funext s
    change x (incoming (zero, l) _) s = _
    let last : Fin h := ⟨h - 1, by omega⟩
    have hv : (finRotate h).symm zero = last := by
      apply (finRotate h).symm_apply_eq.mpr
      cases h with
      | zero => omega
      | succ n => exact finRotate_last'.symm
    simp only [incoming, hv]
    change x ((last, across last l ((mask s).val.testBit last.val)), _) s =
      x ((last, nextLane (mask s) last l), _) s
    rw [across_mask]
  · intro j _ hj
    have hz : j.val ≠ 0 := fun e => hj (Fin.ext e)
    apply Finset.prod_eq_one
    intro l _
    change entry mask occupied factor (j, l) _ _ = 1
    rw [entry, ite_eq_left (hall _), ite_eq_right hz]
  · simp

/-- The contraction of the closed four-incidence tensor network, summing over all arc
labels, is the original sum of products on bucket bits. Invalid or unoccupied relay
choices are handled entirely by the local tensor entries. -/
theorem contraction_network [CommSemiring R] [Fintype (S → Bool)] (hh : 0 < h)
    (mask : S → Lane) (occupied : Lane → S → Bool) [Fintype (BucketBits occupied)]
    (factor : Lane → (S → Bool) → (S → Bool) → R) :
    (network mask occupied factor).contraction =
      ∑ d : BucketBits occupied, ∏ l : Lane, factor l (d.val l)
        (fun s => d.val ((route (mask s) h).symm l) s) := by
  classical
  let total (x : Arc h → S → Bool) := ∏ v : Position h, (network mask occupied factor).tensor v x
  let good (x : Arc h → S → Bool) := Local hh mask occupied (unpack x)
  unfold TensorNetwork.contraction
  change ∑ x, total x = _
  rw [← Fintype.sum_subtype_add_sum_subtype good total]
  have hz (x : {x // ¬good x}) : total x.val = 0 := by
    have hn := mt (checks_iff hh mask occupied x.val).mp x.property
    push Not at hn
    obtain ⟨v, hv⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    change entry mask occupied factor v _ _ = 0
    rw [entry, ite_eq_right hv]
  have hsum : ∑ x : {x // ¬good x}, total x.val = 0 := Finset.sum_eq_zero fun x _ => hz x
  rw [hsum, add_zero]
  rw [← contraction_eq hh mask occupied factor]
  apply Fintype.sum_equiv (validEquiv hh mask occupied)
  exact fun x => product_valid hh mask occupied factor x.val x.property

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
