/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagCachePolyTime
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPolyTime
import CslibFrontier.Computability.Circuit.Encoding.CodeLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinarySearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumMatch

/-!
# Argument descent on a circuit DAG in polynomial time

`Dag.argDesc` (in `CircuitDagConsumer`) finds argument slot `k` of node `i`, as a pair
`(gate, operand)`, by descending through the DAG: a composite node passes the slot to one child
and shifts the gate index by the gates placed before it, and a balanced node halves its interval
of members. This file shows that the descent is polynomial-time on the DAGs
`Dag WireExpr SubstExpr AugFamily` of the register-trace compiler, encoded by `eAugDag`, with the
size cache `eDagCache`, for every encoded DAG and cache.

The recursion is replaced by a loop whose state is the current node, slot and gate offset, or a
result. The node index is a child index stored in the DAG (or the start), and the slot never grows.
Each step adds to the gate offset a cached gate count, a cached gate count times the slot's
quotient by a cached argument count, the gate count of the members before the slot, or the shift of
a halving loop of `dagBalFuel` steps. So at each step the binary width of the offset grows by an
amount polynomial in the encodings of the DAG, the cache and the slot, and `iterateWith_spec` gives
a polynomial-time run for a unary fuel.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.argDesc_polyTime`: `Dag.argDesc` is
  polynomial-time in a unary fuel and node index and a binary slot.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Circuit (argSlots)

private theorem dagSlotShift_apply (s g a : ℕ) : dagSlotShift s (g, a) = (g + s, a) := rfl

private theorem dagSlotShift_comp (m n : ℕ) :
    dagSlotShift m ∘ dagSlotShift n = dagSlotShift (m + n) := by
  funext ⟨g, a⟩
  simp only [Function.comp_apply, dagSlotShift_apply, Nat.add_assoc, Nat.add_comm n m]

section Rules

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem dagSlotShift_polyTime {off : γ → ℕ} {p : γ → ℕ × ℕ}
    (hoff : ComputableInPolyTime off encIn encNat)
    (hp : ComputableInPolyTime p encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => dagSlotShift (off x) (p x)) encIn (encProd encNat encNat) := by
  simp only [dagSlotShift, Prod.map]
  polytime

/-- Locating the member of a family that holds an argument slot is polynomial-time. -/
private theorem locateBlock_aritySum_polyTime {fam : γ → AugFamily} {k x : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hk : ComputableInPolyTime k encIn encNat) (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun z => Algorithms.Lean.locateBlock (fam z).aritySum (k z) (x z))
      encIn encNat :=
  Algorithms.Lean.computableInPolyTime_locateBlock hfam hk hx
    (augFamily_aritySum_polyTime (fst _ _) (snd _ _))

end Rules

attribute [local fun_prop]
  binary_add' binary_sub' binary_div' binary_mod' argSlots_polyTime augFamily_memberCode_polyTime
  augFamily_sizeSum_polyTime augFamily_aritySum_polyTime dagCache_size_polyTime
  dagCache_arity_polyTime dagBalFuel_polyTime dagBalSize_polyTime dagBalArity_polyTime
  dagSlotShift_polyTime locateBlock_aritySum_polyTime

/-! ### Halving a balanced interval -/

/-- State of the halving loop for `dagBalArg`: still halving `(lo, len, i, gOff)`, finished at a
leaf with `.inl res`, or passed to the operator node with `.inr (i', gOff')`. -/
private abbrev BalArgState := (ℕ × ℕ × ℕ × ℕ) ⊕ (Option (ℕ × ℕ) ⊕ (ℕ × ℕ))

private abbrev eBalArgState : BalArgState ↪ List Bool :=
  encSum (encProd encNat (encProd encNat (encProd encNat encNat)))
    (encSum (encOption (encProd encNat encNat)) (encProd encNat encNat))

private def balArgStep (par : AugFamily × ℕ × ℕ) : BalArgState → BalArgState
  | .inr done => .inr done
  | .inl (lo, len, i, gOff) =>
    if len ≤ 1 then
      .inr (.inl (((argSlots (DagCodeFamily.member par.1 lo).1)[i]?).map (dagSlotShift gOff)))
    else
      let h := len / 2
      let aL := dagBalArity par.2.2 par.1 lo h
      let aR := dagBalArity par.2.2 par.1 (lo + h) (len - h)
      let sL := dagBalSize par.2.1 par.1 lo h
      let sR := dagBalSize par.2.1 par.1 (lo + h) (len - h)
      if i < aL + aR then
        if i < aL then .inl (lo, h, i, gOff)
        else .inl (lo + h, len - h, i - aL, gOff + sL)
      else
        .inr (.inr (i - (aL + aR), gOff + (sL + sR)))

/-- `fuel` halving steps from the interval `[lo, lo + len)`, slot `i` and offset `gOff`: a leaf
result, or a slot of the operator node with its offset. -/
private def balArgRun (fam : AugFamily) (sop aop fuel lo len i gOff : ℕ) :
    Option (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  match (balArgStep (fam, sop, aop))^[fuel] (.inl (lo, len, i, gOff)) with
  | .inl _ => .inl none
  | .inr done => done

private theorem balArgRun_eq (fam : AugFamily) (sop aop : ℕ) (opArg : ℕ → Option (ℕ × ℕ)) :
    ∀ fuel lo len i gOff,
      (dagBalArg fam sop aop opArg fuel lo len i).map (dagSlotShift gOff) =
        match balArgRun fam sop aop fuel lo len i gOff with
        | .inl res => res
        | .inr (i', gOff') => (opArg i').map (dagSlotShift gOff')
  | 0, _, _, _, _ => by simp [dagBalArg, balArgRun]
  | fuel + 1, lo, len, i, gOff => by
    rw [dagBalArg, balArgRun, Function.iterate_succ_apply, balArgStep]
    simp only [dagSlotCat, dagCat]
    split_ifs with hlen htot hL
    · rw [Function.iterate_fixed rfl]
    · simpa [balArgRun] using balArgRun_eq fam sop aop opArg fuel lo (len / 2) i gOff
    · rw [Option.map_map, dagSlotShift_comp]
      simpa [balArgRun] using balArgRun_eq fam sop aop opArg fuel (lo + len / 2) (len - len / 2)
        (i - dagBalArity aop fam lo (len / 2)) (gOff + dagBalSize sop fam lo (len / 2))
    · rw [Function.iterate_fixed rfl, Option.map_map, dagSlotShift_comp]

private theorem balArgStep_polyTime :
    ComputableInPolyTime (fun q : (AugFamily × ℕ × ℕ) × BalArgState => balArgStep q.1 q.2)
      (encProd (encProd eAugFamily (encProd encNat encNat)) eBalArgState) eBalArgState := by
  unfold balArgStep
  sum_match_to_elim
  simp only [DagCodeFamily.member]
  polytime

private theorem mem_argSlots_lt :
    ∀ {xs : List (Circuits.Boolean.Op × List ℕ)} {g a : ℕ}, (g, a) ∈ argSlots xs →
      g < xs.length ∧ a < dagArity xs
  | [], _, _, h => by simp [argSlots] at h
  | x :: xs, g, a, h => by
    rw [argSlots, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨j, hj, hpair⟩ := List.mem_map.mp h1
      simp only [List.mem_range, Prod.mk.injEq] at hj hpair
      obtain ⟨rfl, rfl⟩ := hpair
      simp only [List.length_cons, dagArity, List.map_cons, List.sum_cons]
      omega
    · obtain ⟨⟨g', a'⟩, hmem, hpair⟩ := List.mem_map.mp h2
      simp only [Prod.map_apply, Nat.succ_eq_add_one, id_eq, Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have ih := mem_argSlots_lt hmem
      simp only [List.length_cons, dagArity, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem member_argSlot_size {fam : AugFamily} {t g a : ℕ}
    (h : (g, a) ∈ argSlots (DagCodeFamily.member fam t).1) :
    g.size ≤ (eAugFamily fam).length + 10 ∧ a.size ≤ (eAugFamily fam).length + 10 := by
  obtain ⟨hg, ha⟩ := mem_argSlots_lt h
  have hb := AugFamily.size_memberCode_le fam t
  exact ⟨(Nat.size_le_size hg.le).trans hb.1, (Nat.size_le_size ha.le).trans hb.2.2⟩

-- Both descents return a possibly absent gate and argument index.
private def argResultBound (G A : ℕ) : Option (ℕ × ℕ) → Prop
  | none => True
  | some (g, a) => g.size ≤ G ∧ a.size ≤ A

private theorem argResultBound.mono {G A G' A' : ℕ} {res : Option (ℕ × ℕ)}
    (h : argResultBound G A res) (hg : G ≤ G') (ha : A ≤ A') : argResultBound G' A' res := by
  cases res with
  | none => trivial
  | some _ => exact ⟨h.1.trans hg, h.2.trans ha⟩

private theorem argResultBound.shifted {G A : ℕ} (xs : List (ℕ × ℕ)) (j off : ℕ)
    (hoff : off.size < G) (mem : ∀ g a, (g, a) ∈ xs → g.size < G ∧ a.size ≤ A) :
    argResultBound G A ((xs[j]?).map (dagSlotShift off)) := by
  rcases hslot : xs[j]? with _ | ⟨g, a⟩
  · trivial
  · obtain ⟨hg, ha⟩ := mem g a (List.mem_of_getElem? hslot)
    exact ⟨(Nat.size_add_le_max g off).trans (max_lt hg hoff), ha⟩

-- One invariant controls the encoding during the loop and the size of its
-- final result. Only the accumulated gate offset can grow between steps.
private def balArgBound (fam : AugFamily) (sop lo len i gOff s : ℕ) (st : BalArgState) : Prop :=
  let delta := (lo + len).size + sop.size + (eAugFamily fam).length + 30
  match st with
  | .inl (lo', len', i', gOff') =>
    lo' + len' ≤ lo + len ∧ len' ≤ len ∧ i' ≤ i ∧ gOff'.size ≤ gOff.size + s * delta
  | .inr (.inl res) => argResultBound (gOff.size + s * delta + (eAugFamily fam).length + 10)
      ((eAugFamily fam).length + 10) res
  | .inr (.inr (i', gOff')) =>
    i' ≤ i ∧ gOff'.size ≤ gOff.size + s * delta

private theorem balArgBound.step {fam : AugFamily} {sop lo len i gOff s : ℕ}
    {st : BalArgState} (aop : ℕ) (h : balArgBound fam sop lo len i gOff s st) :
    balArgBound fam sop lo len i gOff (s + 1) (balArgStep (fam, sop, aop) st) := by
  dsimp only [balArgBound] at h ⊢
  set D0 := (lo + len).size + sop.size + (eAugFamily fam).length + 30
  have hmul : (s + 1) * D0 = s * D0 + D0 := Nat.succ_mul s D0
  rcases st with ⟨lo', len', i', gOff'⟩ | res | ig
  · obtain ⟨hll, hlen', hi', hg'⟩ := h
    have hsz (a b : ℕ) (hab : a + b ≤ lo + len) :
        (dagBalSize sop fam a b).size ≤ D0 - 5 := by
      have := size_dagBalSize_le sop fam a b
      have := Nat.size_le_size hab
      omega
    dsimp only [balArgStep]
    split_ifs with h1 h2 h3
    · refine argResultBound.shifted _ i' gOff' (by omega) fun g a ha => ?_
      have := member_argSlot_size ha
      omega
    · exact ⟨by omega, by omega, hi', by omega⟩
    · have := hsz lo' (len' / 2) (by omega)
      have := Nat.size_add_le_max gOff' (dagBalSize sop fam lo' (len' / 2))
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have := hsz lo' (len' / 2) (by omega)
      have := hsz (lo' + len' / 2) (len' - len' / 2) (by omega)
      have := Nat.size_add_le_max (dagBalSize sop fam lo' (len' / 2))
        (dagBalSize sop fam (lo' + len' / 2) (len' - len' / 2))
      have := Nat.size_add_le_max gOff'
        (dagBalSize sop fam lo' (len' / 2) +
          dagBalSize sop fam (lo' + len' / 2) (len' - len' / 2))
      exact ⟨by omega, by omega⟩
  · exact argResultBound.mono h (by omega) le_rfl
  · exact ⟨h.1, by omega⟩

private theorem balArgRun_bound (fam : AugFamily) (sop aop fuel lo len i gOff : ℕ) :
    balArgBound fam sop lo len i gOff fuel ((balArgStep (fam, sop, aop))^[fuel]
      (.inl (lo, len, i, gOff))) := by
  induction fuel with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl, by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step aop

@[local fun_prop]
private theorem balArgRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {fam : γ → AugFamily} {sop aop fuel lo len i gOff : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hsop : ComputableInPolyTime sop encIn encNat)
    (haop : ComputableInPolyTime aop encIn encNat)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat)
    (hgOff : ComputableInPolyTime gOff encIn encNat) :
    ComputableInPolyTime
      (fun x => balArgRun (fam x) (sop x) (aop x) (fuel x) (lo x) (len x) (i x) (gOff x))
      encIn (encSum (encOption (encProd encNat encNat)) (encProd encNat encNat)) := by
  let delta : γ → ℕ := fun x =>
    (lo x + len x).size + (sop x).size + (eAugFamily (fam x)).length + 30
  have hiter := (iterateWith_spec (step := balArgStep)
    (init := fun x => (.inl (lo x, len x, i x, gOff x) : BalArgState))
    (hfam.prod (hsop.prod haop)) hfuel (by polytime) balArgStep_polyTime
    (fun x => balArgBound (fam x) (sop x) (lo x) (len x) (i x) (gOff x))
    (fun x => ⟨le_rfl, le_rfl, le_rfl, by simp⟩)
    (fun x _ _ _ h => h.step (aop x))
    (size := fun x => 16 * ((lo x + len x).size + (i x).size + (gOff x).size +
        fuel x * delta x + (eAugFamily (fam x)).length + 30) + 20)
    (by growth_poly [binary_add' hlo hlen, fun n : ℕ => (length_encNat_eq_size n).symm])
    (fun x s st hs hok => by
      dsimp only [balArgBound] at hok
      have hsd : s * delta x ≤ fuel x * delta x := Nat.mul_le_mul_right _ hs
      dsimp only [delta] at hsd ⊢
      rcases st with ⟨lo', len', i', gOff'⟩ | (none | ⟨g, a⟩) | ⟨i', gOff'⟩
      · obtain ⟨hll, _, hi', hg'⟩ := hok
        have hlos : lo'.size ≤ (lo x + len x).size := Nat.size_le_size (by omega)
        have hlens : len'.size ≤ (lo x + len x).size := Nat.size_le_size (by omega)
        have his : i'.size ≤ (i x).size := Nat.size_le_size hi'
        enc_len [length_encNat_eq_size]
      · enc_len [encOption_none]
      · dsimp only [argResultBound] at hok
        enc_len [encOption_some, length_encNat_eq_size]
      · have his : i'.size ≤ (i x).size := Nat.size_le_size hok.1
        enc_len [length_encNat_eq_size])).1
  unfold balArgRun
  sum_match_to_elim
  exact sumElimWithInput (left := fun _ _ => .inl none) (right := fun _ r => r) hiter
    (const _) (snd _ _)

/-! ### The descent loop -/

/-- State of the argument descent: at node `i` with slot `k` and gate offset `gOff` as
`.inl (i, k, gOff)`, or finished with a result as `.inr res`. -/
private abbrev ArgState := (ℕ × ℕ × ℕ) ⊕ Option (ℕ × ℕ)

private abbrev eArgState : ArgState ↪ List Bool :=
  encSum (encProd encUnary (encProd encNat encNat)) (encOption (encProd encNat encNat))

/-- One step of the argument descent at a node, for slot `k` at gate offset `gOff`. -/
private def argNodeStep (K : DagCache) (k gOff : ℕ) :
    DagNode WireExpr SubstExpr AugFamily → ArgState
  | .leaf _ cd => .inr (((argSlots cd.1)[k]?).map (dagSlotShift gOff))
  | .gen _ fam t => .inr (((argSlots (DagCodeFamily.member fam t).1)[k]?).map (dagSlotShift gOff))
  | .comp _ d c =>
    if k < K.arity c then .inl (c, k, gOff) else .inl (d, k - K.arity c, gOff + K.size c)
  | .append _ c d =>
    if k < K.arity c then .inl (c, k, gOff) else .inl (d, k - K.arity c, gOff + K.size c)
  | .replicate _ m c =>
    if 0 < K.arity c ∧ k / K.arity c < m then
      .inl (c, k % K.arity c, gOff + k / K.arity c * K.size c)
    else .inr none
  | .parallel _ _ a b =>
    if k < K.arity a then .inl (a, k, gOff) else .inl (b, k - K.arity a, gOff + K.size a)
  | .wire .. => .inr none
  | .subst .. => .inr none
  | .pi _ m fam =>
    if k < memberAritySum fam m then
      let t := Algorithms.Lean.locateBlock (memberAritySum fam) m k
      .inr (((argSlots (DagCodeFamily.member fam t).1)[k - memberAritySum fam t]?).map
        (dagSlotShift (gOff + memberSizeSum fam t)))
    else .inr none
  | .balanced _ op unit m fam =>
    if m = 0 then .inl (unit, k, gOff)
    else
      match balArgRun fam (K.size op) (K.arity op) (dagBalFuel m) 0 m k gOff with
      | .inl res => .inr res
      | .inr (k', gOff') => .inl (op, k', gOff')
  | .propagate count =>
    if k < 4 * count then .inr (some (gOff + (2 * (k / 4) + 1 + k % 4 / 2), k % 4 % 2))
    else .inr none

private def argDescStep (par : Dag WireExpr SubstExpr AugFamily × DagCache) :
    ArgState → ArgState
  | .inr res => .inr res
  | .inl (i, k, gOff) => (par.1.nodes[i]?).elim (.inr none) (argNodeStep par.2 k gOff)

private def argStateResult : ArgState → Option (ℕ × ℕ)
  | .inl _ => none
  | .inr res => res

private theorem argDesc_eq_iterate (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache) :
    ∀ fuel i k gOff,
      (D.argDesc K fuel i k).map (dagSlotShift gOff) =
        argStateResult ((argDescStep (D, K))^[fuel] (.inl (i, k, gOff)))
  | 0, _, _, _ => rfl
  | fuel + 1, i, k, gOff => by
    have hfix (res : Option (ℕ × ℕ)) : (argDescStep (D, K))^[fuel] (.inr res) = .inr res :=
      Function.iterate_fixed rfl fuel
    rw [Dag.argDesc, Function.iterate_succ_apply, argDescStep]
    cases hx : D.nodes[i]? with
    | none => simp [hfix, argStateResult]
    | some nd =>
      cases nd with dsimp only [Option.elim, argNodeStep]
      | leaf | gen | wire | subst => simp [hfix, argStateResult]
      | comp _ d c | append _ c d | parallel _ _ c d =>
        simp only [dagSlotCat, dagCat]
        split_ifs
        · exact argDesc_eq_iterate D K fuel c k gOff
        · rw [Option.map_map, dagSlotShift_comp]
          exact argDesc_eq_iterate D K fuel d (k - K.arity c) (gOff + K.size c)
      | replicate _ m c =>
        split_ifs
        · rw [Option.map_map, dagSlotShift_comp]
          exact argDesc_eq_iterate D K fuel c (k % K.arity c) (gOff + k / K.arity c * K.size c)
        · simp [hfix, argStateResult]
      | pi _ m fam =>
        simp only [DagCodeFamily.argAt, DagCodeFamily.lookup]
        split_ifs
        · rw [hfix, Option.map_map]
          exact congrArg (Option.map · _) (dagSlotShift_comp gOff _)
        · simp [hfix, argStateResult]
      | balanced _ op unit m fam =>
        split_ifs
        · exact argDesc_eq_iterate D K fuel unit k gOff
        · rw [balArgRun_eq]
          rcases balArgRun fam (K.size op) (K.arity op) (dagBalFuel m) 0 m k gOff with
            res | ⟨k', gOff'⟩
          · rw [hfix]
            rfl
          · exact argDesc_eq_iterate D K fuel op k' gOff'
      | propagate count =>
        split_ifs
        · simp [hfix, argStateResult, dagSlotShift_apply, Nat.add_comm]
        · simp [hfix, argStateResult]

@[local fun_prop]
private theorem argNodeStep_polyTime {γ : Type} {encIn : γ ↪ List Bool} {K : γ → DagCache}
    {k gOff : γ → ℕ} {nd : γ → DagNode WireExpr SubstExpr AugFamily}
    (hK : ComputableInPolyTime K encIn eDagCache) (hk : ComputableInPolyTime k encIn encNat)
    (hgOff : ComputableInPolyTime gOff encIn encNat)
    (hnd : ComputableInPolyTime nd encIn eAugNode) :
    ComputableInPolyTime (fun x => argNodeStep (K x) (k x) (gOff x) (nd x)) encIn eArgState := by
  have h : ComputableInPolyTime (fun x => DagNode.casesOn (motive := fun _ => ArgState) (nd x)
      (fun n cd => argNodeStep (K x) (k x) (gOff x) (.leaf n cd))
      (fun n fam t => argNodeStep (K x) (k x) (gOff x) (.gen n fam t))
      (fun n d c => argNodeStep (K x) (k x) (gOff x) (.comp n d c))
      (fun n c d => argNodeStep (K x) (k x) (gOff x) (.append n c d))
      (fun n m c => argNodeStep (K x) (k x) (gOff x) (.replicate n m c))
      (fun n p a b => argNodeStep (K x) (k x) (gOff x) (.parallel n p a b))
      (fun n m e => argNodeStep (K x) (k x) (gOff x) (.wire n m e))
      (fun n m ρ => argNodeStep (K x) (k x) (gOff x) (.subst n m ρ))
      (fun n m fam => argNodeStep (K x) (k x) (gOff x) (.pi n m fam))
      (fun n op unit m fam => argNodeStep (K x) (k x) (gOff x) (.balanced n op unit m fam))
      (fun count => argNodeStep (K x) (k x) (gOff x) (.propagate count))) encIn eArgState := by
    apply augNode_cases_polyTime hnd
    all_goals
      simp only [argNodeStep, DagCodeFamily.member, DagCodeFamilySums.memberSizeSum,
        DagCodeFamilySums.memberAritySum]
      try sum_match_to_elim
      polytime
  exact h.of_enc_eq fun x => by cases nd x <;> rfl

private theorem argDescStep_polyTime :
    ComputableInPolyTime
      (fun q : (Dag WireExpr SubstExpr AugFamily × DagCache) × ArgState => argDescStep q.1 q.2)
      (encProd (encProd eAugDag eDagCache) eArgState) eArgState := by
  unfold argDescStep
  sum_match_to_elim
  polytime

/-! ### Size bounds along the descent -/

/-- Bounds on the descent state after `s` steps from slot `k₀` of node `i₀`: an active state has
node index at most `max i₀ N`, slot at most `k₀` and a gate offset of width at most `s * w`; a
result has a gate of width at most `s * w + 2 * N + |k₀| + 20` and an operand of width at most
`2 * N + 20`. -/
private def argStateOk (i₀ k₀ N w s : ℕ) : ArgState → Prop
  | .inl (i, k, gOff) => i ≤ max i₀ N ∧ k ≤ k₀ ∧ gOff.size ≤ s * w
  | .inr res => argResultBound (s * w + 2 * N + k₀.size + 20) (2 * N + 20) res

-- A balanced node runs the halving loop for `dagBalFuel m ≤ |m| + 2` steps, which together widen
-- the gate offset by at most `w` bits, and finishes at a member or passes to the operator node.
private theorem argNodeStep_balanced_ok {K : DagCache} {i₀ k₀ N w s k gOff n op unit m : ℕ}
    {fam : AugFamily}
    (hfields : op + unit + m.size + (eAugFamily fam).length + (eDagCache K).length + 30 ≤ N)
    (hw : (N + 4) * (4 * N + k₀.size + 40) ≤ w) (hk : k ≤ k₀) (hg : gOff.size ≤ s * w) :
    argStateOk i₀ k₀ N w (s + 1) (argNodeStep K k gOff (.balanced n op unit m fam)) := by
  have hsw : (s + 1) * w = s * w + w := Nat.succ_mul s w
  dsimp only [argNodeStep]
  split_ifs with hm0
  · exact ⟨(by omega : unit ≤ N).trans (le_max_right _ _), hk, by omega⟩
  have hb := balArgRun_bound fam (K.size op) (K.arity op) (dagBalFuel m) 0 m k gOff
  have := dagBalFuel_le_size_add_two m
  have := size_dagCache_size_le K op
  have hprod : dagBalFuel m * (m.size + (K.size op).size + (eAugFamily fam).length + 30) ≤ w :=
    (Nat.mul_le_mul (by omega) (by omega)).trans hw
  unfold balArgRun
  generalize (balArgStep (fam, K.size op, K.arity op))^[dagBalFuel m] (.inl (0, m, k, gOff)) = st
    at hb ⊢
  simp only [balArgBound, Nat.zero_add] at hb
  rcases st with _ | res | ⟨k', gOff'⟩
  · trivial
  · exact argResultBound.mono hb (by omega) (by omega)
  · exact ⟨(by omega : op ≤ N).trans (le_max_right _ _), hb.1.trans hk, by omega⟩

-- A composite node passes the slot to a child stored in the node, adding a cached count, or a
-- product of two, to the gate offset; any other node finishes with a result.
private theorem argNodeStep_ok {K : DagCache} {i₀ k₀ N w s k gOff : ℕ}
    {nd : DagNode WireExpr SubstExpr AugFamily}
    (hN : (eAugNode nd).length + (eDagCache K).length + 30 ≤ N)
    (hw : (N + 4) * (4 * N + k₀.size + 40) ≤ w) (hk : k ≤ k₀) (hg : gOff.size ≤ s * w) :
    argStateOk i₀ k₀ N w (s + 1) (argNodeStep K k gOff nd) := by
  have hfields := payload_le_length_eAugNode nd
  have hsw : (s + 1) * w = s * w + w := Nat.succ_mul s w
  have hwN : 4 * N + k₀.size + 40 ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hw
  have member (fam : AugFamily) (t : ℕ) (hf : (eAugFamily fam).length ≤ N) (g a : ℕ)
      (h : (g, a) ∈ argSlots (DagCodeFamily.member fam t).1) :
      g.size < (s + 1) * w + 2 * N + k₀.size + 20 ∧ a.size ≤ 2 * N + 20 := by
    have := member_argSlot_size h
    omega
  have hMax {a : ℕ} (ha : a ≤ N) : a ≤ max i₀ N := ha.trans (le_max_right _ _)
  cases nd with dsimp only at hfields ⊢
  | leaf n cd =>
    refine argResultBound.shifted (argSlots cd.1) k gOff (by omega) fun g a ha => ?_
    have := mem_argSlots_lt ha
    have : cd.1.length + cd.2.length + dagArity cd.1 ≤ (encCode cd).length :=
      Circuit.length_add_sum_le_length_encCode encOp cd
    have := Nat.size_le_self g
    have := Nat.size_le_self a
    omega
  | gen n fam t => exact argResultBound.shifted _ k gOff (by omega) (member fam t (by omega))
  | comp _ d c | append _ c d | parallel _ _ c d =>
    dsimp only [argNodeStep]
    have := size_dagCache_size_le K c
    have := Nat.size_add_le_max gOff (K.size c)
    split_ifs
    · exact ⟨hMax (by omega), hk, by omega⟩
    · exact ⟨hMax (by omega), by omega, by omega⟩
  | replicate n m c =>
    dsimp only [argNodeStep]
    split_ifs
    · have := size_dagCache_size_le K c
      have := (Nat.size_le_size (Nat.div_le_self k (K.arity c))).trans (Nat.size_le_size hk)
      have := Nat.size_mul_le (k / K.arity c) (K.size c)
      have := Nat.size_add_le_max gOff (k / K.arity c * K.size c)
      exact ⟨hMax (by omega), (Nat.mod_le _ _).trans hk, by omega⟩
    · trivial
  | wire | subst => trivial
  | pi n m fam =>
    dsimp only [argNodeStep]
    split_ifs
    · set t := Algorithms.Lean.locateBlock (memberAritySum fam) m k
      have htle : t ≤ m := (Algorithms.Lean.lowerBound_bounds _ 0 (m - 1)).2.trans
        (max_le (Nat.zero_le _) (Nat.sub_le ..))
      have := Nat.size_le_size htle
      have : (memberSizeSum fam t).size ≤ _ := AugFamily.size_sizeSum_le fam t
      have := Nat.size_add_le_max gOff (memberSizeSum fam t)
      exact argResultBound.shifted _ (k - memberAritySum fam t) (gOff + memberSizeSum fam t)
        (by omega) (member fam t (by omega))
    · trivial
  | balanced n op unit m fam => exact argNodeStep_balanced_ok (by omega) hw hk hg
  | propagate count =>
    dsimp only [argNodeStep]
    split_ifs
    · have := (Nat.size_le_size (show 2 * (k / 4) + 1 + k % 4 / 2 ≤ k₀ + 1 by omega)).trans
        (Nat.size_add_le_max k₀ 1)
      rw [Nat.size_one] at this
      have := Nat.size_add_le_max gOff (2 * (k / 4) + 1 + k % 4 / 2)
      have : (k % 4 % 2).size ≤ 1 := Nat.size_le.2 (by omega)
      exact ⟨by omega, by omega⟩
    · trivial

private theorem argDescStep_ok (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    {i₀ k₀ N w s : ℕ} (hN : (encList eAugNode D.nodes).length + (eDagCache K).length + 30 ≤ N)
    (hw : (N + 4) * (4 * N + k₀.size + 40) ≤ w) {st : ArgState}
    (hok : argStateOk i₀ k₀ N w s st) :
    argStateOk i₀ k₀ N w (s + 1) (argDescStep (D, K) st) := by
  rcases st with ⟨i, k, gOff⟩ | res
  · obtain ⟨-, hk, hg⟩ := hok
    dsimp only [argDescStep]
    cases hnd : D.nodes[i]? with
    | none => trivial
    | some nd =>
      have := length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd)
      exact argNodeStep_ok (by omega) hw hk hg
  · have hsw : (s + 1) * w = s * w + w := Nat.succ_mul s w
    exact argResultBound.mono hok (by omega) le_rfl

private theorem length_eArgState_le {i₀ k₀ N w s : ℕ} {st : ArgState}
    (hok : argStateOk i₀ k₀ N w s st) :
    (eArgState st).length ≤ 8 * (i₀ + N + k₀.size + s * w + 40) + 20 := by
  rcases st with ⟨i, k, gOff⟩ | _ | ⟨g, a⟩
  · obtain ⟨hi, hk, hg⟩ := hok
    have := Nat.size_le_size hk
    have : i ≤ i₀ + N := hi.trans (max_le (by omega) (by omega))
    enc_len [length_encNat_eq_size]
  · enc_len [encOption_none]
  · obtain ⟨hg, ha⟩ := hok
    enc_len [encOption_some, length_encNat_eq_size]

/-- `Dag.argDesc` is polynomial-time for every encoded DAG and cache, in a unary fuel and node
index and a binary slot. -/
theorem argDesc_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache} {fuel i k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (D x).argDesc (K x) (fuel x) (i x) (k x))
      encIn (encOption (encProd encNat encNat)) := by
  let N : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + 30
  let w : γ → ℕ := fun x => (N x + 4) * (4 * N x + (k x).size + 40)
  have hiter := (iterateWith_spec (step := argDescStep)
    (init := fun x => (.inl (i x, k x, 0) : ArgState)) (hD.prod hK) hfuel (by polytime)
    argDescStep_polyTime
    (fun x s st => argStateOk (i x) (k x) (N x) (w x) s st)
    (fun _ => ⟨le_max_left _ _, le_rfl, by simp⟩)
    (fun x _ _ _ hok => argDescStep_ok (D x) (K x) le_rfl le_rfl hok)
    (size := fun x => 8 * (i x + N x + (k x).size + fuel x * w x + 40) + 20)
    (by growth_poly [eAugDag_nodes_polyTime hD, fun n : ℕ => (length_encNat_eq_size n).symm])
    (fun x s st hs hok => (length_eArgState_le hok).trans (by gcongr))).1
  refine (sumElimWithInput (left := fun _ _ => none) (right := fun _ res => res) hiter (const _)
    (snd _ _)).of_enc_eq fun x => congrArg _ ?_
  have heq := argDesc_eq_iterate (D x) (K x) (fuel x) (i x) (k x) 0
  rw [show dagSlotShift 0 = _root_.id from rfl, Option.map_id_apply] at heq
  rw [heq]
  cases (argDescStep (D x, K x))^[fuel x] (.inl (i x, k x, 0)) <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
