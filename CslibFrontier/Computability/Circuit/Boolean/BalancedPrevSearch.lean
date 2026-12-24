/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
public import CslibFrontier.Foundations.Data.List.PrevIdxSearch
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup

/-!
# Previous argument slot search at balanced and other combining codes

A `balanced` node of a `Dag` combines the members `[0, m)` of a code family by a binary operator
`op`, halving the range: a range of at least two members is the composition of `op` with the
append of its two halves. The previous-consumer search asks for the largest argument slot before
a cutoff `k` that reads a wire `w`. This file answers that question on the balanced code of any
range `[lo, lo + len)`, without building the code.

The argument slots of a join are those of the left half, then those of the right half, then
those of `op`. The search follows the range of `w`. A gate wire of `op` is read only in `op`. A
gate wire of a half is read in that half and, through the outputs of the half that carry it, in
`op`. An input wire can be read anywhere, so the search tries `op` and both halves. A list `ts`
of the members that may read an input wire lets it skip a range none of whose members is listed.
The search of `op` itself is a callback, and the outputs of a half are found by `dagBalOut`.
Every call costs one unit of a step budget, which the callback may also spend. When the budget or
the halving fuel runs out, the search answers `unknown`. When the members and `op` have one output
each, a gate wire follows a single path down the halving tree, so its budget grows with the depth,
while an input wire is also searched in every half that holds a listed member.

The search of a whole `Dag` takes one step at every other combining node too. At two codes side by
side and at copies of a code, the wire determines the code, or the copy, that can read it. At a
composition, a wire of the earlier code is read in the later code through the outputs that carry
it, which are either listed or searched for by a predicate. These steps also take the searches of
the parts as callbacks. At an appended code family the search never recurses: a gate wire is read
only by the member that contains it, and an input wire only by the listed members.

## Main definitions

* `dagBalArgPrev`: the budgeted search for the largest argument slot before a cutoff that reads
  a wire, in the balanced code of a range of members.
* `dagParallelPrev`, `dagReplicatePrev`, `dagCompPrev`: one step of the search at two codes side
  by side, at copies of a code, and at a composition.
* `dagPiPrev`: the argument slot of an appended code family that reads a wire.

## Main results

* `listPrevIdx?_map_compCodeWire`: for a wire of the earlier part of a composition (an input or a
  gate), a search of the later part's renamed wires is a search for the outputs that carry it.
* `dagBalArgPrev_sound`: every `hit` and `miss` of the search agrees with `listPrevIdx?` over the
  argument wires of the balanced code. This holds for every budget when the callbacks read the
  outputs of `op` and search its argument slots soundly, `op` has `o` outputs and reads only its
  gates and `2 * o` inputs, every member has `o` outputs and reads only the `n` inputs and its
  gates, `ts` lists every member that reads or outputs an input wire, and the halving fuel
  suffices.
* `dagBalArgPrev_budget_gate`, `dagBalArgPrev_budget_input`: let the members of `[0, m)` and the
  operator have one output each, and let every search of the operator started with at least `Cop`
  budget answer and spend at most `Cop`. Then the search of a nonempty range inside `[0, m)` with
  `2 * len ≤ 2 ^ balFuel`, started with at least the following budget, answers and spends at most
  it: `(balFuel + 1) * (Cop + 1)` for a gate wire, and `3 * c * (balFuel + 1) * (Cop + 1) + 1` for
  an input wire, where `c` counts the entries of `ts` in the range.
* `dagParallelPrev_sound`, `dagReplicatePrev_sound`, `dagCompPrev_sound`: each step is sound when
  the searches it calls are.
* `listPrevIdx?_argWires_appendCodes`: `dagPiPrev` is exact.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

/-- For a wire `w` of `c` (an input or a gate of `c`), the wires of `l` renamed by
`compCodeWire n c` read `w` exactly where `l` reads an output of `c` that carries `w`. So the search
for `w` is the maximum of the searches for those outputs. -/
theorem listPrevIdx?_map_compCodeWire {n w k : ℕ} {c : List (Op × List ℕ) × List ℕ}
    {os : List ℕ} (l : List ℕ) (hw : w < n + c.1.length)
    (hos : ∀ u, u ∈ os ↔ u < c.2.length ∧ c.2[u]? = some w) :
    listPrevIdx? (l.map (compCodeWire n c)) (· == w) k =
      (os.map fun u => listPrevIdx? l (· == u) k).foldr max none := by
  rw [listPrevIdx?_map]
  change _ = (os.map fun o => listPrevIdx? l (fun x => decide (x = o)) k).foldr max none
  rw [← listPrevIdx?_any_mem]
  refine listPrevIdx?_congr fun u _ => ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, hos, compCodeWire_eq_iff_of_lt hw]

/-- Search a composed operator first, falling back to its input circuit if it
misses. A cutoff before the operator skips that search and keeps the budget. -/
private theorem sound_op_fallback {n w k off rem : ℕ} {c : List (Op × List ℕ) × List ℕ}
    {l os : List ℕ} {fallback : ℕ → PrevResult × ℕ}
    {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ} (hlen : (argWires c).length = off)
    (hw : w < n + c.1.length)
    (hop : ∀ b u j, (opPrev b u j).1.Sound (listPrevIdx? l (· == u) j))
    (hos : ∀ u, u ∈ os ↔ u < c.2.length ∧ c.2[u]? = some w)
    (hf : ∀ b, (fallback b).1.Sound (listPrevIdx? (argWires c) (· == w) k)) :
    (match (if k ≤ off then (PrevResult.miss, rem)
            else PrevResult.maxList (fun b u => opPrev b u (k - off)) rem os) with
     | (.hit j, b) => (PrevResult.hit (off + j), b)
     | (.unknown, b) => (PrevResult.unknown, b)
     | (.miss, b) => fallback b).1.Sound
      (listPrevIdx? (argWires c ++ l.map (compCodeWire n c)) (· == w) k) := by
  rw [listPrevIdx?_append, hlen]
  by_cases hk : k ≤ off
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact hf rem
  · rw [ite_eq_right hk, ite_eq_right hk, listPrevIdx?_map_compCodeWire l hw hos]
    have hleft (b) := hf b
    simp only [listPrevIdx?_of_length_le (show (argWires c).length ≤ k by omega), hlen] at hleft
    exact PrevResult.sound_fallback
      (PrevResult.sound_maxList (fun b u => hop b u (k - off)) rem os) hleft

/-- A property of codes that holds on the members of a nonempty range and is preserved by the
join holds on the balanced code of the range. -/
private theorem dagBalancedRange_closed {n lo len : ℕ}
    {opc unit : List (Op × List ℕ) × List ℕ} {B : ℕ → List (Op × List ℕ) × List ℕ}
    (P : List (Op × List ℕ) × List ℕ → Prop) (hlen : 0 < len)
    (leaf : ∀ i, lo ≤ i → i < lo + len → P (B i))
    (node : ∀ a b, P a → P b → P (Circuit.compCode n opc (Circuit.appendCode n a b))) :
    P (dagBalancedRange n opc unit B lo len) := by
  rw [dagBalancedRange, balancedCode_eq_balancedFold]
  refine List.balancedFold_induction
    (p := fun l c => l ≠ [] → (∀ a ∈ l, P a) → P c)
    (fun h => (h rfl).elim) (fun a _ h => h a (.head _)) ?_ _ ?_ ?_
  · intro l r a b hl hr ha hb _ h
    exact node a b (ha hl fun x hx => h x (List.mem_append_left r hx))
      (hb hr fun x hx => h x (List.mem_append_right l hx))
  · simp [hlen.ne']
  · simpa only [List.forall_mem_map, List.mem_range'_1, and_imp] using leaf

/-- A nonempty range of members of `[0, m)` that are bounded and have `op`'s output count is
bounded. -/
private theorem codeBounded_dagBalancedRange {n m : ℕ} {opc : List (Op × List ℕ) × List ℕ}
    (unit : List (Op × List ℕ) × List ℕ) {B : ℕ → List (Op × List ℕ) × List ℕ}
    (hOp : CodeBounded (opc.2.length + opc.2.length) opc)
    (hB : ∀ t < m, CodeBounded n (B t) ∧ (B t).2.length = opc.2.length)
    {len : ℕ} (hlen : 0 < len) (lo : ℕ) (hle : lo + len ≤ m) :
    CodeBounded n (dagBalancedRange n opc unit B lo len) := by
  refine (dagBalancedRange_closed (fun c => CodeBounded n c ∧ c.2.length = opc.2.length)
    hlen (fun t _ _ => hB t (by omega)) ?_).1
  rintro a b ⟨ha, la⟩ ⟨hb, lb⟩
  have length : (Circuit.appendCode n a b).2.length = opc.2.length + opc.2.length := by
    rw [length_appendCode_outputs, la, lb]
  exact ⟨(ha.appendCode hb).compCode (length.symm ▸ hOp), List.length_map _⟩

/-- An input wire that no member of a nonempty range reads or outputs is not read or output by
the balanced code of the range. -/
private theorem dagBalancedRange_not_mem {n w : ℕ} {opc unit : List (Op × List ℕ) × List ℕ}
    {B : ℕ → List (Op × List ℕ) × List ℕ} (hwn : w < n) {lo len : ℕ} (hlen : 0 < len)
    (hB : ∀ t, lo ≤ t → t < lo + len → w ∉ (B t).2 ∧ w ∉ argWires (B t)) :
    w ∉ (dagBalancedRange n opc unit B lo len).2 ∧
      w ∉ argWires (dagBalancedRange n opc unit B lo len) := by
  refine dagBalancedRange_closed (fun c => w ∉ c.2 ∧ w ∉ argWires c) hlen hB ?_
  intro a b ha hb
  have shifted {l : List ℕ} (h : w ∉ l) : w ∉ l.map (shiftCodeWire n a.1.length) := by
    simpa [List.mem_map, shiftCodeWire_eq_iff_of_lt hwn] using h
  have hout : w ∉ (Circuit.appendCode n a b).2 := List.not_mem_append ha.1 (shifted hb.1)
  have mapped (l : List ℕ) : w ∉ l.map (compCodeWire n (Circuit.appendCode n a b)) := by
    intro hw
    obtain ⟨u, _, he⟩ := List.mem_map.mp hw
    rw [compCodeWire_eq_iff_of_lt (hwn.trans_le (Nat.le_add_right ..))] at he
    exact hout (List.mem_of_getElem? he.2)
  rw [argWires_compCode, argWires_appendCode]
  exact ⟨mapped _, List.not_mem_append (List.not_mem_append ha.2 (shifted hb.2)) (mapped _)⟩

section Balanced

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- Budgeted search for the largest argument slot before the cutoff `k` that reads wire `w`, in
the balanced code of the members `[lo, lo + len)` of `fam` joined by an operator with `sop`
gates, `oop` outputs and `aop` argument slots. `opOut` reads the operator's outputs, `opPrev`
searches its argument slots and `ts` lists the members that may read an input wire. Each call
costs one unit of the budget `rem`, which is returned with the answer. -/
def dagBalArgPrev (n : ℕ) (fam : F) (sop oop aop : ℕ)
    (opOut : ℕ → Option ℕ) (opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ) (ts : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult × ℕ
  | 0, rem, _, _, _, _ => (.unknown, rem)
  | _, 0, _, _, _, _ => (.unknown, 0)
  | balFuel + 1, rem + 1, lo, len, w, k =>
    if k = 0 then (.miss, rem)
    else if len ≤ 1 then
      (PrevResult.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam lo)) (· == w) k), rem)
    else
      let mid := len / 2
      let lenR := len - mid
      let sL := dagBalSize sop fam lo mid
      let sR := dagBalSize sop fam (lo + mid) lenR
      let oL := dagBalOutputs oop fam lo mid
      let oR := dagBalOutputs oop fam (lo + mid) lenR
      let aL := dagBalArity aop fam lo mid
      let aR := dagBalArity aop fam (lo + mid) lenR
      if n + sL + sR ≤ w then
        if k ≤ aL + aR then (.miss, rem)
        else
          let res := opPrev rem (oL + oR + (w - (n + sL + sR))) (k - (aL + aR))
          (res.1.shift (aL + aR), res.2)
      else if n + sL ≤ w then
        let opRes : PrevResult × ℕ :=
          if k ≤ aL + aR then (.miss, rem)
          else
            let os := ((List.range oR).filter fun o =>
              dagBalOut n fam sop oop opOut balFuel (lo + mid) lenR o == some (w - sL)).map
              (oL + ·)
            PrevResult.maxList (fun r u => opPrev r u (k - (aL + aR))) rem os
        match opRes with
        | (.hit j, rem1) => (.hit (aL + aR + j), rem1)
        | (.unknown, rem1) => (.unknown, rem1)
        | (.miss, rem1) =>
          if k ≤ aL then (.miss, rem1)
          else
            let rR := dagBalArgPrev n fam sop oop aop opOut opPrev ts
              balFuel rem1 (lo + mid) lenR (w - sL) (min aR (k - aL))
            (rR.1.shift aL, rR.2)
      else if n ≤ w then
        let opRes : PrevResult × ℕ :=
          if k ≤ aL + aR then (.miss, rem)
          else
            let os := (List.range oL).filter fun o =>
              dagBalOut n fam sop oop opOut balFuel lo mid o == some w
            PrevResult.maxList (fun r u => opPrev r u (k - (aL + aR))) rem os
        match opRes with
        | (.hit j, rem1) => (.hit (aL + aR + j), rem1)
        | (.unknown, rem1) => (.unknown, rem1)
        | (.miss, rem1) =>
          dagBalArgPrev n fam sop oop aop opOut opPrev ts balFuel rem1 lo mid w (min k aL)
      else
        if !(ts.any fun t => decide (lo ≤ t ∧ t < lo + len)) then (.miss, rem)
        else
          let opRes : PrevResult × ℕ :=
            if k ≤ aL + aR then (.miss, rem)
            else
              let osL := (List.range oL).filter fun o =>
                dagBalOut n fam sop oop opOut balFuel lo mid o == some w
              let osR := ((List.range oR).filter fun o =>
                dagBalOut n fam sop oop opOut balFuel (lo + mid) lenR o == some w).map (oL + ·)
              PrevResult.maxList (fun r u => opPrev r u (k - (aL + aR))) rem (osL ++ osR)
          match opRes with
          | (.hit j, rem1) => (.hit (aL + aR + j), rem1)
          | (.unknown, rem1) => (.unknown, rem1)
          | (.miss, rem1) =>
            if k ≤ aL then
              dagBalArgPrev n fam sop oop aop opOut opPrev ts balFuel rem1 lo mid w k
            else
              match dagBalArgPrev n fam sop oop aop opOut opPrev ts
                  balFuel rem1 (lo + mid) lenR w (min aR (k - aL)) with
              | (.hit j, rem2) => (.hit (aL + j), rem2)
              | (.unknown, rem2) => (.unknown, rem2)
              | (.miss, rem2) =>
                dagBalArgPrev n fam sop oop aop opOut opPrev ts balFuel rem2 lo mid w aL

/-- Soundness of `dagBalArgPrev` on any nonempty range `[lo, lo + len)` inside `[0, m)`: every
`hit` and `miss` agrees with `listPrevIdx?` over the argument wires of the balanced code of the
range. The callbacks read the outputs of `opc` and search its argument slots soundly, `opc` has
`o` outputs and reads only its gates and `2 * o` inputs, every member `t < m` has `o` outputs and
reads only the `n` inputs and its gates, `ts` lists every member that reads or outputs `w` when
`w` is an input wire, and `2 * len ≤ 2 ^ balFuel`. -/
theorem dagBalArgPrev_sound (n : ℕ) (fam : F) (opc unit : List (Op × List ℕ) × List ℕ)
    {opOut : ℕ → Option ℕ} {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ} {ts : List ℕ} {m : ℕ}
    (hopOut : ∀ o, opOut o = opc.2[o]?)
    (hopPrev : ∀ rem u lim, (opPrev rem u lim).1.Sound (listPrevIdx? (argWires opc) (· == u) lim))
    (hOpB : CodeBounded (opc.2.length + opc.2.length) opc)
    (hfamB : ∀ t < m, CodeBounded n (DagCodeFamily.member fam t) ∧
      (DagCodeFamily.member fam t).2.length = opc.2.length) :
    ∀ balFuel rem lo len w k, 0 < len → lo + len ≤ m → 2 * len ≤ 2 ^ balFuel →
      (w < n → ∀ t < m,
        (w ∈ (DagCodeFamily.member fam t).2 ∨ w ∈ argWires (DagCodeFamily.member fam t)) →
        t ∈ ts) →
      (dagBalArgPrev n fam opc.1.length opc.2.length (dagArity opc.1) opOut opPrev ts
        balFuel rem lo len w k).1.Sound
        (listPrevIdx? (argWires (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len))
          (· == w) k)
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, 0, _, _, _, _, _, _, _, _ => trivial
  | balFuel + 1, rem + 1, lo, len, w, k, hlen, hloLe, hpow, hts => by
    unfold dagBalArgPrev
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, hk0, listPrevIdx?_zero]
      rfl
    rw [ite_eq_right hk0]
    by_cases hle1 : len ≤ 1
    · rw [ite_eq_left hle1]
      obtain rfl : len = 1 := by omega
      rw [dagBalancedRange_one]
      exact PrevResult.sound_ofOption _
    rw [ite_eq_right hle1]
    obtain ⟨hge2, hlPos, hrPos⟩ : 2 ≤ len ∧ 0 < len / 2 ∧ 0 < len - len / 2 := by omega
    have hhalves := two_mul_halves_le_two_pow hge2 hpow
    have hLB := codeBounded_dagBalancedRange unit hOpB hfamB hlPos lo (by omega)
    have hRB := codeBounded_dagBalancedRange unit hOpB hfamB hrPos (lo + len / 2) (by omega)
    have hLout := dagBalOut_eq n fam opc unit hopOut balFuel lo (len / 2) hlPos hhalves.1
    have hRout := dagBalOut_eq n fam opc unit hopOut balFuel (lo + len / 2) (len - len / 2)
      hrPos hhalves.2
    have ihL (b v j) := dagBalArgPrev_sound n fam opc unit hopOut hopPrev hOpB hfamB
      (ts := ts) balFuel b lo (len / 2) v j hlPos (by omega) hhalves.1
    have ihR (b v j) := dagBalArgPrev_sound n fam opc unit hopOut hopPrev hOpB hfamB
      (ts := ts) balFuel b (lo + len / 2) (len - len / 2) v j hrPos (by omega) hhalves.2
    rw [dagBalancedRange_split n opc unit (DagCodeFamily.member fam) hge2, argWires_compCode]
    dsimp only
    rw [dagBalSize_eq n fam opc unit hlPos, dagBalSize_eq n fam opc unit hrPos,
      dagBalOutputs_eq n fam opc unit hlPos, dagBalOutputs_eq n fam opc unit hrPos,
      dagBalArity_eq n fam opc unit hlPos, dagBalArity_eq n fam opc unit hrPos,
      ← length_argWires, ← length_argWires]
    set L := dagBalancedRange n opc unit (DagCodeFamily.member fam) lo (len / 2)
    set R := dagBalancedRange n opc unit (DagCodeFamily.member fam)
      (lo + len / 2) (len - len / 2)
    have hAppB := hLB.appendCode hRB
    have hAppLen : (argWires (Circuit.appendCode n L R)).length =
        (argWires L).length + (argWires R).length := by simp [argWires_appendCode]
    by_cases h1 : n + L.1.length + R.1.length ≤ w
    · rw [ite_eq_left h1]
      have hw : n + (Circuit.appendCode n L R).1.length ≤ w := by
        simp only [length_appendCode]; omega
      refine PrevResult.sound_append_right hAppLen (fun h => hw.not_gt (hAppB.1 w h))
        (fun _ _ => ?_)
        (hopPrev rem (L.2.length + R.2.length + (w - (n + L.1.length + R.1.length))) _)
      rw [compCodeWire_eq_iff_of_le hAppB.2 hw, length_appendCode, length_appendCode_outputs,
        ← Nat.add_assoc]
    rw [ite_eq_right h1]
    have hw : w < n + (Circuit.appendCode n L R).1.length := by
      simp only [length_appendCode]; omega
    by_cases h2 : n + L.1.length ≤ w
    · rw [ite_eq_left h2]
      refine sound_op_fallback (c := Circuit.appendCode n L R) hAppLen hw hopPrev (fun u => ?_)
        (fun b => by
          rw [argWires_appendCode]
          refine PrevResult.sound_append_right rfl (fun h => h2.not_gt (hLB.1 w h))
            (fun _ _ => shiftCodeWire_eq_iff_of_le h2) ?_
          rw [← listPrevIdx?_min_length]
          exact ihR b _ _ (fun _ => by omega))
      have hleft : L.2[u]? ≠ some w := fun he => h2.not_gt (hLB.2 w (List.mem_of_getElem? he))
      simp only [appendCode_output_iff, map_shiftCodeWire_eq_some]
      simp [hRout, hleft, h2, show ¬ w < n by omega]
    rw [ite_eq_right h2]
    by_cases h3 : n ≤ w
    · rw [ite_eq_left h3]
      refine sound_op_fallback (c := Circuit.appendCode n L R) hAppLen hw hopPrev
        (fun u => by
          simp only [appendCode_output_iff, map_shiftCodeWire_eq_some]
          simp [hLout, h2, not_lt.mpr h3])
        (fun b => by
          rw [argWires_appendCode,
            listPrevIdx?_append_beq (not_mem_map_shiftCodeWire h3 (lt_of_not_ge h2))]
          exact ihL b w _ (fun _ => by omega))
    rw [ite_eq_right h3]
    have hwn : w < n := lt_of_not_ge h3
    by_cases hany : ts.any (fun t => decide (lo ≤ t ∧ t < lo + len)) = true
    · simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine sound_op_fallback (c := Circuit.appendCode n L R) hAppLen hw hopPrev
        (fun u => by
          simp only [appendCode_output_iff, map_shiftCodeWire_eq_some]
          simp [hLout, hRout, hwn, h2])
        (fun b => by
          have hR := ihR b w (min (argWires R).length (k - (argWires L).length)) hts
          rw [listPrevIdx?_min_length] at hR
          rw [argWires_appendCode]
          exact PrevResult.sound_append_fallback rfl (fun _ _ => shiftCodeWire_eq_iff_of_lt hwn)
            (fun b' j => ihL b' w j hts) hR)
    · simp only [Bool.eq_false_iff.mpr hany, Bool.not_false, ↓reduceIte]
      have hnot := (dagBalancedRange_not_mem (opc := opc) (unit := unit) hwn hlen (lo := lo)
        fun t ht hl => not_or.mp fun h => hany (List.any_eq_true.mpr
          ⟨t, hts hwn t (by omega) h, decide_eq_true ⟨ht, hl⟩⟩)).2
      rw [dagBalancedRange_split n opc unit (DagCodeFamily.member fam) hge2,
        argWires_compCode] at hnot
      exact listPrevIdx?_beq_eq_none hnot

/-! ### Budget of the balanced search -/

section Budget

variable {n sop aop Cop m : ℕ} {fam : F} {opOut : ℕ → Option ℕ}
  {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ} {ts : List ℕ}

/-- Budget form of `sound_op_fallback`: searching the operator for at most `M` outputs costs at
most `M * Cop` before the fallback starts. -/
private theorem budget_op_fallback
    (hop : ∀ r u lim, Cop ≤ r → (opPrev r u lim).1 ≠ .unknown ∧ r - Cop ≤ (opPrev r u lim).2)
    {k off rem M target : ℕ} {os : List ℕ} {fallback : ℕ → PrevResult × ℕ}
    (hos : os.length ≤ M) (hrem : M * Cop ≤ rem) (ht : target ≤ rem - M * Cop)
    (hf : ∀ b, rem - M * Cop ≤ b → (fallback b).1 ≠ .unknown ∧ target ≤ (fallback b).2) :
    let res : PrevResult × ℕ :=
      match (if k ≤ off then (PrevResult.miss, rem)
            else PrevResult.maxList (fun b u => opPrev b u (k - off)) rem os) with
      | (.hit j, b) => (PrevResult.hit (off + j), b)
      | (.unknown, b) => (PrevResult.unknown, b)
      | (.miss, b) => fallback b
    res.1 ≠ .unknown ∧ target ≤ res.2 := by
  refine PrevResult.budget_fallback ?_ ht hf
  split_ifs
  · exact ⟨by simp, by omega⟩
  · have hmul := Nat.mul_le_mul_right Cop hos
    exact (PrevResult.budget_maxList os rem (fun r u _ => hop r u (k - off))
      (hmul.trans hrem)).imp_right (le_trans (Nat.sub_le_sub_left hmul rem))

/-- A range of members with one output each has one output. -/
private theorem dagBalOutputs_one (hfam : ∀ t < m, (DagCodeFamily.member fam t).2.length = 1)
    {lo len : ℕ} (h : lo + len ≤ m) : dagBalOutputs 1 fam lo len = 1 := by
  unfold dagBalOutputs
  split
  · rw [DagCodeFamilySums.memberOutputSum_eq, DagCodeFamilySums.memberOutputSum_eq,
      dagPrefix_succ, hfam lo (by omega), Nat.add_sub_cancel_left]
  · rfl

/-- **Budget at a gate wire.** If every member of `[0, m)` has one output, the operator has one
output, and every search of the operator started with at least `Cop` budget answers and spends at
most `Cop`, then the balanced search of a nonempty range inside `[0, m)` for a gate wire `w ≥ n`,
with halving fuel `2 * len ≤ 2 ^ balFuel` and started with at least `(balFuel + 1) * (Cop + 1)`
budget, answers and spends at most that budget. -/
theorem dagBalArgPrev_budget_gate
    (hop : ∀ r u lim, Cop ≤ r → (opPrev r u lim).1 ≠ .unknown ∧ r - Cop ≤ (opPrev r u lim).2)
    (hfam : ∀ t < m, (DagCodeFamily.member fam t).2.length = 1) :
    ∀ balFuel rem lo len w k, n ≤ w → 0 < len → lo + len ≤ m → 2 * len ≤ 2 ^ balFuel →
      (balFuel + 1) * (Cop + 1) ≤ rem →
      let res := dagBalArgPrev n fam sop 1 aop opOut opPrev ts balFuel rem lo len w k
      res.1 ≠ .unknown ∧ rem - (balFuel + 1) * (Cop + 1) ≤ res.2
  | 0, _, _, _, _, _, _, hlen, _, hpow, _ => absurd hpow (by rw [pow_zero]; omega)
  | balFuel + 1, 0, _, _, _, _, _, _, _, _, hrem => absurd hrem (Nat.not_le.mpr (by positivity))
  | balFuel + 1, rem + 1, lo, len, w, k, hnw, hlen, hm, hpow, hrem => by
    have hcost := Nat.add_one_mul (balFuel + 1) (Cop + 1)
    unfold dagBalArgPrev
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]; exact ⟨by simp, by omega⟩
    rw [ite_eq_right hk0]
    by_cases hle1 : len ≤ 1
    · rw [ite_eq_left hle1]; exact ⟨PrevResult.ofOption_ne_unknown _, by omega⟩
    rw [ite_eq_right hle1]
    have hhalves := two_mul_halves_le_two_pow (by omega : 2 ≤ len) hpow
    have ih := dagBalArgPrev_budget_gate hop hfam balFuel
    dsimp only
    rw [dagBalOutputs_one hfam (lo := lo) (by omega),
      dagBalOutputs_one hfam (lo := lo + len / 2) (by omega)]
    set sL := dagBalSize sop fam lo (len / 2)
    set sR := dagBalSize sop fam (lo + len / 2) (len - len / 2)
    by_cases h1 : n + sL + sR ≤ w
    · rw [ite_eq_left h1]
      split_ifs
      · exact ⟨by simp, by omega⟩
      · exact (hop rem _ _ (by omega)).imp (PrevResult.shift_ne_unknown _) fun _ => by omega
    rw [ite_eq_right h1]
    by_cases h2 : n + sL ≤ w
    · rw [ite_eq_left h2]
      refine budget_op_fallback hop (M := 1) ?_ (by omega) (by omega) fun b hb => ?_
      · exact (List.length_map ..).trans_le ((List.length_filter_le _ _).trans (by simp))
      split_ifs
      · exact ⟨by simp, by omega⟩
      · exact (ih b (lo + len / 2) (len - len / 2) (w - sL) _ (by omega) (by omega) (by omega)
          hhalves.2 (by omega)).imp (PrevResult.shift_ne_unknown _) fun _ => by omega
    rw [ite_eq_right h2, ite_eq_left hnw]
    refine budget_op_fallback hop (M := 1) ((List.length_filter_le _ _).trans (by simp))
      (by omega) (by omega) fun b hb => ?_
    exact (ih b lo (len / 2) w _ hnw (by omega) (by omega) hhalves.1 (by omega)).imp_right
      fun _ => by omega

/-- Counting the entries of a list in `[lo, lo + (a + b))` splits at `lo + a`. -/
private theorem countP_Ico_add (ts : List ℕ) (lo a b : ℕ) :
    ts.countP (fun t => decide (lo ≤ t ∧ t < lo + (a + b))) =
      ts.countP (fun t => decide (lo ≤ t ∧ t < lo + a)) +
        ts.countP (fun t => decide (lo + a ≤ t ∧ t < lo + a + b)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> omega

/-- **Budget at an input wire.** Under the hypotheses on the members and the operator of
`dagBalArgPrev_budget_gate`, the balanced search of a nonempty range `[lo, lo + len)` inside
`[0, m)` for an input wire `w < n`, with halving fuel `2 * len ≤ 2 ^ balFuel` and started with at
least `3 * c * (balFuel + 1) * (Cop + 1) + 1` budget, where `c` counts the entries of `ts` in the
range, answers and spends at most that budget. -/
theorem dagBalArgPrev_budget_input
    (hop : ∀ r u lim, Cop ≤ r → (opPrev r u lim).1 ≠ .unknown ∧ r - Cop ≤ (opPrev r u lim).2)
    (hfam : ∀ t < m, (DagCodeFamily.member fam t).2.length = 1) :
    ∀ balFuel rem lo len w k, w < n → 0 < len → lo + len ≤ m → 2 * len ≤ 2 ^ balFuel →
      let cost := 3 * ts.countP (fun t => decide (lo ≤ t ∧ t < lo + len)) * (balFuel + 1) *
        (Cop + 1) + 1
      cost ≤ rem →
      let res := dagBalArgPrev n fam sop 1 aop opOut opPrev ts balFuel rem lo len w k
      res.1 ≠ .unknown ∧ rem - cost ≤ res.2
  | 0, _, _, _, _, _, _, hlen, _, hpow, _ => absurd hpow (by rw [pow_zero]; omega)
  | balFuel + 1, 0, _, _, _, _, _, _, _, _, hrem => absurd hrem (by omega)
  | balFuel + 1, rem + 1, lo, len, w, k, hwn, hlen, hm, hpow, hrem => by
    dsimp only at hrem ⊢
    unfold dagBalArgPrev
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]; exact ⟨by simp, by omega⟩
    rw [ite_eq_right hk0]
    by_cases hle1 : len ≤ 1
    · rw [ite_eq_left hle1]; exact ⟨PrevResult.ofOption_ne_unknown _, by omega⟩
    rw [ite_eq_right hle1]
    have hhalves := two_mul_halves_le_two_pow (by omega : 2 ≤ len) hpow
    have ih (b lo' len' k') := dagBalArgPrev_budget_input hop hfam balFuel b lo' len' w k' hwn
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hany : ts.any (fun t => decide (lo ≤ t ∧ t < lo + len)) = true
    swap
    · rw [Bool.not_eq_true] at hany
      simp only [hany, Bool.not_false, ↓reduceIte]
      exact ⟨by simp, by omega⟩
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpos := List.countP_pos_iff.mpr (List.any_eq_true.mp hany)
    have hsplit := countP_Ico_add ts lo (len / 2) (len - len / 2)
    rw [show len / 2 + (len - len / 2) = len by omega] at hsplit
    have hcost : ∀ c, 3 * c * (balFuel + 1 + 1) * (Cop + 1) =
        3 * c * (balFuel + 1) * (Cop + 1) + 3 * (c * (Cop + 1)) := fun c => by ring
    have hsum : ∀ a b, 3 * (a + b) * (balFuel + 1) * (Cop + 1) =
        3 * a * (balFuel + 1) * (Cop + 1) + 3 * b * (balFuel + 1) * (Cop + 1) := fun a b => by ring
    rw [hcost, hsplit, hsum] at hrem ⊢
    have hQ := Nat.le_mul_of_pos_left (Cop + 1) (hsplit ▸ hpos)
    rw [dagBalOutputs_one hfam (lo := lo) (by omega),
      dagBalOutputs_one hfam (lo := lo + len / 2) (by omega)]
    refine budget_op_fallback hop (M := 2) ?_ (by omega) (by omega) fun b hb => ?_
    · exact (List.length_append ..).trans_le (Nat.add_le_add (b := 1) (d := 1)
        ((List.length_filter_le _ _).trans (by simp))
        ((List.length_map ..).trans_le ((List.length_filter_le _ _).trans (by simp))))
    split_ifs
    · exact (ih b lo (len / 2) k (by omega) (by omega) hhalves.1 (by omega)).imp_right
        fun _ => by omega
    · refine PrevResult.budget_fallback (ih b (lo + len / 2) (len - len / 2) _ (by omega)
        (by omega) hhalves.2 (by omega)) (by omega) fun b' hb' => ?_
      exact (ih b' lo (len / 2) _ (by omega) (by omega) hhalves.1 (by omega)).imp_right
        fun _ => by omega

end Budget

end Balanced

/-! ### Search steps at replicated, parallel and composed codes -/

/-- One step of the search for the largest argument slot `< k` that reads wire `w`, at `m` copies
of a code with `Ac` argument slots and `sc` gates, each copy reading its own block of `n` inputs.
At most one copy can read `w`; `search rem u j` searches the copied code for wire `u` before `j`,
with step budget `rem`. -/
def dagReplicatePrev (n m Ac sc : ℕ) (search : ℕ → ℕ → ℕ → PrevResult × ℕ) (rem w k : ℕ) :
    PrevResult × ℕ :=
  if Ac = 0 ∨ m = 0 then (.miss, rem)
  else if w < m * n then
    if n = 0 then (.miss, rem)
    else
      let q := w / n
      let u := w % n
      if k ≤ q * Ac then (.miss, rem)
      else
        let res := search rem u (min Ac (k - q * Ac))
        (res.1.shift (q * Ac), res.2)
  else
    if sc = 0 then (.miss, rem)
    else
      let q := (w - m * n) / sc
      let u := n + (w - m * n) % sc
      if m ≤ q ∨ k ≤ q * Ac then (.miss, rem)
      else
        let res := search rem u (min Ac (k - q * Ac))
        (res.1.shift (q * Ac), res.2)

/-- `dagReplicatePrev` is sound for the replicated code when the search of the copied code is
sound and every argument wire of the copied code is one of its `n` inputs or its gates. -/
theorem dagReplicatePrev_sound {n m : ℕ} {c : List (Op × List ℕ) × List ℕ}
    (hc : ∀ x ∈ argWires c, x < n + c.1.length)
    {search : ℕ → ℕ → ℕ → PrevResult × ℕ}
    (hs : ∀ r u j, (search r u j).1.Sound (listPrevIdx? (argWires c) (· == u) j))
    (rem w k : ℕ) :
    (dagReplicatePrev n m (argWires c).length c.1.length search rem w k).1.Sound
      (listPrevIdx? (argWires (Circuit.replicateCode n m c)) (· == w) k) := by
  rw [argWires_replicateCode]
  unfold dagReplicatePrev
  set l := argWires c
  set sc := c.1.length
  -- Copy `q` reads `w` as `u`, and no other copy reads `w`.
  have copy (q u : ℕ) (h : ∀ t < m, ∀ x ∈ l, replicateWire n sc m t x = w ↔ t = q ∧ x = u) :
      (if m ≤ q ∨ k ≤ q * l.length then (PrevResult.miss, rem) else
        let res := search rem u (min l.length (k - q * l.length))
        (res.1.shift (q * l.length), res.2)).1.Sound
      (listPrevIdx? ((List.range m).flatMap fun t => l.map (replicateWire n sc m t)) (· == w)
        k) := by
    rw [listPrevIdx?_flatMap_range_map_beq (L := fun _ => l) k h]
    by_cases hq : q < m
    · simp only [hq, not_le.mpr hq, false_or, ↓reduceIte, List.length_flatMap, List.length_map,
        List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
      split
      · simp [Nat.sub_eq_zero_of_le ‹_›, PrevResult.Sound]
      · rw [← listPrevIdx?_min_length]
        exact PrevResult.sound_shift _ (hs rem _ _)
    · simp only [hq, le_of_not_gt hq, true_or, ↓reduceIte]
      rfl
  by_cases hdeg : l.length = 0 ∨ m = 0
  · rw [ite_eq_left hdeg]
    refine listPrevIdx?_eq_none_of_forall fun x hx => ?_
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    rcases hdeg with h | rfl
    · simp [List.length_eq_zero_iff.mp h] at hx
    · simp at ht
  rw [ite_eq_right hdeg]
  by_cases hw : w < m * n
  · have hn : n ≠ 0 := by
      rintro rfl
      simp at hw
    have hq := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).mpr hw
    rw [ite_eq_left hw, ite_eq_right hn]
    have := copy (w / n) (w % n) fun t ht x hx => by
      rw [replicateWire_eq_iff (sc := sc) ht (hc x hx)]
      simp [hw, not_le.mpr hw, Nat.pos_of_ne_zero hn]
    simpa only [not_le.mpr hq, false_or] using this
  rw [ite_eq_right hw]
  by_cases hs : sc = 0
  · rw [ite_eq_left hs]
    refine listPrevIdx?_eq_none_of_forall fun x hx => ?_
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rw [beq_eq_false_iff_ne, ne_eq,
      replicateWire_eq_iff (sc := sc) (List.mem_range.mp ht) (hc u hu)]
    simp [hw, hs]
  rw [ite_eq_right hs]
  exact copy _ _ fun t ht x hx => by
    rw [replicateWire_eq_iff (sc := sc) ht (hc x hx)]
    simp [hw, le_of_not_gt hw, Nat.pos_of_ne_zero hs]

/-- One step of the search for the largest argument slot `< k` that reads wire `w`, at two codes
side by side: the first reads the `n` inputs and has `Aa` argument slots and `sa` gates, the
second reads the next `p` inputs. The wire determines the code that can read it; `searchA` and
`searchB` search the two codes. -/
def dagParallelPrev (n p Aa sa : ℕ) (searchA searchB : ℕ → ℕ → ℕ → PrevResult × ℕ)
    (rem w k : ℕ) : PrevResult × ℕ :=
  if w < n then searchA rem w (min k Aa)
  else if w < n + p then
    if k ≤ Aa then (.miss, rem)
    else
      let res := searchB rem (w - n) (k - Aa)
      (res.1.shift Aa, res.2)
  else if w < n + p + sa then
    searchA rem (w - p) (min k Aa)
  else
    if k ≤ Aa then (.miss, rem)
    else
      let res := searchB rem (w - n - sa) (k - Aa)
      (res.1.shift Aa, res.2)

/-- `dagParallelPrev` is sound for the parallel code when the searches of both codes are sound
and every argument wire of the first code is one of its `n` inputs or its gates. -/
theorem dagParallelPrev_sound {n p : ℕ} {a b : List (Op × List ℕ) × List ℕ}
    (ha : ∀ x ∈ argWires a, x < n + a.1.length) {searchA searchB : ℕ → ℕ → ℕ → PrevResult × ℕ}
    (hsa : ∀ r u j, (searchA r u j).1.Sound (listPrevIdx? (argWires a) (· == u) j))
    (hsb : ∀ r u j, (searchB r u j).1.Sound (listPrevIdx? (argWires b) (· == u) j))
    (rem w k : ℕ) :
    (dagParallelPrev n p (argWires a).length a.1.length searchA searchB rem w k).1.Sound
      (listPrevIdx? (argWires (parallelCode n p a b)) (· == w) k) := by
  rw [argWires_parallelCode]
  unfold dagParallelPrev
  let right := shiftCodeWire (n + p) a.1.length ∘ shiftCodeWire 0 n
  have leftSearch (u : ℕ) (hw : (w < n ∧ u = w) ∨
      (n + p ≤ w ∧ w < n + p + a.1.length ∧ u = w - p)) :
      (searchA rem u (min k (argWires a).length)).1.Sound
      (listPrevIdx? ((argWires a).map (shiftCodeWire n p) ++
        (argWires b).map right) (· == w) k) := by
    rw [listPrevIdx?_append_beq, List.length_map, listPrevIdx?_map_beq (u := u)]
    · exact hsa rem u _
    · exact fun _ _ => by rw [shiftCodeWire_eq_iff]; omega
    · intro hm
      obtain ⟨x, _, he⟩ := List.mem_map.mp hm
      simp only [right, Function.comp_apply, shiftCodeWire_parallelRight_eq_iff] at he
      omega
  have rightSearch (v : ℕ) (hw : (n ≤ w ∧ w < n + p ∧ v = w - n) ∨
      (n + p + a.1.length ≤ w ∧ v = w - n - a.1.length)) :=
    PrevResult.sound_append_right (w := w) (f := right) (k := k) (b := rem)
      (List.length_map (as := argWires a) (shiftCodeWire n p))
      (fun hm => by
        obtain ⟨x, hmem, he⟩ := List.mem_map.mp hm
        have := ha x hmem
        rw [shiftCodeWire_eq_iff] at he
        omega)
      (fun _ _ => by
        simp only [right, Function.comp_apply, shiftCodeWire_parallelRight_eq_iff]
        omega)
      (hsb rem v _)
  by_cases hw : w < n
  · rw [ite_eq_left hw]
    exact leftSearch w (.inl ⟨hw, rfl⟩)
  rw [ite_eq_right hw]
  by_cases hp : w < n + p
  · rw [ite_eq_left hp]
    exact rightSearch (w - n) (.inl ⟨le_of_not_gt hw, hp, rfl⟩)
  rw [ite_eq_right hp]
  split
  · exact leftSearch (w - p) (.inr ⟨le_of_not_gt hp, by assumption, rfl⟩)
  · exact rightSearch (w - n - a.1.length) (.inr ⟨le_of_not_gt ‹_›, rfl⟩)

/-- One step of the search for the largest argument slot `< k` that reads wire `w`, at the
composition of a later code `d` after an earlier code `c` that reads `n` inputs and has `Ac`
argument slots, `sc` gates and `oc` outputs. A gate wire of `d` is read only in `d`. A wire of `c`
is read in `d` through the outputs of `c` that carry it, which `outPre` lists when it is
`some`; otherwise `pred j` searches the slots `< j` of `d` for them. On a miss the search falls
back to `c`.
`searchC` and `searchD` search the two codes. -/
def dagCompPrev (n Ac sc oc : ℕ) (searchC searchD : ℕ → ℕ → ℕ → PrevResult × ℕ)
    (outPre : Option (List ℕ)) (pred : ℕ → PrevResult) (rem w k : ℕ) : PrevResult × ℕ :=
  if n + sc ≤ w then
    if k ≤ Ac then (.miss, rem)
    else
      let res := searchD rem (oc + (w - (n + sc))) (k - Ac)
      (res.1.shift Ac, res.2)
  else if k ≤ Ac then
    searchC rem w k
  else
    match outPre with
    | some [] => searchC rem w Ac
    | some os =>
      match PrevResult.maxList (fun r o => searchD r o (k - Ac)) rem os with
      | (.hit j, rem1) => (.hit (Ac + j), rem1)
      | (.unknown, rem1) => (.unknown, rem1)
      | (.miss, rem1) => searchC rem1 w Ac
    | none =>
      match pred (k - Ac) with
      | .hit j => (.hit (Ac + j), rem)
      | .unknown => (.unknown, rem)
      | .miss => searchC rem w Ac

/-- `dagCompPrev` is sound for the composed code when the searches of both codes are sound, `c`
reads only its `n` inputs and its gates, `outPre` lists exactly the outputs of `c` that carry
`w` when it is `some`, and `pred` is sound at the cutoff for the renamed argument wires of `d`
when the search calls it: `outPre` is `none`, the cutoff reaches `d` and `w` is a wire of `c`. -/
theorem dagCompPrev_sound {n : ℕ} {c d : List (Op × List ℕ) × List ℕ} (hc : CodeBounded n c)
    {searchC searchD : ℕ → ℕ → ℕ → PrevResult × ℕ} {outPre : Option (List ℕ)}
    {pred : ℕ → PrevResult}
    {rem w k : ℕ}
    (hsc : ∀ r u j, (searchC r u j).1.Sound (listPrevIdx? (argWires c) (· == u) j))
    (hsd : ∀ r u j, (searchD r u j).1.Sound (listPrevIdx? (argWires d) (· == u) j))
    (hpre : ∀ os, outPre = some os → ∀ o, o ∈ os ↔ o < c.2.length ∧ c.2[o]? = some w)
    (hpred : outPre = none → (argWires c).length < k → w < n + c.1.length →
      (pred (k - (argWires c).length)).Sound
        (listPrevIdx? ((argWires d).map (compCodeWire n c)) (· == w) (k - (argWires c).length))) :
    (dagCompPrev n (argWires c).length c.1.length c.2.length searchC searchD outPre pred rem w
      k).1.Sound (listPrevIdx? (argWires (Circuit.compCode n d c)) (· == w) k) := by
  rw [argWires_compCode]
  unfold dagCompPrev
  by_cases hge : n + c.1.length ≤ w
  · rw [ite_eq_left hge]
    exact PrevResult.sound_append_right rfl (fun hw => (Nat.not_lt.mpr hge) (hc.1 w hw))
      (fun _ _ => compCodeWire_eq_iff_of_le hc.2 hge) (hsd rem _ _)
  rw [ite_eq_right hge]
  by_cases hkc : k ≤ (argWires c).length
  · rw [ite_eq_left hkc, listPrevIdx?_append, ite_eq_left hkc]
    exact hsc rem w k
  rw [ite_eq_right hkc]
  have hfall (b : ℕ) :
      (searchC b w (argWires c).length).1.Sound (listPrevIdx? (argWires c) (· == w) k) := by
    rw [listPrevIdx?_of_length_le (by omega)]
    exact hsc b w _
  cases outPre with
  | some os =>
    have h := sound_op_fallback (off := (argWires c).length) (rem := rem) rfl
      (lt_of_not_ge hge) (fun b u j => hsd b u j) (hpre os rfl) hfall
    rw [ite_eq_right hkc] at h
    cases os with
    | nil => simpa [PrevResult.maxList] using h
    | cons o os => exact h
  | none =>
    rw [listPrevIdx?_append, ite_eq_right hkc]
    have h := PrevResult.sound_fallback (off := (argWires c).length)
      (r := (pred (k - (argWires c).length), rem)) (hpred rfl (lt_of_not_ge hkc) (lt_of_not_ge hge))
      (fun b => hsc b w (argWires c).length)
    generalize pred (k - (argWires c).length) = r at h ⊢
    cases r <;> exact h

/-! ### Search at a family of codes -/

section Pi

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

open Cslib.Algorithms.Lean

/-- The largest argument slot `< k` that reads wire `w` in the members `t < m` of a code family,
appended over `n` shared inputs. A gate wire belongs to a single member, found by
`locateBlock`; an input wire is read only by the members that `DagCodeFamilyPrev.inputMembers`
lists. -/
def dagPiPrev (n m : ℕ) (fam : F) (w k : ℕ) : Option ℕ :=
  if n ≤ w then
    let g := w - n
    if g < memberSizeSum fam m then
      let t := locateBlock (memberSizeSum fam) m g
      let aOff := memberAritySum fam t
      let sOff := memberSizeSum fam t
      if k ≤ aOff then none
      else
        let mem := DagCodeFamily.member fam t
        let lim := min (dagArity mem.1) (k - aOff)
        (listPrevIdx? (argWires mem) (· == w - sOff) lim).map (aOff + ·)
    else none
  else
    let ts := (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m)
    (ts.map fun t =>
      let aOff := memberAritySum fam t
      if k ≤ aOff then none
      else
        let mem := DagCodeFamily.member fam t
        (listPrevIdx? (argWires mem) (· == w) (min (dagArity mem.1) (k - aOff))).map
          (aOff + ·)).foldr max none

/-- `dagPiPrev` is the last argument slot of the appended family that reads the wire before the
cutoff, when every argument wire of every member is one of the `n` inputs or a gate of the
member. -/
theorem listPrevIdx?_argWires_appendCodes {n m : ℕ} {fam : F}
    (hfam : ∀ t < m, ∀ x ∈ argWires (DagCodeFamily.member fam t),
      x < n + (DagCodeFamily.member fam t).1.length) (w k : ℕ) :
    listPrevIdx? (argWires (Circuit.appendCodes n ((List.range m).map (DagCodeFamily.member fam))))
      (· == w) k = dagPiPrev n m fam w k := by
  unfold dagPiPrev
  simp only [argWires_appendCodes, funext (DagCodeFamilySums.memberSizeSum_eq fam),
    funext (DagCodeFamilySums.memberAritySum_eq fam)]
  set P := dagPrefix (·.1.length) (DagCodeFamily.member fam)
  set B : ℕ → List ℕ := fun t => (argWires (DagCodeFamily.member fam t)).map (shiftCodeWire n (P t))
  have hprefLen (t) : ((List.range t).flatMap B).length =
      dagPrefix (fun c => dagArity c.1) (DagCodeFamily.member fam) t := by
    rw [List.length_flatMap]
    simp only [B, dagPrefix, List.length_map, length_argWires]
  by_cases hwn : n ≤ w
  · rw [ite_eq_left hwn]
    have locate (s : ℕ) (hs : s < m) (x : ℕ) (hx : x ∈ argWires (DagCodeFamily.member fam s))
        (hit : shiftCodeWire n (P s) x = w) :
        w - n < P m ∧ locateBlock P m (w - n) = s :=
      locateBlock_of_shiftCodeWire hs hwn (hfam s hs x hx) hit
    by_cases hg : w - n < P m
    · rw [ite_eq_left hg]
      obtain ⟨ht, hlo, -⟩ := locateBlock_spec hg (Nat.zero_le _)
      set t := locateBlock P m (w - n)
      rw [listPrevIdx?_flatMap_range_map_beq (q := t) (u := w - P t) k fun s hs x hx => ⟨
        fun hit => by
          obtain ⟨-, rfl⟩ := locate s hs x hx hit
          exact ⟨rfl, (shiftCodeWire_eq_iff_of_le (by omega)).mp hit⟩,
        by
          rintro ⟨rfl, rfl⟩
          exact (shiftCodeWire_eq_iff_of_le (by omega)).mpr rfl⟩]
      simp only [ht, ↓reduceIte]
      rw [hprefLen]
      split
      · simp [Nat.sub_eq_zero_of_le ‹_›]
      · rw [← length_argWires, listPrevIdx?_min_length]
    · rw [ite_eq_right hg]
      refine listPrevIdx?_eq_none_of_forall fun x hx => ?_
      obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact beq_eq_false_iff_ne.mpr fun hit => hg (locate s (List.mem_range.mp hs) u hu hit).1
  · rw [ite_eq_right hwn, listPrevIdx?_flatMap_range B m (· == w) k
      ((DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m)) fun s hs hnot x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        rw [beq_eq_false_iff_ne, ne_eq, shiftCodeWire_eq_iff_of_lt (lt_of_not_ge hwn)]
        rintro rfl
        exact hnot (List.mem_filter.mpr ⟨DagCodeFamilyPrev.mem_inputMembers fam n m u s
          (lt_of_not_ge hwn) hs (Or.inr hu), decide_eq_true hs⟩)]
    congr 2
    · funext t
      simp only [hprefLen, B, listPrevIdx?_map_beq fun _ _ => shiftCodeWire_eq_iff_of_lt
        (lt_of_not_ge hwn)]
      split
      · simp [Nat.sub_eq_zero_of_le ‹_›]
      · rw [← listPrevIdx?_min_length, length_argWires]
    · simp

end Pi

-- Two copies of a NOT gate on the input, joined by an AND of their outputs: the argument wires of
-- the balanced code are `[0, 0, 1, 2]`. The input is last read before slot `4` at slot `1`. The
-- left copy's gate `1` is not read before slot `2`, and `op` reads it at slot `2` through the left
-- copy's output.
private example :
    let c : List (Op × List ℕ) × List ℕ := ([(.not, [0])], [1])
    let opc : List (Op × List ℕ) × List ℕ := ([(.and, [0, 1])], [2])
    let search (w k : ℕ) := (dagBalArgPrev 1 [c, c] 1 1 2 (fun o => opc.2[o]?)
      (fun r u j => (PrevResult.ofOption (listPrevIdx? (argWires opc) (· == u) j), r))
      [0, 1] 3 10 0 2 w k).1
    search 0 4 = .hit 1 ∧ search 1 2 = .miss ∧ search 1 4 = .hit 2 := by
  decide

end Cslib.Circuits.Boolean
