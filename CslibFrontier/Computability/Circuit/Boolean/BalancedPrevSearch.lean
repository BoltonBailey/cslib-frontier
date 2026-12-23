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
# Previous argument slot search in a balanced range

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
the halving fuel runs out, the search answers `unknown`.

## Main definitions

* `dagBalArgPrev`: the budgeted search for the largest argument slot before a cutoff that reads
  a wire, in the balanced code of a range of members.

## Main results

* `listPrevIdx?_map_compCodeWire`: for a wire of the earlier part of a composition (an input or a
  gate), a search of the later part's renamed wires is a search for the outputs that carry it.
* `dagBalArgPrev_sound`: every `hit` and `miss` of the search agrees with `listPrevIdx?` over the
  argument wires of the balanced code. This holds for every budget when the callbacks read the
  outputs of `op` and search its argument slots soundly, `op` has `o` outputs and reads only its
  gates and `2 * o` inputs, every member has `o` outputs and reads only the `n` inputs and its
  gates, `ts` lists every member that reads or outputs an input wire, and the halving fuel
  suffices.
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

end Balanced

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
