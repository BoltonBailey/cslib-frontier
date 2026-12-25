/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExprPolyTime
import CslibFrontier.Computability.Circuit.Boolean.WireExprRangePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.PrefixDrop
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time candidate preimages of wire expressions

`WireExpr.cands f y n` lists candidate preimages of `y` below `n` under `f`, and
`WireExpr.preimages f y n` keeps the true ones. Neither is polynomial-time as it stands: a
constant affine piece lists every input below `n`, and `n` is binary. For a non-degenerate `f`
the lists have at most `f.fanout` entries (`WireExpr.length_cands_le`), so a machine that caps
every list at `cap` entries computes them exactly once `f.fanout ≤ cap`.

That machine runs on the preorder tokens of `f` (`eWireExpr`), in the style of `wRangeRun`. A
command lists the candidates of the subtree at a token position; the parent maps, appends or
expands the lists on the value stack. A `digits` node with base `R` runs its high part once per
low digit below `R`, and a `comp` node runs its inner part once per candidate of its outer part,
reading the bound on the inner values off the range machine. The run halts within
`4 * |tokens| * f.fanout` steps. Its lists keep at most `cap` entries, whose bit sizes grow by at
most the encoded length of the tokens plus seven per step, so with `cap` in unary the machine is
polynomial-time.

## Main definitions

* `Cslib.Circuits.Boolean.wireCandsBounded`: the candidates, capped at `cap` entries.
* `Cslib.Circuits.Boolean.wirePreimagesBounded`: the preimages among the capped candidates.

## Main results

* `Cslib.Circuits.Boolean.wireCandsBounded_eq`, `Cslib.Circuits.Boolean.wirePreimagesBounded_eq`:
  for a non-degenerate `f` with `f.fanout ≤ cap`, they are `f.cands` and `f.preimages`.
* `Cslib.Circuits.Boolean.mem_preimages_of_mem_wirePreimagesBounded`: for every `f` and `cap`,
  the capped preimages are preimages.
* `Cslib.Circuits.Boolean.wirePreimagesBounded_cond_eq`: for a `cond` map that never reaches its
  second branch below `m`, with a non-degenerate first branch, fanout at most `cap` and injective
  below `m`, the capped preimages are the preimages, even when the second branch is degenerate.
* `Cslib.Circuits.Boolean.wirePreimagesBounded_cond_eq_of_le`: for a `cond` map that never reaches
  its first branch below `m`, with a non-degenerate second branch and fanout at most `cap`, the
  capped preimages are the preimages, even when the first branch is degenerate.
* `Cslib.Circuits.Boolean.wireCandsBounded_polyTime`,
  `Cslib.Circuits.Boolean.wirePreimagesBounded_polyTime`: both are polynomial-time under
  `eWireExpr`, a unary cap and binary `y` and `n`.
* `Cslib.Circuits.Boolean.length_wirePreimagesBounded_le`: the capped preimages have at most
  `cap` entries.
* `Cslib.Circuits.Boolean.size_le_of_mem_wireCandsBounded`: the capped candidates have bit size at
  most `y`'s plus a term polynomial in the cap and the encoded length of `f`.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] unary_add' binary_add' binary_sub' binary_mul' binary_div' binary_mod'
  binary_lt' binary_le' wEvalRun_polyTime wRangeRun_polyTime wireExpr_eval_polyTime

/-! ### The candidate machine -/

/-- Command of the candidate machine: `.inl (pos, y, n)` lists the candidates of `y` below `n`
under the subtree at token `pos`; `.inr (.inl (R, s))` maps `(· * R + s)` over the top list;
`.inr (.inr (.inl (pos, n)))` replaces the top list by the candidates below `n` under the subtree
at `pos` of each of its entries, appended; and `.inr (.inr (.inr ()))` appends the top list to the
one below it. -/
private abbrev WCandCmd := (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ Unit

/-- Encoding of `WCandCmd`: token positions in unary, everything else in binary. -/
private abbrev eWCandCmd : WCandCmd ↪ List Bool :=
  encSum (encProd encUnary (encProd encNat encNat))
    (encSum (encProd encNat encNat) (encSum (encProd encUnary encNat) encUnit))

/-- The step of `.inl (pos, y, n)` once the token at `pos` is read. Lists are capped at `cap`
entries, and a `digits` node runs at most `cap` low digits. -/
private def wCandTok (toks : List WireTok) (cap pos y n : ℕ) (cs : List WCandCmd)
    (vs : List (List ℕ)) : WireTok → List WCandCmd × List (List ℕ)
  | .affine a b =>
    (cs, (if a = 0 then [] else if b ≤ y ∧ (y - b) % a = 0 then [(y - b) / a].take cap else []) ::
      vs)
  | .digits R hiSz =>
    if R = 0 then (.inl (pos + 1 + hiSz, y - wEvalRun toks (pos + 1) 0, n) :: cs, vs)
    else (((List.range (min cap R)).flatMap fun s =>
      [.inl (pos + 1, y - wEvalRun toks (pos + 1 + hiSz) s, n), .inr (.inl (R, s)),
        .inr (.inr (.inr ()))]) ++ cs, [] :: vs)
  | .cond _ c loSz =>
    (.inl (pos + 1, y, n) :: .inl (pos + 1 + loSz, y, n) :: .inr (.inl (1, c)) ::
      .inr (.inr (.inr ())) :: cs, vs)
  | .comp fSz =>
    (.inl (pos + 1, y, wRangeRun toks (pos + 1 + fSz) n) :: .inr (.inr (.inl (pos + 1 + fSz, n))) ::
      cs, vs)
  | .table l => (cs, ((WireExpr.table l).cands y n).take cap :: vs)

/-- One step of the candidate machine on the token list `toks`, capping lists at `cap` entries.
A missing token has no candidates. -/
private def wCandStep (toks : List WireTok) (cap : ℕ) :
    List WCandCmd × List (List ℕ) → List WCandCmd × List (List ℕ)
  | ([], vs) => ([], vs)
  | (.inl (pos, y, n) :: cs, vs) => toks[pos]?.elim (cs, [] :: vs) (wCandTok toks cap pos y n cs vs)
  | (.inr (.inl (R, s)) :: cs, xs :: vs) => (cs, (xs.map (· * R + s)).take cap :: vs)
  | (.inr (.inl _) :: cs, []) => (cs, [])
  | (.inr (.inr (.inl (pos, n))) :: cs, zs :: vs) =>
    (((zs.take cap).flatMap fun z => [.inl (pos, z, n), .inr (.inr (.inr ()))]) ++ cs, [] :: vs)
  | (.inr (.inr (.inl _)) :: cs, []) => (cs, [])
  | (.inr (.inr (.inr _)) :: cs, r :: l :: vs) => (cs, (l ++ r).take cap :: vs)
  | (.inr (.inr (.inr _)) :: cs, vs) => (cs, vs)

/-- The candidate machine: `4 * toks.length * (cap + 1)` steps from listing the candidates of `y`
below `n` under the tokens from position `0`, then the top list (`[]` if there is none). -/
private def wCandRun (toks : List WireTok) (cap y n : ℕ) : List ℕ :=
  (((wCandStep toks cap)^[4 * toks.length * (cap + 1)] ([.inl (0, y, n)], [])).2).headD []

/-- Candidate preimages of `y` below `n` under `f`, capped at `cap` entries. They are
`f.cands y n` when `f` is non-degenerate and `f.fanout ≤ cap` (`wireCandsBounded_eq`). -/
def wireCandsBounded (f : WireExpr) (cap y n : ℕ) : List ℕ :=
  wCandRun (wireToFlat f) cap y n

/-- The preimages of `y` below `n` under `f` among `wireCandsBounded f cap y n`, without
repetition. They are `f.preimages y n` when `f` is non-degenerate and `f.fanout ≤ cap`
(`wirePreimagesBounded_eq`). -/
def wirePreimagesBounded (f : WireExpr) (cap y n : ℕ) : List ℕ :=
  ((wireCandsBounded f cap y n).filter fun j => decide (j < n ∧ f.eval j = y)).dedup

/-! ### Bounds -/

/-- A position plus the bit size of its range is at most `P`, targets have bit size at most `Y`,
and map parameters at most `L`. -/
private def wCandCmdOk (L P Y : ℕ) : WCandCmd → Prop
  | .inl (pos, y, n) => pos + n.size ≤ P ∧ y.size ≤ Y
  | .inr (.inl (R, s)) => R.size ≤ L ∧ s.size ≤ L
  | .inr (.inr (.inl (pos, n))) => pos + n.size ≤ P
  | .inr (.inr (.inr _)) => True

/-- A list of at most `cap` entries of bit size at most `Y`. -/
private abbrev CappedList (cap Y : ℕ) (xs : List ℕ) : Prop :=
  xs.length ≤ cap ∧ ∀ v ∈ xs, v.size ≤ Y

private theorem wCandTok_ok {toks : List WireTok} {cap L C V P Y pos y n : ℕ} {tok : WireTok}
    {rest : List WCandCmd} {vs : List (List ℕ)} (hL : (encList eWireTok toks).length + 6 ≤ L)
    (htok : tok ∈ toks) (hpos : pos + n.size ≤ P) (hy : y.size ≤ Y)
    (hC : rest.length + 1 ≤ C) (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, wCandCmdOk L (P + (L + 3 * L * L)) (Y + (L + 1)) d)
    (hvs' : ∀ v ∈ vs, CappedList cap (Y + (L + 1)) v)
    (push : ∀ v, CappedList cap (Y + (L + 1)) v →
      StackBounds (C + (3 * cap + 3)) (V + 1) (wCandCmdOk L (P + (L + 3 * L * L)) (Y + (L + 1)))
        (CappedList cap (Y + (L + 1))) (rest, v :: vs)) :
    StackBounds (C + (3 * cap + 3)) (V + 1) (wCandCmdOk L (P + (L + 3 * L * L)) (Y + (L + 1)))
      (CappedList cap (Y + (L + 1))) (wCandTok toks cap pos y n rest vs tok) := by
  have htb := wireTokBits_mem_le htok
  have pushAll (cmds : List WCandCmd) (hlen : cmds.length ≤ 3 * cap + 4)
      (hcmds : ∀ c ∈ cmds, wCandCmdOk L (P + (L + 3 * L * L)) (Y + (L + 1)) c) :
      StackBounds (C + (3 * cap + 3)) (V + 1) (wCandCmdOk L (P + (L + 3 * L * L)) (Y + (L + 1)))
        (CappedList cap (Y + (L + 1))) (cmds ++ rest, vs) :=
    StackBounds.pushCmds hC (by omega) hV hcmds hrest hvs'
  cases tok <;> simp only [wireTokBits] at htb
  case affine a b =>
    have hle := Nat.size_le_size ((Nat.div_le_self (y - b) a).trans (Nat.sub_le y b))
    refine push _ ⟨by split_ifs <;> simp, fun v hv => ?_⟩
    split_ifs at hv
    · simp at hv
    · obtain rfl := List.mem_singleton.mp (List.mem_of_mem_take hv)
      omega
    · simp at hv
  case table l =>
    refine push _ ⟨by simp, fun v hv => ?_⟩
    have hv' := List.mem_of_mem_take hv
    simp only [WireExpr.cands, List.mem_append, List.mem_filter, List.mem_range,
      List.mem_singleton] at hv'
    rcases hv' with ⟨hlt, _⟩ | rfl
    · exact (Nat.size_le_self v).trans (by omega)
    · omega
  case' digits R hiSz =>
    have hsub := Nat.size_le_size (Nat.sub_le y (wEvalRun toks (pos + 1) 0))
    simp only [wCandTok]
    split_ifs
    on_goal 2 =>
      refine ⟨?_, ?_, List.forall_mem_append.mpr ⟨fun cm hcm => ?_, hrest⟩,
        List.forall_mem_cons.mpr ⟨⟨Nat.zero_le _, by simp⟩, hvs'⟩⟩
      · simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
          List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        omega
      · simp only [List.length_cons]
        omega
      · obtain ⟨s, hs, hcm⟩ := List.mem_flatMap.mp hcm
        have hsR := Nat.size_le_size (((List.mem_range.mp hs).trans_le (min_le_right _ _)).le)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
        rcases hcm with rfl | rfl | rfl
        · exact ⟨by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans (by omega)⟩
        · exact ⟨by omega, by omega⟩
        · trivial
    refine pushAll [_] (by simp) ?_
  case' cond R c loSz => refine pushAll [_, _, _, _] (by simp) ?_
  case' comp fSz =>
    have hrb := wRangeRun_size_le toks (pos + 1 + fSz) n
    have hmul : 3 * toks.length * ((encList eWireTok toks).length + 6) ≤ 3 * L * L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3
        ((length_le_length_encList eWireTok toks).trans (by omega))) hL
    refine pushAll [_, _] (by simp) ?_
  all_goals
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      wCandCmdOk, Nat.size_one]
    omega

private theorem wCandStep_ok (toks : List WireTok) (cap : ℕ) {C V P Y : ℕ}
    {st : List WCandCmd × List (List ℕ)}
    (h : StackBounds C V (wCandCmdOk ((encList eWireTok toks).length + 6) P Y)
      (CappedList cap Y) st) :
    let L := (encList eWireTok toks).length + 6
    StackBounds (C + (3 * cap + 3)) (V + 1) (wCandCmdOk L (P + (L + 3 * L * L)) (Y + (L + 1)))
      (CappedList cap (Y + (L + 1))) (wCandStep toks cap st) := by
  set L := (encList eWireTok toks).length + 6
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_)
    (fun _ hv => ⟨hv.1, fun v h => (hv.2 v h).trans (Nat.le_add_right ..)⟩) (fun _ => rfl) ?_
  · rcases c with ⟨pos, y, n⟩ | ⟨R, s⟩ | ⟨pos, n⟩ | _
    · obtain ⟨h1, h2⟩ := hc
      exact ⟨by omega, by omega⟩
    · exact hc
    · exact Nat.le_trans hc (Nat.le_add_right ..)
    · trivial
  intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
  rcases cmd with ⟨pos, y, n⟩ | ⟨R, s⟩ | ⟨pos, n⟩ | _ <;> simp only [wCandCmdOk] at hcmd
  · simp only [wCandStep]
    cases htok : toks[pos]? with
    | none => exact push [] ⟨Nat.zero_le _, by simp⟩
    | some tok =>
      exact wCandTok_ok le_rfl (List.mem_of_getElem? htok) hcmd.1 hcmd.2 hC hV hrest hvs' push
  · exact StackBounds.unVal (fun xs => (xs.map (· * R + s)).take cap)
      (fun l => wCandStep toks cap (.inr (.inl (R, s)) :: rest, l)) hC (Nat.le_add_right ..) hV
      hrest hvs hvs' fun xs hxs => ⟨by simp, fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
        have := hxs.2 u hu
        have := Nat.size_mul_le u R
        have := Nat.size_add_le_max (u * R) s
        omega⟩
  · cases vs with
    | nil => exact pop
    | cons zs vs' =>
      simp only [wCandStep]
      refine StackBounds.pushCmds hC ?_ (by simpa using hV) (fun cm hcm => ?_) hrest
        (List.forall_mem_cons.mpr ⟨⟨Nat.zero_le _, by simp⟩, (List.forall_mem_cons.mp hvs').2⟩)
      · simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul, List.length_take]
        omega
      · obtain ⟨z, hz, hcm⟩ := List.mem_flatMap.mp hcm
        have := (hvs zs List.mem_cons_self).2 z (List.mem_of_mem_take hz)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
        rcases hcm with rfl | rfl
        · exact ⟨by omega, by omega⟩
        · trivial
  · exact StackBounds.binVal (fun l r => (l ++ r).take cap)
      (fun l => wCandStep toks cap (.inr (.inr (.inr ())) :: rest, l)) hC (Nat.le_add_right ..) hV
      hrest hvs hvs' fun l r hl hr => ⟨by simp, fun v hv =>
        ((List.mem_append.mp (List.mem_of_mem_take hv)).elim (hl.2 v) (hr.2 v)).trans
          (Nat.le_add_right ..)⟩

/-! ### Polynomial time -/

/-- The step of `.inl (pos, y, n)` reads the token at `pos` and dispatches on it. -/
private theorem wCandStep_inl_polyTime :
    ComputableInPolyTime
      (fun q : ((List WireTok × ℕ) × List WCandCmd × List (List ℕ)) × ℕ × ℕ × ℕ =>
        wCandStep q.1.1.1 q.1.1.2 (.inl q.2 :: q.1.2.1, q.1.2.2))
      (encProd (encProd (encProd (encList eWireTok) encUnary)
        (encStackPair eWCandCmd (encList encNat))) (encProd encUnary (encProd encNat encNat)))
      (encStackPair eWCandCmd (encList encNat)) := by
  let encP := encProd (encProd (encProd (encList eWireTok) encUnary)
    (encStackPair eWCandCmd (encList encNat))) (encProd encUnary (encProd encNat encNat))
  refine (optionElimWithInput (encA := encP) (encB := eWireTok)
    (encC := encStackPair eWCandCmd (encList encNat))
    (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
    (wireTok_cases_polyTime (encIn := encProd encP eWireTok) (t := Prod.snd)
      (F := fun q t => wCandTok q.1.1.1.1 q.1.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2
        q.1.1.2.1 q.1.1.2.2 t) (by polytime) ?_ ?_ ?_ ?_ ?_)).of_enc_eq fun _ => rfl
  all_goals simp only [wCandTok, WireExpr.cands, List.getD_eq_getElem?_getD]
  on_goal 5 =>
    exact prod (by polytime) (cons' (listTakeWithInput (listAppend'
      (filterWithInput (range_binary' (length_list' (by polytime))) (by polytime))
      (by polytime)) (by polytime)) (by polytime))
  all_goals polytime

private theorem wCandStep_polyTime :
    ComputableInPolyTime
      (fun q : (List WireTok × ℕ) × List WCandCmd × List (List ℕ) => wCandStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eWireTok) encUnary) (encStackPair eWCandCmd (encList encNat)))
      (encStackPair eWCandCmd (encList encNat)) := by
  let encS :=
    encProd (encProd (encList eWireTok) encUnary) (encStackPair eWCandCmd (encList encNat))
  let encOut := encStackPair eWCandCmd (encList encNat)
  refine sumStackStep_polyTime (fun p : List WireTok × ℕ => wCandStep p.1 p.2) (fun _ _ => rfl)
    wCandStep_inl_polyTime ?_
  let encR := encProd encS (encSum (encProd encNat encNat)
    (encSum (encProd encUnary encNat) encUnit))
  refine (sumElimWithInput (eg := encR) (ed := encOut) (value := fun p => p.2)
    (left := fun p c => wCandStep p.1.1.1 p.1.1.2 (.inr (.inl c) :: p.1.2.1, p.1.2.2))
    (right := fun p c => wCandStep p.1.1.1 p.1.1.2 (.inr (.inr c) :: p.1.2.1, p.1.2.2))
    (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `.inr (.inl (R, s))`: map `(· * R + s)` over the top list
    exact (optionElimWithInput (encA := encProd encR (encProd encNat encNat))
      (encB := encList encNat) (encC := encOut)
      (value := fun p => p.1.1.2.2.head?)
      (fallback := fun p => (p.1.1.2.1, []))
      (body := fun p xs => (p.1.1.2.1,
        (xs.map (· * p.2.1 + p.2.2)).take p.1.1.1.2 :: p.1.1.2.2.tail))
      (by polytime) (by polytime) (by polytime)).of_enc_eq
      fun ⟨⟨⟨_, _, vs⟩, _⟩, _⟩ => by cases vs <;> rfl
  let encT := encProd encR (encSum (encProd encUnary encNat) encUnit)
  refine (sumElimWithInput (eg := encT) (ed := encOut) (value := fun p => p.2)
    (left := fun p c =>
      wCandStep p.1.1.1.1 p.1.1.1.2 (.inr (.inr (.inl c)) :: p.1.1.2.1, p.1.1.2.2))
    (right := fun p c =>
      wCandStep p.1.1.1.1 p.1.1.1.2 (.inr (.inr (.inr c)) :: p.1.1.2.1, p.1.1.2.2))
    (by polytime) ?_ ?_).of_enc_eq fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `.inr (.inr (.inl (pos, n)))`: expand each entry of the top list
    exact (optionElimWithInput (encA := encProd encT (encProd encUnary encNat))
      (encB := encList encNat) (encC := encOut)
      (value := fun p => p.1.1.1.2.2.head?)
      (fallback := fun p => (p.1.1.1.2.1, []))
      (body := fun p zs => (((zs.take p.1.1.1.1.2).flatMap fun z =>
          [(.inl (p.2.1, z, p.2.2) : WCandCmd), .inr (.inr (.inr ()))]) ++ p.1.1.1.2.1,
        [] :: p.1.1.1.2.2.tail))
      (by polytime) (by polytime) (by polytime)).of_enc_eq
      fun ⟨⟨⟨⟨_, _, vs⟩, _⟩, _⟩, _⟩ => by cases vs <;> rfl
  · -- `.inr (.inr (.inr ()))`: append the top list to the one below it
    exact (optionElimWithInput (encA := encProd encT encUnit) (encB := encList encNat)
      (encC := encOut) (value := fun p => p.1.1.1.2.2.tail.head?)
      (fallback := fun p => (p.1.1.1.2.1, p.1.1.1.2.2))
      (body := fun p l => (p.1.1.1.2.1,
        (l ++ p.1.1.1.2.2.headD []).take p.1.1.1.1.2 :: p.1.1.1.2.2.tail.tail))
      (by polytime) (by polytime) (by polytime)).of_enc_eq
      fun ⟨⟨⟨⟨_, _, vs⟩, _⟩, _⟩, _⟩ => by rcases vs with _ | ⟨_, _ | _⟩ <;> rfl

private theorem wCandRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List WireTok} {cap y n : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eWireTok))
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat) (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wCandRun (toks x) (cap x) (y x) (n x)) encIn
      (encList encNat) := by
  have hsize {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
      PolyBounded (fun x => (encIn x).length) fun x => (f x).size := by
    simpa only [length_encNat_eq_size] using hf.polyBounded_length
  have hL := ht.polyBounded_length.add (.const 6)
  have hK := hcap.polyBounded
  refine boundedStackRun_polyTime (fun p : List WireTok × ℕ => wCandStep p.1 p.2) (ht.prod hcap)
    (by polytime : ComputableInPolyTime (fun x => 4 * (toks x).length * (cap x + 1)) encIn
      encUnary)
    (start := fun x => (.inl (0, y x, n x) : WCandCmd)) (by polytime) wCandStep_polyTime
    (fun x => wCandCmdOk ((encList eWireTok (toks x)).length + 6)) (fun x => CappedList (cap x))
    [] 2 (by growth_poly [hK]) (.mul (.const 2) hK) hK (hsize hn) (hsize hy)
    (by growth_poly [hL]) (hL.add (.const 1)) (hL.mul (.const 4))
    (fun _ => ⟨(Nat.zero_add _).le, le_rfl⟩) ?_ ?_ (fun x => wCandStep_ok (toks x) (cap x))
  · intro x P Y c hc
    rcases c with ⟨pos, y, n⟩ | ⟨R, s⟩ | ⟨pos, n⟩ | _ <;>
      enc_len [wCandCmdOk, encUnit_apply, length_encNat_eq_size] at hc ⊢
  · intro x B xs hxs
    refine (length_encList_le encNat xs (b := B) fun v hv => ?_).trans ?_
    · rw [length_encNat_eq_size]
      exact hxs.2 v hv
    · have := Nat.mul_le_mul_right (2 * B + 1) hxs.1
      linarith

private theorem wCandRun_capped (toks : List WireTok) (cap y n : ℕ) :
    CappedList cap (y.size + 4 * toks.length * (cap + 1) * ((encList eWireTok toks).length + 7))
      (wCandRun toks cap y n) :=
  StackBounds.val_headD_iterate (wCandCmdOk ((encList eWireTok toks).length + 6)) (CappedList cap)
    (wCandStep toks cap) _ _ _
    (show wCandCmdOk _ n.size y.size (.inl (0, y, n)) from ⟨(Nat.zero_add _).le, le_rfl⟩)
    (wCandStep_ok toks cap) _ [] fun _ => ⟨Nat.zero_le _, by simp⟩

/-- The capped candidates have at most `cap` entries. -/
theorem length_wireCandsBounded_le (f : WireExpr) (cap y n : ℕ) :
    (wireCandsBounded f cap y n).length ≤ cap :=
  (wCandRun_capped (wireToFlat f) cap y n).1

/-- The capped preimages have at most `cap` entries. -/
theorem length_wirePreimagesBounded_le (f : WireExpr) (cap y n : ℕ) :
    (wirePreimagesBounded f cap y n).length ≤ cap :=
  (List.dedup_sublist _).length_le.trans
    ((List.length_filter_le _ _).trans (length_wireCandsBounded_le f cap y n))

/-- The capped candidates have bit size at most `y`'s plus
`4 * |eWireExpr f| * (cap + 1) * (|eWireExpr f| + 7)`. -/
theorem size_le_of_mem_wireCandsBounded {f : WireExpr} {cap y n v : ℕ}
    (hv : v ∈ wireCandsBounded f cap y n) :
    v.size ≤ y.size + 4 * (eWireExpr f).length * (cap + 1) * ((eWireExpr f).length + 7) := by
  have hlen := length_le_length_encList eWireTok (wireToFlat f)
  have h := (wCandRun_capped (wireToFlat f) cap y n).2 v hv
  dsimp only [eWireExpr, Function.Embedding.coeFn_mk]
  exact h.trans (by gcongr)

/-- `wireCandsBounded` is polynomial-time under `eWireExpr`, a unary cap and binary `y` and
`n`. -/
theorem wireCandsBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {cap y n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wireCandsBounded (f x) (cap x) (y x) (n x))
      encIn (encList encNat) :=
  wCandRun_polyTime (wireToFlat_polyTime hf) hcap hy hn

/-- `wirePreimagesBounded` is polynomial-time under `eWireExpr`, a unary cap and binary `y` and
`n`. -/
theorem wirePreimagesBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {cap y n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wirePreimagesBounded (f x) (cap x) (y x) (n x))
      encIn (encList encNat) :=
  (filterWithInput (wireCandsBounded_polyTime hf hcap hy hn) (by polytime)).dedup

/-! ### Correctness -/

private theorem getElem?_add_of_prefix_drop {α : Type*} {l₀ l : List α} {pos : ℕ}
    (h : l₀ <+: l.drop pos) (k : ℕ) (hk : k < l₀.length) : l[pos + k]? = l₀[k]? := by
  rw [← List.getElem?_drop, List.prefix_iff_getElem?.1 h k hk, List.getElem?_eq_getElem hk]

/-- The list the candidate machine computes: `WireExpr.cands`, except that an affine piece of slope
zero lists nothing. -/
private def wCandTarget : WireExpr → ℕ → ℕ → List ℕ
  | .affine a b, y, _ => if a = 0 then [] else if b ≤ y ∧ (y - b) % a = 0 then [(y - b) / a] else []
  | .digits R hi lo, y, n =>
    if R = 0 then wCandTarget lo (y - hi.eval 0) n
    else (List.range R).flatMap fun s => (wCandTarget hi (y - lo.eval s) n).map (· * R + s)
  | .cond _ c lo hi, y, n => wCandTarget lo y n ++ (wCandTarget hi y n).map (· + c)
  | .comp f g, y, n => (wCandTarget f y (g.rangeBound n)).flatMap fun z => wCandTarget g z n
  | .table l, y, n => (WireExpr.table l).cands y n

private theorem length_wCandTarget_le : ∀ (f : WireExpr) y n, (wCandTarget f y n).length ≤ f.fanout
  | .affine a b, y, n => by simp only [wCandTarget, WireExpr.fanout]; split_ifs <;> simp
  | .digits R hi lo, y, n => by
    simp only [wCandTarget, WireExpr.fanout]
    split_ifs
    · exact length_wCandTarget_le lo _ _
    · refine (List.length_flatMap_le (k := hi.fanout) fun s _ => ?_).trans (by simp)
      rw [List.length_map]
      exact length_wCandTarget_le hi _ _
  | .cond R c lo hi, y, n => by
    simp only [wCandTarget, WireExpr.fanout, List.length_append, List.length_map]
    exact Nat.add_le_add (length_wCandTarget_le lo _ _) (length_wCandTarget_le hi _ _)
  | .comp f g, y, n => (List.length_flatMap_le fun z _ => length_wCandTarget_le g z n).trans
      (Nat.mul_le_mul_right _ (length_wCandTarget_le f _ _))
  | .table l, y, n => (WireExpr.table l).length_cands_le trivial y n

private theorem wCandTarget_eq_cands : ∀ (f : WireExpr), f.Nondeg → ∀ y n,
    wCandTarget f y n = f.cands y n
  | .affine a b, h, y, n => by
    simp only [WireExpr.Nondeg] at h
    simp [wCandTarget, WireExpr.cands, h.ne']
  | .digits R hi lo, h, y, n => by
    simp only [wCandTarget, WireExpr.cands]
    split_ifs with hR
    · exact wCandTarget_eq_cands lo (h.1 hR) _ _
    · simp only [wCandTarget_eq_cands hi (h.2 hR)]
  | .cond R c lo hi, h, y, n => by
    simp only [wCandTarget, WireExpr.cands, wCandTarget_eq_cands lo h.1,
      wCandTarget_eq_cands hi h.2]
  | .comp f g, h, y, n => by
    simp only [wCandTarget, WireExpr.cands, wCandTarget_eq_cands f h.1, wCandTarget_eq_cands g h.2]
  | .table l, _, y, n => rfl

/-- Started at token `pos` on the subtree `f`, the candidate machine lists `wCandTarget f y n`
within `4 * |wireToFlat f| * f.fanout` steps when `f.fanout ≤ cap`. -/
private def WCandRuns (toks : List WireTok) (cap : ℕ) (f : WireExpr) : Prop :=
  ∀ pos, wireToFlat f <+: toks.drop pos → f.fanout ≤ cap →
    ∀ y n (cs : List WCandCmd) (vs : List (List ℕ)),
      ∃ steps ≤ 4 * (wireToFlat f).length * f.fanout,
        (wCandStep toks cap)^[steps] (.inl (pos, y, n) :: cs, vs) = (cs, wCandTarget f y n :: vs)

open Cslib.ForMathlib.List in
private theorem wCandRuns_affine (toks : List WireTok) (cap a b : ℕ) :
    WCandRuns toks cap (.affine a b) := by
  intro pos hsub hcap y n cs vs
  have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
  simp only [WireExpr.fanout] at hcap
  refine ⟨1, by simp [wireToFlat, WireExpr.fanout], ?_⟩
  simp only [Function.iterate_one, wCandStep, h0, Option.elim, wCandTok, wCandTarget]
  split_ifs <;> simp [List.take_of_length_le (show [(y - b) / a].length ≤ cap by simpa)]

open Cslib.ForMathlib.List in
private theorem wCandRuns_table (toks : List WireTok) (cap : ℕ) (l : List ℕ) :
    WCandRuns toks cap (.table l) := by
  intro pos hsub hcap y n cs vs
  have h0 := (prefix_drop_cons_append (l₁ := []) (l₂ := []) hsub).1
  refine ⟨1, ?_, ?_⟩
  · simp only [wireToFlat, List.length_singleton, WireExpr.fanout]
    omega
  · simp only [Function.iterate_one, wCandStep, h0, Option.elim, wCandTok, wCandTarget,
      List.take_of_length_le (((WireExpr.table l).length_cands_le trivial y n).trans hcap)]

open Cslib.ForMathlib.List in
private theorem wCandRuns_digits {toks : List WireTok} {cap R : ℕ} {hi lo : WireExpr}
    (ihHi : WCandRuns toks cap hi) (ihLo : WCandRuns toks cap lo) :
    WCandRuns toks cap (.digits R hi lo) := by
  intro pos hsub hcap y n cs vs
  obtain ⟨h0, hhi, hlo⟩ := prefix_drop_cons_append hsub
  have hhiEval (j : ℕ) := wEvalRun_eq toks (pos + 1) hi (getElem?_add_of_prefix_drop hhi) j
  have hloEval (j : ℕ) := wEvalRun_eq toks (pos + 1 + (wireToFlat hi).length) lo
    (getElem?_add_of_prefix_drop hlo) j
  by_cases hR : R = 0
  · subst hR
    obtain ⟨s1, hs1, hr1⟩ := ihLo _ hlo (by simpa [WireExpr.fanout] using hcap)
      (y - hi.eval 0) n cs vs
    refine ⟨s1 + 1, ?_, ?_⟩
    · have := lo.fanout_pos
      simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout, ↓reduceIte]
      nlinarith
    · simp [wCandStep, wCandTok, h0, hhiEval, hr1, wCandTarget]
  have hfan : (WireExpr.digits R hi lo).fanout = R * hi.fanout := by simp [WireExpr.fanout, hR]
  rw [hfan] at hcap
  have hRle : R ≤ cap := (Nat.le_mul_of_pos_right R hi.fanout_pos).trans hcap
  obtain ⟨sL, hsL, hrL⟩ := stackRun_flatMap (wCandStep toks cap) cap (List.range R)
    (fun s => [.inl (pos + 1, y - wEvalRun toks (pos + 1 + (wireToFlat hi).length) s, n),
      .inr (.inl (R, s)), .inr (.inr (.inr ()))])
    (fun s => (wCandTarget hi (y - lo.eval s) n).map (· * R + s))
    (4 * (wireToFlat hi).length * hi.fanout + 2)
    (fun s _ cs' acc vs' hacc => by
      obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) hhi
        ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hR)).trans hcap) (y - lo.eval s) n
        (.inr (.inl (R, s)) :: .inr (.inr (.inr ())) :: cs') (acc :: vs')
      refine ⟨1 + (1 + s1), by omega, ?_⟩
      have hlen1 : ((wCandTarget hi (y - lo.eval s) n).map (· * R + s)).length ≤ cap := by
        simp only [List.length_append] at hacc
        omega
      simp [Function.iterate_add_apply, hloEval, hr1, wCandStep, List.take_of_length_le hlen1,
        List.take_of_length_le hacc])
    cs [] vs (by
      simpa [wCandTarget, hR] using
        (length_wCandTarget_le (.digits R hi lo) y n).trans (hfan ▸ hcap))
  refine ⟨sL + 1, ?_, ?_⟩
  · rw [List.length_range] at hsL
    have := hi.fanout_pos
    have := Nat.pos_of_ne_zero hR
    simp only [wireToFlat, List.length_cons, List.length_append, hfan]
    nlinarith
  · simp [wCandStep, wCandTok, h0, hR, Nat.min_eq_right hRle, hrL, wCandTarget]

open Cslib.ForMathlib.List in
private theorem wCandRuns_cond {toks : List WireTok} {cap R c : ℕ} {lo hi : WireExpr}
    (ihLo : WCandRuns toks cap lo) (ihHi : WCandRuns toks cap hi) :
    WCandRuns toks cap (.cond R c lo hi) := by
  intro pos hsub hcap y n cs vs
  obtain ⟨h0, hlo, hhi⟩ := prefix_drop_cons_append hsub
  have hlenBoth : (wCandTarget lo y n ++ (wCandTarget hi y n).map (· + c)).length ≤ cap := by
    simpa [wCandTarget] using (length_wCandTarget_le (.cond R c lo hi) y n).trans hcap
  have hlenHi := (List.sublist_append_right _ _).length_le.trans hlenBoth
  simp only [WireExpr.fanout] at hcap
  obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hlo (by omega) y n
    (.inl (pos + 1 + (wireToFlat lo).length, y, n) :: .inr (.inl (1, c)) ::
      .inr (.inr (.inr ())) :: cs) vs
  obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) hhi (by omega) y n
    (.inr (.inl (1, c)) :: .inr (.inr (.inr ())) :: cs) (wCandTarget lo y n :: vs)
  refine ⟨1 + (1 + (s2 + (s1 + 1))), ?_, ?_⟩
  · have := lo.fanout_pos
    simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout]
    nlinarith
  · simp only [Function.iterate_add_apply, Function.iterate_one, wCandStep, h0, Option.elim,
      wCandTok]
    rw [hr1, hr2]
    simp only [Nat.mul_one, List.take_of_length_le hlenHi,
      List.take_of_length_le hlenBoth, wCandTarget]

open Cslib.ForMathlib.List in
private theorem wCandRuns_comp {toks : List WireTok} {cap : ℕ} {f g : WireExpr}
    (ihF : WCandRuns toks cap f) (ihG : WCandRuns toks cap g) :
    WCandRuns toks cap (.comp f g) := by
  intro pos hsub hcap y n cs vs
  obtain ⟨h0, hf, hg⟩ := prefix_drop_cons_append hsub
  simp only [WireExpr.fanout] at hcap
  have hfCap : f.fanout ≤ cap := (Nat.le_mul_of_pos_right _ g.fanout_pos).trans hcap
  have hgCap : g.fanout ≤ cap := (Nat.le_mul_of_pos_left _ f.fanout_pos).trans hcap
  have hrange := wRangeRun_eq toks (pos + 1 + (wireToFlat f).length) g
    (getElem?_add_of_prefix_drop hg) n
  obtain ⟨s1, hs1, hr1⟩ := ihF (pos + 1) hf hfCap y (g.rangeBound n)
    (.inr (.inr (.inl (pos + 1 + (wireToFlat f).length, n))) :: cs) vs
  set zs := wCandTarget f y (g.rangeBound n)
  have hzsLen : zs.length ≤ f.fanout := length_wCandTarget_le f y (g.rangeBound n)
  obtain ⟨s2, hs2, hr2⟩ := stackRun_flatMap (wCandStep toks cap) cap zs
    (fun z => [.inl (pos + 1 + (wireToFlat f).length, z, n), .inr (.inr (.inr ()))])
    (fun z => wCandTarget g z n) (4 * (wireToFlat g).length * g.fanout + 1)
    (fun z _ cs' acc vs' hacc => by
      obtain ⟨sg, hsg, hrg⟩ := ihG (pos + 1 + (wireToFlat f).length) hg hgCap z n
        (.inr (.inr (.inr ())) :: cs') (acc :: vs')
      refine ⟨1 + sg, by omega, ?_⟩
      simp [Function.iterate_add_apply, hrg, wCandStep, List.take_of_length_le hacc])
    cs [] vs (by
      simpa [wCandTarget, zs] using
        (length_wCandTarget_le (.comp f g) y n).trans (by simpa [WireExpr.fanout]))
  refine ⟨s2 + (1 + (s1 + 1)), ?_, ?_⟩
  · have hs2' := hs2.trans (Nat.mul_le_mul_right _ hzsLen)
    simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout]
    nlinarith [f.fanout_pos, g.fanout_pos]
  · simp only [Function.iterate_add_apply, Function.iterate_one, wCandStep, h0, Option.elim,
      wCandTok, hrange]
    rw [hr1]
    simpa [wCandStep, wCandTarget, zs, List.take_of_length_le (hzsLen.trans hfCap)] using hr2

private theorem wCandRuns_all (toks : List WireTok) (cap : ℕ) : ∀ f, WCandRuns toks cap f
  | .affine a b => wCandRuns_affine toks cap a b
  | .digits _ hi lo => wCandRuns_digits (wCandRuns_all toks cap hi) (wCandRuns_all toks cap lo)
  | .cond _ _ lo hi => wCandRuns_cond (wCandRuns_all toks cap lo) (wCandRuns_all toks cap hi)
  | .comp f g => wCandRuns_comp (wCandRuns_all toks cap f) (wCandRuns_all toks cap g)
  | .table l => wCandRuns_table toks cap l

private theorem wireCandsBounded_eq_target {f : WireExpr} {cap : ℕ} (hcap : f.fanout ≤ cap)
    (y n : ℕ) : wireCandsBounded f cap y n = wCandTarget f y n :=
  headD_iterate_of_run (wCandStep (wireToFlat f) cap)
    (wCandRuns_all (wireToFlat f) cap f 0 (by simp) hcap y n [] [])
    (Nat.mul_le_mul_left _ (by omega)) rfl

/-- For a non-degenerate `f` with `f.fanout ≤ cap`, the capped candidates are `f.cands`. -/
theorem wireCandsBounded_eq {f : WireExpr} (hnd : f.Nondeg) {cap : ℕ} (hcap : f.fanout ≤ cap)
    (y n : ℕ) : wireCandsBounded f cap y n = f.cands y n :=
  (wireCandsBounded_eq_target hcap y n).trans (wCandTarget_eq_cands f hnd y n)

/-- For a non-degenerate `f` with `f.fanout ≤ cap`, the capped preimages are `f.preimages`. -/
theorem wirePreimagesBounded_eq {f : WireExpr} (hnd : f.Nondeg) {cap : ℕ} (hcap : f.fanout ≤ cap)
    (y n : ℕ) : wirePreimagesBounded f cap y n = f.preimages y n := by
  simp only [wirePreimagesBounded, WireExpr.preimages, wireCandsBounded_eq hnd hcap]

/-- Every capped preimage is a preimage, for every `f` and `cap`. -/
theorem mem_preimages_of_mem_wirePreimagesBounded {f : WireExpr} {cap y n j : ℕ}
    (h : j ∈ wirePreimagesBounded f cap y n) : j ∈ f.preimages y n := by
  simp only [wirePreimagesBounded, List.mem_dedup, List.mem_filter, decide_eq_true_eq] at h
  exact WireExpr.mem_preimages.2 h.2

/-- A wire map `cond R c lo hi` with `j % R < c` for every `j < m` never reaches `hi` below `m`.
If `lo` is non-degenerate, the map is injective below `m` and its fanout is at most `cap`, the
capped preimages below `m` are the preimages, whatever `hi` is. -/
theorem wirePreimagesBounded_cond_eq {R c m cap : ℕ} {lo hi : WireExpr}
    (hlt : ∀ j < m, j % R < c) (hlo : lo.Nondeg) (hcap : (WireExpr.cond R c lo hi).fanout ≤ cap)
    (hinj : ∀ a < m, ∀ b < m, (WireExpr.cond R c lo hi).eval a = (WireExpr.cond R c lo hi).eval b →
      a = b) (y : ℕ) :
    wirePreimagesBounded (.cond R c lo hi) cap y m = (WireExpr.cond R c lo hi).preimages y m := by
  have hmem (j : ℕ) : j ∈ wirePreimagesBounded (.cond R c lo hi) cap y m ↔
      j ∈ (WireExpr.cond R c lo hi).preimages y m := by
    refine ⟨mem_preimages_of_mem_wirePreimagesBounded, fun h => ?_⟩
    obtain ⟨hj, he⟩ := WireExpr.mem_preimages.1 h
    simp only [WireExpr.eval, hlt j hj, ↓reduceIte] at he
    simp only [wirePreimagesBounded, List.mem_dedup, List.mem_filter, decide_eq_true_eq,
      wireCandsBounded_eq_target hcap, wCandTarget, wCandTarget_eq_cands lo hlo, List.mem_append]
    exact ⟨Or.inl (lo.mem_cands hj he), hj, by simp only [WireExpr.eval, hlt j hj, ↓reduceIte, he]⟩
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_dedup _)
    (WireExpr.nodup_preimages _ y m)).2 hmem
  have hle := WireExpr.length_preimages_le_one hinj y
  rcases hl : (WireExpr.cond R c lo hi).preimages y m with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rw [hl] at hp; exact List.perm_nil.1 hp
  · rw [hl] at hp; exact hp.eq_singleton
  · simp [hl] at hle

/-- A wire map `cond R c lo hi` with `c ≤ j % R` for every `j < m` never reaches `lo` below `m`.
If `hi` is non-degenerate and the fanout of the map is at most `cap`, the capped preimages below
`m` are the preimages, whatever `lo` is. -/
theorem wirePreimagesBounded_cond_eq_of_le {R c m cap : ℕ} {lo hi : WireExpr}
    (hge : ∀ j < m, c ≤ j % R) (hhi : hi.Nondeg) (hcap : (WireExpr.cond R c lo hi).fanout ≤ cap)
    (y : ℕ) :
    wirePreimagesBounded (.cond R c lo hi) cap y m = (WireExpr.cond R c lo hi).preimages y m := by
  have hsub (l : List ℕ) : l.filter (fun j => decide (j < m ∧ (WireExpr.cond R c lo hi).eval j = y))
      ⊆ ((hi.cands y m).map (· + c)).filter
        fun j => decide (j < m ∧ (WireExpr.cond R c lo hi).eval j = y) := fun j hj => by
    obtain ⟨-, hj, he⟩ := by simpa only [List.mem_filter, decide_eq_true_eq] using hj
    have hc : ¬ j % R < c := Nat.not_lt.2 (hge j hj)
    have hcj : c ≤ j := (hge j hj).trans (Nat.mod_le j R)
    have he' : hi.eval (j - c) = y := by simpa only [WireExpr.eval, hc, ↓reduceIte] using he
    simpa only [List.mem_filter, decide_eq_true_eq] using
      ⟨List.mem_map.2 ⟨j - c, hi.mem_cands (by omega) he', by omega⟩, hj, he⟩
  simp only [wirePreimagesBounded, WireExpr.preimages, wireCandsBounded_eq_target hcap, wCandTarget,
    wCandTarget_eq_cands hi hhi, WireExpr.cands, List.filter_append,
    (hsub _).dedup_append_right]

end Cslib.Circuits.Boolean
