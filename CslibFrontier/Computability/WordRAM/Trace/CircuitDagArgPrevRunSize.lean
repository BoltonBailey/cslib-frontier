/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagArgPrevPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagCachePolyTime
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen

/-!
# Encoded size of the argument-slot machine along a run

`argPrevStep` (in `CircuitDagArgPrevRun`) is one step of the frame-stack machine that finds the
last argument slot before a cutoff of a circuit-DAG node that reads a given wire, and
`argPrevStep_polyTime` shows that the step is polynomial-time under the encoding `eArgPrevState`.
To iterate it in polynomial time, the encoded state must stay polynomial along the run. This file
bounds it on the DAGs `Dag WireExpr SubstExpr AugFamily` of the register-trace compiler, with the
input-member query `AugFamily.inputMembersBounded`.

A step pushes at most one frame. Its unary fields (fuels, node indices) are fuels of the run or
fields of a node, so they stay below a fixed bound `U` on the encoded DAG and on the node fuel and
node of the starting call. Its binary fields (wires, cutoffs, offsets, counts) are differences, sums
of two or three earlier fields, or cached counts, so each step widens them by at most two bits. The
lists of outputs stored in a frame have at most `2 * cap` entries, and the members stored in a call
on a balanced node at most `U`. So after `s` steps from a call with an empty stack, the state has at
most `s` frames, each of size polynomial in `U`, `B + 2 * s` and `cap`.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.length_eArgPrevState_iterate_le`: after `s`
  steps from a call with an empty stack, the encoded state is at most a polynomial in the bounds
  `U` and `B` of the start, `s` and the cap.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Cslib.Algorithms.Lean
open Turing.MultiTapeTM

/-! ### Width bounds on answers, frames and states -/

/-- A hit is at most `B` bits wide. -/
private def ResultBound (B : ℕ) : PrevResult → Prop
  | .hit j => j.size ≤ B
  | _ => True

private theorem ResultBound.mono {B C : ℕ} {val : PrevResult} (h : ResultBound B val)
    (le : B ≤ C) : ResultBound C val := by
  cases val with
  | hit _ => exact Nat.le_trans h le
  | miss | unknown => trivial

private theorem ResultBound.max {B : ℕ} {a b : PrevResult} (ha : ResultBound B a)
    (hb : ResultBound B b) : ResultBound B (a.max b) := by
  have pick : a.max b = a ∨ a.max b = b := by
    cases a <;> cases b <;> simp [PrevResult.max]
    omega
  rcases pick with h | h <;> rwa [h]

private theorem ResultBound.ofOption {B k : ℕ} {o : Option ℕ} (hlt : ∀ j, o = some j → j < k)
    (h : k.size ≤ B) : ResultBound B (PrevResult.ofOption o) := by
  cases o with
  | none => trivial
  | some j => exact (Nat.size_le_size (hlt j rfl).le).trans h

private theorem ResultBound.length {B : ℕ} {r : PrevResult} (hr : ResultBound B r) :
    (ePrevResult r).length ≤ B + 4 := by
  cases r <;> simp only [ResultBound] at hr <;>
    enc_len [ePrevResult_apply, ePrevResult_toSum, encUnit_apply, length_encNat_eq_size]

/-- Width bounds on a frame: unary fields at most `U`, binary fields at most `B` bits wide, and
lists of outputs of at most `2 * cap` entries. -/
private def ArgContOk (U B cap : ℕ) : ArgPrevCont → Prop
  | .shift off => off.size ≤ B
  | .appFallback fuel c w Ac => fuel ≤ U ∧ c ≤ U ∧ w.size ≤ B ∧ Ac.size ≤ B
  | .compList fuel c d w Ac lim acc os =>
    fuel ≤ U ∧ c ≤ U ∧ d ≤ U ∧ w.size ≤ B ∧ Ac.size ≤ B ∧ lim.size ≤ B ∧ ResultBound B acc ∧
      os.length ≤ 2 * cap ∧ ∀ o ∈ os, o.size ≤ B
  | .balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc os =>
    balNode ≤ U ∧ fuel ≤ U ∧ balFuel ≤ U ∧ (lo + len).size ≤ U ∧ w.size ≤ B ∧ k.size ≤ B ∧
      ts.length ≤ U ∧ (∀ t ∈ ts, t.size ≤ U) ∧ mode ≤ 2 ∧ aL.size ≤ B ∧ aR.size ≤ B ∧
      sL.size ≤ B ∧ op ≤ U ∧ ResultBound B acc ∧ os.length ≤ 2 * cap ∧ ∀ o ∈ os, o.size ≤ B
  | .balLeftFallback balNode fuel balFuel lo mid w aL ts =>
    balNode ≤ U ∧ fuel ≤ U ∧ balFuel ≤ U ∧ (lo + mid).size ≤ U ∧ w.size ≤ B ∧ aL.size ≤ B ∧
      ts.length ≤ U ∧ ∀ t ∈ ts, t.size ≤ U

private theorem ArgContOk.mono {U B₁ B₂ cap : ℕ} (hB : B₁ ≤ B₂) {k0 : ArgPrevCont}
    (h : ArgContOk U B₁ cap k0) : ArgContOk U B₂ cap k0 := by
  cases k0 <;> simp only [ArgContOk] at h ⊢ <;> grind only [→ ResultBound.mono]

/-- After `s` steps the stack has at most `s` frames, each within the widths `B + 2 * s`. -/
private structure ArgStackBound (s U B cap : ℕ) (ks : List ArgPrevCont) : Prop where
  depth : ks.length ≤ s
  frame : ∀ k ∈ ks, ArgContOk U (B + 2 * s) cap k

private theorem ArgStackBound.next {s U B cap : ℕ} {ks : List ArgPrevCont}
    (h : ArgStackBound s U B cap ks) : ArgStackBound (s + 1) U B cap ks :=
  ⟨h.depth.trans (Nat.le_succ _), fun k hk => (h.frame k hk).mono (by omega)⟩

private theorem ArgStackBound.push {s U B cap : ℕ} {ks : List ArgPrevCont} {k : ArgPrevCont}
    (h : ArgStackBound s U B cap ks) (ok : ArgContOk U (B + 2 * (s + 1)) cap k) :
    ArgStackBound (s + 1) U B cap (k :: ks) :=
  ⟨Nat.succ_le_succ h.depth, List.forall_mem_cons.mpr ⟨ok, h.next.frame⟩⟩

/-- Width bounds on a state after `s` steps: unary fields at most `U`, the budget at most `B` bits
wide, the other binary fields at most `B + 2 * s` bits wide, and the frames as in
`ArgStackBound`. -/
private def ArgStateOk (s U B cap : ℕ) : ArgPrevState → Prop
  | .call fuel rem i w k ks =>
    fuel ≤ U ∧ rem.size ≤ B ∧ i ≤ U ∧ w.size ≤ B + 2 * s ∧ k.size ≤ B + 2 * s ∧
      ArgStackBound s U B cap ks
  | .balCall balNode fuel balFuel rem lo len w k ts ks =>
    balNode ≤ U ∧ fuel ≤ U ∧ balFuel ≤ U ∧ rem.size ≤ B ∧ (lo + len).size ≤ U ∧
      w.size ≤ B + 2 * s ∧ k.size ≤ B + 2 * s ∧ ts.length ≤ U ∧ (∀ t ∈ ts, t.size ≤ U) ∧
      ArgStackBound s U B cap ks
  | .ret val rem ks => ResultBound (B + 2 * s) val ∧ rem.size ≤ B ∧ ArgStackBound s U B cap ks

/-! ### Return steps -/

section Ret

variable {s U B cap rem : ℕ} {ks : List ArgPrevCont}

private theorem ArgStateOk.ret_shift {v : PrevResult} {off : ℕ} (hv : ResultBound (B + 2 * s) v)
    (hoff : off.size ≤ B + 2 * s + 1) (hrem : rem.size ≤ B)
    (hks : ArgStackBound (s + 1) U B cap ks) :
    ArgStateOk (s + 1) U B cap (.ret (v.shift off) rem ks) := by
  refine ⟨?_, hrem, hks⟩
  cases v with
  | hit j =>
    refine (Nat.size_add_le_max off j).trans ?_
    exact Nat.succ_le_succ (max_le hoff (Nat.le_succ_of_le hv))
  | miss | unknown => trivial

private theorem ArgStateOk.resume {v : PrevResult} {off : ℕ} {retry : ArgPrevState}
    (hv : ResultBound (B + 2 * s) v) (hoff : off.size ≤ B + 2 * s + 1) (hrem : rem.size ≤ B)
    (hks : ArgStackBound (s + 1) U B cap ks) (hretry : ArgStateOk (s + 1) U B cap retry) :
    ArgStateOk (s + 1) U B cap (.resume v off rem ks retry) := by
  cases v with
  | hit _ => exact ArgStateOk.ret_shift hv hoff hrem hks
  | unknown => exact ⟨trivial, hrem, hks⟩
  | miss => exact hretry

-- After the outputs of a balanced frame are exhausted, a miss searches a half of the interval.
private theorem ArgStateOk.balHalves {balNode fuel balFuel lo len w k mode aL aR sL : ℕ}
    {ts : List ℕ} (hbn : balNode ≤ U) (hf : fuel ≤ U) (hbf : balFuel ≤ U)
    (hlo : (lo + len).size ≤ U) (hw : w.size ≤ B + 2 * (s + 1)) (hk : k.size ≤ B + 2 * (s + 1))
    (hts : ts.length ≤ U) (hts' : ∀ t ∈ ts, t.size ≤ U) (haL : aL.size ≤ B + 2 * (s + 1))
    (haR : aR.size ≤ B + 2 * (s + 1)) (hrem : rem.size ≤ B) (rest : ArgStackBound s U B cap ks) :
    ArgStateOk (s + 1) U B cap
      (if mode = 0 then
        if k ≤ aL then .ret .miss rem ks
        else .balCall balNode fuel balFuel rem (lo + len / 2) (len - len / 2) (w - sL)
          (min aR (k - aL)) ts (.shift aL :: ks)
      else if mode = 1 then .balCall balNode fuel balFuel rem lo (len / 2) w (min k aL) ts ks
      else if k ≤ aL then .balCall balNode fuel balFuel rem lo (len / 2) w k ts ks
      else .balCall balNode fuel balFuel rem (lo + len / 2) (len - len / 2) w (min aR (k - aL))
        ts (.balLeftFallback balNode fuel balFuel lo (len / 2) w aL ts :: ks)) := by
  have hL : (lo + len / 2).size ≤ U :=
    (Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self _ _) _)).trans hlo
  have hR : (lo + len / 2 + (len - len / 2)).size ≤ U := by
    rwa [Nat.add_assoc, Nat.add_sub_of_le (Nat.div_le_self _ _)]
  have left {lim : ℕ} (hl : lim ≤ k) : ArgStateOk (s + 1) U B cap
      (.balCall balNode fuel balFuel rem lo (len / 2) w lim ts ks) :=
    ⟨hbn, hf, hbf, hrem, hL, hw, (Nat.size_le_size hl).trans hk, hts, hts', rest.next⟩
  have right {u : ℕ} {frame : ArgPrevCont} (hu : u ≤ w)
      (hfr : ArgContOk U (B + 2 * (s + 1)) cap frame) : ArgStateOk (s + 1) U B cap
        (.balCall balNode fuel balFuel rem (lo + len / 2) (len - len / 2) u (min aR (k - aL)) ts
          (frame :: ks)) :=
    ⟨hbn, hf, hbf, hrem, hR, (Nat.size_le_size hu).trans hw,
      (Nat.size_le_size (min_le_left _ _)).trans haR, hts, hts', rest.push hfr⟩
  split_ifs
  · exact ⟨trivial, hrem, rest.next⟩
  · exact right (Nat.sub_le _ _) haL
  · exact left (min_le_left _ _)
  · exact left le_rfl
  · exact right le_rfl ⟨hbn, hf, hbf, hL, hw, haL, hts, hts'⟩

private theorem ArgStateOk.retStep {val : PrevResult} {k0 : ArgPrevCont}
    (hval : ResultBound (B + 2 * s) val) (hrem : rem.size ≤ B)
    (hk0 : ArgContOk U (B + 2 * s) cap k0) (rest : ArgStackBound s U B cap ks) :
    ArgStateOk (s + 1) U B cap (argPrevRetStep val rem k0 ks) := by
  have grow : B + 2 * s ≤ B + 2 * (s + 1) := by omega
  cases k0 with
  | shift off => exact ArgStateOk.ret_shift hval (Nat.le_succ_of_le hk0) hrem rest.next
  | appFallback fuel c w Ac =>
    obtain ⟨hf, hc, hw, hAc⟩ := hk0
    exact ArgStateOk.resume hval (Nat.le_succ_of_le hAc) hrem rest.next
      ⟨hf, hrem, hc, hw.trans grow, hAc.trans grow, rest.next⟩
  | compList fuel c d w Ac lim acc os =>
    obtain ⟨hf, hc, hd, hw, hAc, hlim, hacc, hosLen, hos⟩ := hk0
    have hacc' := hacc.max hval
    cases os with
    | cons o' os' =>
      refine ⟨hf, hrem, hd, (hos o' List.mem_cons_self).trans grow, hlim.trans grow,
        rest.push ⟨hf, hc, hd, hw.trans grow, hAc.trans grow, hlim.trans grow, hacc'.mono grow,
          (Nat.le_succ _).trans hosLen, fun o ho => (hos o (List.mem_cons_of_mem _ ho)).trans grow⟩⟩
    | nil =>
      exact ArgStateOk.resume hacc' (Nat.le_succ_of_le hAc) hrem rest.next
        ⟨hf, hrem, hc, hw.trans grow, hAc.trans grow, rest.next⟩
  | balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc os =>
    obtain ⟨hbn, hf, hbf, hlo, hw, hk, hts, hts', hmode, haL, haR, hsL, hop, hacc, hosLen, hos⟩ :=
      hk0
    have hacc' := hacc.max hval
    cases os with
    | cons o' os' =>
      exact ⟨hf, hrem, hop, (hos o' List.mem_cons_self).trans grow,
        (Nat.size_le_size (Nat.sub_le k _)).trans (hk.trans grow), rest.push ⟨hbn, hf, hbf, hlo,
          hw.trans grow, hk.trans grow, hts, hts', hmode, haL.trans grow, haR.trans grow,
          hsL.trans grow, hop, hacc'.mono grow, (Nat.le_succ _).trans hosLen,
          fun o ho => (hos o (List.mem_cons_of_mem _ ho)).trans grow⟩⟩
    | nil =>
      exact ArgStateOk.resume hacc' ((Nat.size_add_le_max aL aR).trans
        (Nat.succ_le_succ (max_le haL haR))) hrem rest.next
        (ArgStateOk.balHalves hbn hf hbf hlo (hw.trans grow) (hk.trans grow) hts hts'
          (haL.trans grow) (haR.trans grow) hrem rest)
  | balLeftFallback balNode fuel balFuel lo mid w aL ts =>
    obtain ⟨hbn, hf, hbf, hlo, hw, haL, hts, hts'⟩ := hk0
    exact ArgStateOk.resume hval (Nat.le_succ_of_le haL) hrem rest.next
      ⟨hbn, hf, hbf, hrem, hlo, hw.trans grow, haL.trans grow, hts, hts', rest.next⟩

end Ret

/-! ### Call steps -/

-- A hit of a slot search below `min len (k - off)`, shifted by `off`, lies below `k`.
private theorem lt_of_map_listPrevIdx? {l : List ℕ} {P : ℕ → Bool} {off len k v : ℕ}
    (h : (listPrevIdx? l P (min len (k - off))).map (off + ·) = some v) : v < k := by
  obtain ⟨j, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  have := (listPrevIdx?_eq_some_iff.mp hit).1.trans_le (Nat.min_le_right _ _)
  omega

section Call

variable {par : ArgPrevPar AugFamily} {s U B rem : ℕ} {ks : List ArgPrevCont}

private theorem length_inputMembersBounded_le (fam : AugFamily) (n m w : ℕ) :
    (fam.inputMembersBounded n m w).length ≤ (eAugFamily fam).length + 2 := by
  cases fam with
  | broadcastSources count k width =>
    have : width ≤ (eAugFamily (.broadcastSources count k width)).length := by
      enc_len [eAugFamily_apply, eAugFamily_toSum]
    simp only [AugFamily.inputMembersBounded]
    split_ifs <;> simp only [List.length_map, List.length_range, List.length_nil,
      List.length_cons] <;> omega
  | broadcastLinks | adjacentRow =>
    simp only [AugFamily.inputMembersBounded]
    split_ifs <;> simp

-- A balanced node of `par.dag` encodes its operator, unit, member count and family with two more
-- bits.
private theorem balanced_le_length_encList {i n op unit m : ℕ} {fam : AugFamily}
    (hx : par.dag.nodes[i]? = some (.balanced n op unit m fam)) :
    op + unit + m.size + (eAugFamily fam).length + 2 ≤
      (encList eAugNode par.dag.nodes).length :=
  (show _ ≤ (eAugNode (.balanced n op unit m fam)).length by
    enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
      eAugNodeData_toSum, length_encNat_eq_size]).trans
    (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hx))

-- A call on a node within `U`, with a wire and a cutoff at most those of the caller.
private theorem ArgStateOk.child {f r j u lim w k : ℕ} (hf : f + 1 ≤ U) (hr : r.size ≤ B)
    (hj : j ≤ U) (hu : u ≤ w) (hl : lim ≤ k) (hw : w.size ≤ B + 2 * s) (hk : k.size ≤ B + 2 * s)
    (stack : ArgStackBound s U B par.cap ks) :
    ArgStateOk (s + 1) U B par.cap (.call f r j u lim ks) :=
  ⟨by omega, hr, hj, (Nat.size_le_size hu).trans (by omega), (Nat.size_le_size hl).trans (by omega),
    stack.next⟩

-- A call on a balanced node with members calls its interval of all members, with the members
-- that may read an input wire.
private theorem ArgStateOk.callStep_balanced {f r i w k n op unit m : ℕ} {fam : AugFamily}
    (hx : par.dag.nodes[i]? = some (.balanced n op unit m fam))
    (hN : op + unit + m.size + (eAugFamily fam).length + 2 ≤ U) (hf : f + 1 ≤ U) (hr : r.size ≤ B)
    (hi : i ≤ U) (hw : w.size ≤ B + 2 * s) (hk : k.size ≤ B + 2 * s)
    (stack : ArgStackBound s U B par.cap ks) :
    ArgStateOk (s + 1) U B par.cap
      (argPrevCallStep AugFamily.inputMembersBounded par f r i w k ks) := by
  simp only [argPrevCallStep, hx]
  split_ifs
  · exact ⟨trivial, hr, stack.next⟩
  · exact ⟨by omega, hr, by omega, by omega, by omega, stack.next⟩
  all_goals refine ⟨hi, by omega, (dagBalFuel_le_size_add_two m).trans (by omega), hr,
    by rw [Nat.zero_add]; omega, by omega, by omega, ?_, fun t ht => ?_, stack.next⟩
  · exact (List.length_filter_le _ _).trans
      ((length_inputMembersBounded_le fam n m w).trans (by omega))
  · exact (Nat.size_le_size (of_decide_eq_true (List.mem_filter.mp ht).2).le).trans (by omega)
  · simp
  · simp at ht

variable (hB : U + (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length +
    (dagWireCap par.dag par.cache).size + 11 ≤ B)
include hB

-- A call on a composition searches the later part at the outputs of the earlier part that carry
-- the wire, which lie below the wire cap, or runs the predicate search, whose hits lie below the
-- cutoff.
private theorem ArgStateOk.callStep_comp {f r i w k n d c : ℕ}
    (hx : par.dag.nodes[i]? = some (.comp n d c)) (hN : n.size + d + c ≤ U) (hf : f + 1 ≤ U)
    (hr : r.size ≤ B) (hw₀ : w.size ≤ B + 2 * s) (hk₀ : k.size ≤ B + 2 * s)
    (stack : ArgStackBound s U B par.cap ks) :
    ArgStateOk (s + 1) U B par.cap
      (argPrevCallStep AugFamily.inputMembersBounded par f r i w k ks) := by
  have hw : w.size ≤ B + 2 * (s + 1) := by omega
  have hAk {lim : ℕ} (hl : lim ≤ k) : lim.size ≤ B + 2 * (s + 1) :=
    (Nat.size_le_size hl).trans (by omega)
  have hOut := dagWireCap_outputCount_lt (D := par.dag) (K := par.cache) (j := c)
  have hwc : (dagWireCap par.dag par.cache).size ≤ B := by omega
  simp only [argPrevCallStep, hx]
  split_ifs with hk0 hw' hkA hkA'
  · exact ⟨trivial, hr, stack.next⟩
  · exact ⟨trivial, hr, stack.next⟩
  · have := Nat.size_le_size hOut.le
    have := Nat.size_add_le_max (par.cache.outputCount c) (w - (n + par.cache.size c))
    have := Nat.size_le_size (Nat.sub_le w (n + par.cache.size c))
    exact ⟨by omega, hr, by omega, by omega, hAk (Nat.sub_le _ _),
      stack.push (hAk (Nat.le_of_not_ge hkA))⟩
  · exact ArgStateOk.child hf hr (by omega) le_rfl le_rfl hw₀ hk₀ stack
  have hAc := Nat.le_of_not_ge hkA'
  rcases outPreimagesBounded AugFamily.inputMembersBounded par.dag par.cache par.allGates
    par.outSteps par.cap par.preSteps f c w with _ | _ | _ | ⟨o0, os'⟩
  · exact ⟨trivial, hr, stack.next⟩
  · dsimp only
    cases hpd : argPrevPredBounded 4 par.dag par.cache par.allGates par.outSteps
        par.dag.nodes.length f d [.out c none] w (par.dag.outSupportDesc par.cache f c w).1
        (par.dag.outSupportDesc par.cache f c w).2 (k - par.cache.arity c) with
    | hit j =>
      have := argPrevPredBounded_hit_lt hpd
      exact ⟨hAk (show par.cache.arity c + j ≤ k by omega), hr, stack.next⟩
    | unknown => exact ⟨trivial, hr, stack.next⟩
    | miss => exact ArgStateOk.child hf hr (by omega) le_rfl hAc hw₀ hk₀ stack
  · exact ArgStateOk.child hf hr (by omega) le_rfl hAc hw₀ hk₀ stack
  · dsimp only
    split_ifs with hg
    · -- Every listed output is at most the wire cap `preWireCap ≤ (f + 1) * dagWireCap + w`.
      have hcap : preWireCap par.dag par.cache f w ≤
          (f + 1) * dagWireCap par.dag par.cache + w := by
        have := outputCount_le_foldl_max par.cache 0
        unfold preWireCap
        have : par.cache.outputs.foldl max 0 < dagWireCap par.dag par.cache := by
          unfold dagWireCap; omega
        nlinarith
      have := Nat.size_mul_le (f + 1) (dagWireCap par.dag par.cache)
      have := Nat.size_add_le_max ((f + 1) * dagWireCap par.dag par.cache) w
      have := Nat.size_le_self (f + 1)
      have hall : ∀ o ∈ o0 :: os', o.size ≤ B + 2 * (s + 1) := fun o ho => by
        have := Nat.size_le_size ((of_decide_eq_true (List.all_eq_true.1 hg.2 o ho)).trans hcap)
        omega
      exact ⟨by omega, hr, by omega, hall o0 List.mem_cons_self, hAk (Nat.sub_le _ _),
        stack.push ⟨by omega, by omega, by omega, hw, hAk hAc, hAk (Nat.sub_le _ _), trivial,
          by simp at hg; omega, fun o ho => hall o (List.mem_cons_of_mem _ ho)⟩⟩
    · exact ⟨trivial, hr, stack.next⟩

-- A call step reads the node: the answers lie below the cutoff, the children and the interval
-- fuel are fields of the node, and each new wire is a difference, a remainder or a sum of a node
-- field and a difference.
private theorem ArgStateOk.callStep (hU : (encList eAugNode par.dag.nodes).length ≤ U)
    {f r i w k : ℕ} (hf : f + 1 ≤ U) (hr : r.size ≤ B) (hi : i ≤ U) (hw₀ : w.size ≤ B + 2 * s)
    (hk₀ : k.size ≤ B + 2 * s) (stack : ArgStackBound s U B par.cap ks) :
    ArgStateOk (s + 1) U B par.cap
      (argPrevCallStep AugFamily.inputMembersBounded par f r i w k ks) := by
  have hw : w.size ≤ B + 2 * (s + 1) := by omega
  have hk : k.size ≤ B + 2 * (s + 1) := by omega
  have hAk {lim : ℕ} (hl : lim ≤ k) : lim.size ≤ B + 2 * (s + 1) := (Nat.size_le_size hl).trans hk
  have ret {v : PrevResult} (hv : ResultBound (B + 2 * (s + 1)) v) :
      ArgStateOk (s + 1) U B par.cap (.ret v r ks) := ⟨hv, hr, stack.next⟩
  -- A shifted call is made only when its offset is below the cutoff.
  have shifted {j u lim off : ℕ} (hj : j ≤ U) (hu : u.size ≤ B + 2 * (s + 1))
      (hl : lim ≤ k - off) (hoff : ¬k ≤ off) :
      ArgStateOk (s + 1) U B par.cap (.call f r j u lim (.shift off :: ks)) :=
    ⟨by omega, hr, hj, hu, hAk (hl.trans (Nat.sub_le _ _)),
      stack.push (hAk (Nat.le_of_not_ge hoff))⟩
  rcases hx : par.dag.nodes[i]? with _ | node
  · simp only [argPrevCallStep, hx]
    split_ifs <;> exact ret trivial
  have hN := (payload_le_length_eAugNode _).trans
    (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hx))
  cases node with dsimp only at hN
  | comp => exact ArgStateOk.callStep_comp hB hx (by omega) hf hr hw₀ hk₀ stack
  | balanced =>
    exact ArgStateOk.callStep_balanced hx ((balanced_le_length_encList hx).trans hU) hf hr hi hw₀
      hk₀ stack
  | _ => ?_
  all_goals simp only [argPrevCallStep, hx]
  all_goals try (split_ifs <;> exact ret trivial)
  case leaf | gen | propagate =>
    split_ifs
    · exact ret trivial
    · try rw [← listPrevIdx?_argWires_dagPropagateCode]
      exact ret (ResultBound.ofOption (fun j h => (listPrevIdx?_eq_some_iff.mp h).1) hk)
  case append n c d =>
    split_ifs <;> try exact ret trivial
    · exact ArgStateOk.child hf hr (by omega) le_rfl (min_le_left _ _) hw₀ hk₀ stack
    · exact shifted (by omega) ((Nat.size_le_size (Nat.sub_le _ _)).trans hw) le_rfl ‹_›
    · exact ArgStateOk.child hf hr (by omega) le_rfl le_rfl hw₀ hk₀ stack
    · exact ⟨by omega, hr, by omega, hw, hAk (Nat.sub_le _ _),
        stack.push ⟨by omega, by omega, hw, hAk (Nat.le_of_not_ge ‹¬k ≤ par.cache.arity c›)⟩⟩
  case parallel n p a b =>
    split_ifs <;> try exact ret trivial
    · exact ArgStateOk.child hf hr (by omega) le_rfl (min_le_left _ _) hw₀ hk₀ stack
    · exact shifted (by omega) ((Nat.size_le_size (Nat.sub_le _ _)).trans hw) le_rfl ‹_›
    · exact ArgStateOk.child hf hr (by omega) (Nat.sub_le _ _) (min_le_left _ _) hw₀ hk₀ stack
    · exact shifted (by omega) ((Nat.size_le_size (by omega)).trans hw) le_rfl ‹_›
  case replicate n m c =>
    split_ifs <;> try exact ret trivial
    · exact shifted (by omega) ((Nat.size_le_size (Nat.mod_le w n)).trans hw) (min_le_right _ _)
        ‹_›
    · have := Nat.size_add_le_max n ((w - m * n) % par.cache.size c)
      have := (Nat.size_le_size (Nat.mod_le (w - m * n) (par.cache.size c))).trans
        ((Nat.size_le_size (Nat.sub_le w (m * n))).trans hw₀)
      exact shifted (by omega) (by omega) (min_le_right _ _)
        (not_or.mp ‹¬(_ ≤ _ ∨ k ≤ _)›).2
  case pi n m fam =>
    split_ifs <;> try exact ret trivial
    · exact ret (ResultBound.ofOption (fun _ h => lt_of_map_listPrevIdx? h) hk)
    · refine ret (ResultBound.ofOption (fun v h => ?_) hk)
      obtain ⟨t, _, i, hi, hvi⟩ := exists_mem_foldr_max_map_iff.mp ⟨v, h, le_rfl⟩
      split at hi
      · cases hi
      · exact hvi.trans_lt (lt_of_map_listPrevIdx? hi)

end Call

/-! ### Call steps on an interval of a balanced node -/

section Bal

variable {par : ArgPrevPar AugFamily} {s U B : ℕ} {ks : List ArgPrevCont}

-- The counts of an interval of members of a balanced node of `par.dag` are bounded by the end of
-- the interval and the encodings of the nodes and of the cache.
private theorem size_dagBal_le {op : ℕ} {fam : AugFamily}
    (hN : (eAugFamily fam).length ≤ (encList eAugNode par.dag.nodes).length) (lo len : ℕ) :
    (dagBalSize (par.cache.size op) fam lo len).size ≤ (lo + len).size +
      (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length + 11 ∧
    (dagBalOutputs (par.cache.outputCount op) fam lo len).size ≤ (eDagCache par.cache).length + 2 ∧
    (dagBalArity (par.cache.arity op) fam lo len).size ≤ (lo + len).size +
      (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length + 11 := by
  refine ⟨?_, ?_, ?_⟩
  · have := size_dagBalSize_le (par.cache.size op) fam lo len
    have := size_dagCache_size_le par.cache op
    omega
  · unfold dagBalOutputs
    split_ifs with h1
    · subst h1
      rw [DagCodeFamilySums.memberOutputSum_eq, DagCodeFamilySums.memberOutputSum_eq,
        dagPrefix_succ, Nat.add_sub_cancel_left]
      have := (AugFamily.size_memberCode_le fam lo).2.1
      exact this.trans (by omega)
    · exact (size_dagCache_outputCount_le par.cache op).trans (by omega)
  · have := size_dagBalArity_le (par.cache.arity op) fam lo len
    have := size_dagCache_arity_le par.cache op
    omega

-- The search of the operator of a balanced node at the outputs `os` pushes a frame that keeps
-- them and the counts of the halves.
private theorem ArgStateOk.balSearch {balNode fuel bf r lo len w k mode aL aR sL op : ℕ}
    {ts os : List ℕ} (hbn : balNode ≤ U) (hf : fuel ≤ U) (hbf : bf ≤ U) (hr : r.size ≤ B)
    (hlo : (lo + len).size ≤ U) (hw : w.size ≤ B + 2 * (s + 1)) (hk : k.size ≤ B + 2 * (s + 1))
    (hts : ts.length ≤ U) (hts' : ∀ t ∈ ts, t.size ≤ U) (hmode : mode ≤ 2)
    (haL : aL.size ≤ B + 2 * (s + 1)) (haR : aR.size ≤ B + 2 * (s + 1))
    (hsL : sL.size ≤ B + 2 * (s + 1)) (hop : op ≤ U) (hosLen : os.length ≤ 2 * par.cap)
    (hos : ∀ o ∈ os, o.size ≤ B + 2 * (s + 1)) (stack : ArgStackBound s U B par.cap ks) :
    ArgStateOk (s + 1) U B par.cap
      (match if k ≤ aL + aR then [] else os with
      | [] =>
        .ret .miss r (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss [] :: ks)
      | o0 :: os' => .call fuel r op o0 (k - (aL + aR))
          (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss os' :: ks)) := by
  have frame {tail : List ℕ} (ht : tail.Sublist os) : ArgContOk U (B + 2 * (s + 1)) par.cap
      (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss tail) :=
    ⟨hbn, hf, hbf, hlo, hw, hk, hts, hts', hmode, haL, haR, hsL, hop, trivial,
      ht.length_le.trans hosLen, fun o ho => hos o (ht.subset ho)⟩
  split_ifs
  · exact ⟨trivial, hr, stack.push (frame (List.nil_sublist _))⟩
  · rcases os with _ | ⟨o, os'⟩
    · exact ⟨trivial, hr, stack.push (frame (List.nil_sublist _))⟩
    · exact ⟨hf, hr, hop, hos o List.mem_cons_self, (Nat.size_le_size (Nat.sub_le _ _)).trans hk,
        stack.push (frame (List.sublist_cons_self o os'))⟩

variable (hB : U + (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length +
    (dagWireCap par.dag par.cache).size + 11 ≤ B)
include hB

-- A call on an interval of at least two members searches the operator at the outputs of the
-- halves that carry the wire, at most `par.cap` of each, and pushes a frame that keeps the counts
-- of the halves.
private theorem ArgStateOk.balStep_halves {balNode fuel bf r lo len w k n op unit m : ℕ}
    {fam : AugFamily} {ts : List ℕ} (hk0 : ¬k = 0)
    (hx : par.dag.nodes[balNode]? = some (.balanced n op unit m fam)) (hlen : ¬len ≤ 1)
    (hN : op + unit + m.size + (eAugFamily fam).length + 2 ≤
      (encList eAugNode par.dag.nodes).length)
    (hU : (encList eAugNode par.dag.nodes).length ≤ U) (hbn : balNode ≤ U) (hf : fuel ≤ U)
    (hbf : bf ≤ U) (hr : r.size ≤ B) (hlo : (lo + len).size ≤ U) (hw₀ : w.size ≤ B + 2 * s)
    (hk : k.size ≤ B + 2 * (s + 1)) (hts : ts.length ≤ U) (hts' : ∀ t ∈ ts, t.size ≤ U)
    (stack : ArgStackBound s U B par.cap ks) :
    ArgStateOk (s + 1) U B par.cap (argPrevBalStep par balNode fuel bf r lo len w k ts ks) := by
  simp (config := { zeta := false }) only [argPrevBalStep, hk0, hx, hlen, ↓reduceIte]
  extract_lets mid lenR sL sR oL oR aL aR outs search
  have hw : w.size ≤ B + 2 * (s + 1) := by omega
  have hop : op ≤ U := by omega
  have half (base length : ℕ) (hle : base + length ≤ lo + len) :
      (dagBalSize (par.cache.size op) fam base length).size ≤ B + 2 * s ∧
      (dagBalOutputs (par.cache.outputCount op) fam base length).size ≤ B + 2 * s ∧
      (dagBalArity (par.cache.arity op) fam base length).size ≤ B + 2 * s := by
    have := (Nat.size_le_size hle).trans hlo
    have := size_dagBal_le (par := par) (op := op) (fam := fam) (by omega) base length
    omega
  obtain ⟨hsL, hoL, haL⟩ : sL.size ≤ B + 2 * s ∧ oL.size ≤ B + 2 * s ∧ aL.size ≤ B + 2 * s :=
    half lo mid (by omega)
  obtain ⟨-, hoR, haR⟩ : sR.size ≤ B + 2 * s ∧ oR.size ≤ B + 2 * s ∧ aR.size ≤ B + 2 * s :=
    half (lo + mid) lenR (by omega)
  have sum {x y : ℕ} (hx : x.size ≤ B + 2 * s) (hy : y.size ≤ B + 2 * s) :
      (x + y).size ≤ B + 2 * (s + 1) :=
    (Nat.size_add_le_max x y).trans (by omega)
  -- The outputs listed in a half lie below the cap, shifted by `oL` in the right half.
  have below {lo' len' target oLen o : ℕ} (ho : o ∈ outs lo' len' target oLen) : o < oLen :=
    (List.mem_range.mp (List.mem_filter.mp ho).1).trans_le (Nat.min_le_right _ _)
  have right (len' target : ℕ) :
      ∀ o ∈ (outs (lo + mid) len' target oR).map (oL + ·), o.size ≤ B + 2 * (s + 1) := by
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact sum hoL ((Nat.size_le_size (below ho').le).trans hoR)
  have hlen (lo' len' target oLen : ℕ) : (outs lo' len' target oLen).length ≤ par.cap :=
    balOutPreList_length_le ..
  have left := hlen lo mid w oL
  have leftSz : ∀ o ∈ outs lo mid w oL, o.size ≤ B + 2 * (s + 1) := fun o ho =>
    (Nat.size_le_size (below ho).le).trans (by omega)
  have dispatch (mode : ℕ) (os : List ℕ) (hmode : mode ≤ 2) (hosLen : os.length ≤ 2 * par.cap)
      (hos : ∀ o ∈ os, o.size ≤ B + 2 * (s + 1)) :
      ArgStateOk (s + 1) U B par.cap (search mode os) :=
    ArgStateOk.balSearch hbn hf hbf hr hlo hw hk hts hts' hmode (by omega) (by omega) (by omega)
      hop hosLen hos stack
  split_ifs
  · exact ⟨trivial, hr, stack.next⟩
  · have := Nat.size_add_le_max (oL + oR) (w - (n + sL + sR))
    have := Nat.size_add_le_max oL oR
    have := Nat.size_le_size (Nat.sub_le w (n + sL + sR))
    exact ⟨hf, hr, hop, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hk,
      stack.push (sum haL haR)⟩
  · have := hlen (lo + mid) lenR (w - sL) oR
    exact dispatch 0 _ (by omega) (by simp only [List.length_map]; omega) (right _ _)
  · exact ⟨trivial, hr, stack.next⟩
  · exact dispatch 1 _ (by omega) (by omega) leftSz
  · exact ⟨trivial, hr, stack.next⟩
  · exact ⟨trivial, hr, stack.next⟩
  · refine dispatch 2 _ (by omega) ?_ (List.forall_mem_append.mpr ⟨leftSz, right _ _⟩)
    have := hlen (lo + mid) lenR w oR
    simp only [List.length_append, List.length_map]
    omega
  · exact ⟨trivial, hr, stack.next⟩

private theorem ArgStateOk.balStep (hU : (encList eAugNode par.dag.nodes).length ≤ U)
    {balNode fuel bf r lo len w k : ℕ} {ts : List ℕ} (hbn : balNode ≤ U) (hf : fuel ≤ U)
    (hbf : bf + 1 ≤ U) (hr : r.size ≤ B) (hlo : (lo + len).size ≤ U) (hw₀ : w.size ≤ B + 2 * s)
    (hk₀ : k.size ≤ B + 2 * s) (hts : ts.length ≤ U) (hts' : ∀ t ∈ ts, t.size ≤ U)
    (stack : ArgStackBound s U B par.cap ks) :
    ArgStateOk (s + 1) U B par.cap (argPrevBalStep par balNode fuel bf r lo len w k ts ks) := by
  have hk : k.size ≤ B + 2 * (s + 1) := by omega
  by_cases hk0 : k = 0
  · simp only [argPrevBalStep, hk0, ↓reduceIte]
    exact ⟨trivial, hr, stack.next⟩
  rcases hx : par.dag.nodes[balNode]? with _ | node
  · simp only [argPrevBalStep, hk0, hx, ↓reduceIte]
    exact ⟨trivial, hr, stack.next⟩
  cases node
  case balanced n op unit m fam =>
    by_cases hlen : len ≤ 1
    · simp only [argPrevBalStep, hk0, hx, hlen, ↓reduceIte]
      exact ⟨ResultBound.ofOption (fun j h => (listPrevIdx?_eq_some_iff.mp h).1) hk, hr,
        stack.next⟩
    exact ArgStateOk.balStep_halves hB hk0 hx hlen (balanced_le_length_encList hx) hU hbn hf
      (by omega) hr hlo hw₀ hk hts hts' stack
  all_goals simp only [argPrevBalStep, hk0, hx, ↓reduceIte]
  all_goals exact ⟨trivial, hr, stack.next⟩

end Bal

/-! ### Steps and sizes -/

section Step

variable {par : ArgPrevPar AugFamily} {s U B : ℕ}

private theorem ArgStateOk.step (hU : (encList eAugNode par.dag.nodes).length ≤ U)
    (hB : U + (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length +
      (dagWireCap par.dag par.cache).size + 11 ≤ B) {st : ArgPrevState}
    (hok : ArgStateOk s U B par.cap st) :
    ArgStateOk (s + 1) U B par.cap (argPrevStep AugFamily.inputMembersBounded par st) := by
  have hpred {r : ℕ} (h : (r + 1).size ≤ B) : r.size ≤ B :=
    (Nat.size_le_size (Nat.le_succ r)).trans h
  cases st with
  | call f r i w k ks =>
    obtain ⟨hf, hr, hi, hw, hk, stack⟩ := hok
    rcases f with _ | f <;> rcases r with _ | r
    all_goals try exact ⟨trivial, hr, stack.next⟩
    exact ArgStateOk.callStep hB hU hf (hpred hr) hi hw hk stack
  | balCall balNode fuel bf r lo len w k ts ks =>
    obtain ⟨hbn, hf, hbf, hr, hlo, hw, hk, hts, hts', stack⟩ := hok
    rcases bf with _ | bf <;> rcases r with _ | r
    all_goals try exact ⟨trivial, hr, stack.next⟩
    exact ArgStateOk.balStep hB hU hbn hf hbf (hpred hr) hlo hw hk hts hts' stack
  | ret val rem ks =>
    obtain ⟨hval, hrem, stack⟩ := hok
    rcases ks with _ | ⟨k0, ks⟩
    · exact ⟨hval.mono (by omega), hrem, stack.next⟩
    obtain ⟨hk0, htail⟩ := List.forall_mem_cons.mp stack.frame
    exact ArgStateOk.retStep hval hrem hk0 ⟨(Nat.le_succ _).trans stack.depth, htail⟩

-- A list of at most `n` entries, each at most `b` bits wide, encodes in `n * (2 * b + 1)` bits.
private theorem length_encList_encNat_le {l : List ℕ} {n b : ℕ} (hl : l.length ≤ n)
    (h : ∀ x ∈ l, x.size ≤ b) : (encList encNat l).length ≤ n * (2 * b + 1) :=
  length_encList_le_mul encNat hl fun x hx => (length_encNat_eq_size x).trans_le (h x hx)

private theorem size_le_of_add_size_le {lo len U : ℕ} (h : (lo + len).size ≤ U) :
    lo.size ≤ U ∧ len.size ≤ U :=
  ⟨(Nat.size_le_size (Nat.le_add_right lo len)).trans h,
    (Nat.size_le_size (Nat.le_add_left len lo)).trans h⟩

-- Unary fields count twice their value, binary fields twice their width, and lists their entries.
private theorem length_eArgPrevCont_le {U B cap : ℕ} {k0 : ArgPrevCont}
    (h : ArgContOk U B cap k0) : (eArgPrevCont k0).length ≤
      12 * U + 12 * B + 2 * (U * (2 * U + 1)) + 2 * cap * (2 * B + 1) + 30 := by
  cases k0 <;> dsimp only [ArgContOk] at h
  case' compList =>
    obtain ⟨_, _, _, _, _, _, hacc, hol, hos⟩ := h
    have := hacc.length
    have := length_encList_encNat_le hol hos
  case' balOpList _ _ _ _ _ _ _ _ mode _ _ _ _ _ _ =>
    obtain ⟨_, _, _, hlo, _, _, htl, hts, hmode, _, _, _, _, hacc, hol, hos⟩ := h
    have := size_le_of_add_size_le hlo
    have := length_encList_encNat_le htl hts
    have := length_encList_encNat_le hol hos
    have := hacc.length
    have : mode.size ≤ 2 := (Nat.size_le_size hmode).trans (by decide)
  case' balLeftFallback =>
    obtain ⟨_, _, _, hlo, _, _, htl, hts⟩ := h
    have := size_le_of_add_size_le hlo
    have := length_encList_encNat_le htl hts
  all_goals enc_len [eArgPrevCont_apply, eArgPrevCont_toSum, length_encNat_eq_size]

private theorem length_eArgPrevState_le {s U B cap : ℕ} {st : ArgPrevState}
    (hok : ArgStateOk s U B cap st) : (eArgPrevState st).length ≤
      10 * U + 6 * B + 8 * s + 2 * (U * (2 * U + 1)) + s * (24 * U + 24 * (B + 2 * s) +
        4 * (U * (2 * U + 1)) + 4 * cap * (2 * (B + 2 * s) + 1) + 61) + 12 := by
  have hks {ks : List ArgPrevCont} (h : ArgStackBound s U B cap ks) :
      (encList eArgPrevCont ks).length ≤ s * (24 * U + 24 * (B + 2 * s) +
        4 * (U * (2 * U + 1)) + 4 * cap * (2 * (B + 2 * s) + 1) + 61) :=
    (length_encList_le_mul eArgPrevCont h.depth fun k hk =>
      length_eArgPrevCont_le (h.frame k hk)).trans_eq (by ring)
  cases st <;> dsimp only [ArgStateOk] at hok
  case' call => have := hks hok.2.2.2.2.2
  case' balCall =>
    obtain ⟨_, _, _, _, hlo, _, _, htl, hts, stack⟩ := hok
    have := size_le_of_add_size_le hlo
    have := length_encList_encNat_le htl hts
    have := hks stack
  case' ret =>
    have := hok.1.length
    have := hks hok.2.2
  all_goals enc_len [eArgPrevState_apply, eArgPrevState_toSum, length_encNat_eq_size]

end Step

/-! ### Size along a run -/

/-- Let `U` bound the encoded nodes of `par.dag`, and the node fuel `fuel` and node `i` of a
call. Let `B` bound `U` plus the encoded nodes, the encoded cache and the width of
`dagWireCap` plus eleven, and the widths of the budget `rem`, the wire `w` and the cutoff `k`.
Then after `s` steps of `argPrevStep` with the input-member query
`AugFamily.inputMembersBounded`, from the call on `i` with an empty stack, the state encodes in
at most a quadratic polynomial in `U`, `B + 2 * s` and `par.cap`, times `s + 1`. -/
theorem length_eArgPrevState_iterate_le (par : ArgPrevPar AugFamily) {fuel rem i w k U B : ℕ}
    (hU : (encList eAugNode par.dag.nodes).length ≤ U) (hfuel : fuel ≤ U) (hi : i ≤ U)
    (hB : U + (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length +
      (dagWireCap par.dag par.cache).size + 11 ≤ B)
    (hrem : rem.size ≤ B) (hw : w.size ≤ B) (hk : k.size ≤ B) (s : ℕ) :
    (eArgPrevState ((argPrevStep AugFamily.inputMembersBounded par)^[s]
        (.call fuel rem i w k []))).length ≤
      10 * U + 6 * B + 8 * s + 2 * (U * (2 * U + 1)) + s * (24 * U + 24 * (B + 2 * s) +
        4 * (U * (2 * U + 1)) + 4 * par.cap * (2 * (B + 2 * s) + 1) + 61) + 12 := by
  refine length_eArgPrevState_le (s := s) ?_
  induction s with
  | zero => exact ⟨hfuel, hrem, hi, by omega, by omega, ⟨le_rfl, by simp⟩⟩
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact ArgStateOk.step hU hB ih

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
