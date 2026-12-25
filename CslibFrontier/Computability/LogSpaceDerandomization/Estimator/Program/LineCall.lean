/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.LineArgs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Leaf

/-!
# The single-row lines with their calls set up

The lines of the preparation, direct, negative and copy descriptors read the row of the first
call of the descriptor. As for products (`productCall_digitProc`), the procedure of such a line
writes the arguments of the call (`otherArgsBody`, `copyArgsBody`), moves the environment, asks
the line on the call of the registers, and restores both, in two nested `setBody` around the
line:

* `otherArgs_calls`, `copyArgs_calls`: after the writes of the arguments and the move of the
  environment, the call of the registers is the first call of the descriptor;
* `otherCall_digitProc`: the line of a preparation, direct or negative descriptor, gated on the
  existence of its first task (the preparation of a task that reads none);
* `copyCall_digitProc`: the line of a copy descriptor.

While the line runs, the frames of `setBody` hold one register each: no endpoint and no record is
held across a call.

## Main results

* `otherArgs_calls`, `copyArgs_calls`, `otherCall_digitProc`, `copyCall_digitProc`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The calls of the registers -/

/-- **The first call of a preparation, direct or negative descriptor is the call of the
registers** after the writes of `otherArgsBody` and a move `mv` that writes the environment of
the visit `v` and keeps the arguments and the suffix stacks. -/
theorem otherArgs_calls {m rounds N M d P : ℕ} {A AL : RowArgIdx} {R : DecodeIdx}
    {Y : RowCallIdx} {D : Desc m} {p : EstimatorParams} {τ child : RowTaskData m}
    {σ : EnvData 3} {v : DescVisitData} {g : List ℕ} {mv : List ℕ → List ℕ}
    (hnd : AL.outputs.Nodup) (hsfxO : ∀ r ∈ Y.stackRegs, r ∉ AL.outputs)
    (hok : D.kind = .prep ∨ D.kind = .direct ∨ D.kind = .neg)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ)
    (hchild : D.kind.firstRowTask τ rounds P (D.exponent τ.frame.a d) = some child)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hN : g.getD R.ports 0 = N) (hkn : g.getD R.kind 0 = (kindEquiv m D.kind).val)
    (hv : D.visitContext p τ M d P σ = some v) (hst : Y.Stores τ σ g)
    (hmvA : ∀ r ∈ AL.outputs,
      (mv (writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g))).getD
        r 0 = (writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g)).getD
          r 0)
    (hmvE : ∀ j,
      (mv (writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g))).getD
        (Y.env j) 0 = RowCall.channelCode (v.environment j))
    (hmvS : ∀ r ∈ Y.stackRegs,
      (mv (writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g))).getD
        r 0 = (writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g)).getD
          r 0) :
    AL.call m Y (mv (writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL)
      g))) = ⟨child, v.tableBudget, v.environment, D.left % N⟩ := by
  set g' := writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g)
  obtain ⟨hLt, hLb, hLp⟩ := otherArgs_writes (rounds := rounds) (A := A) (Y := Y) hnd hok ht
    (by rcases hok with h | h | h <;> simpa [h, DescKind.firstRowTask] using hchild)
    hk hM hd hdiff hs hl hN hkn
  have hsfx : ∀ r ∈ Y.stackRegs, (mv g').getD r 0 = g.getD r 0 := fun r hr => by
    rw [hmvS r hr]
    refine getD_writes_of_not_mem ?_
    rw [loadStoreWrites, List.map_map]
    change r ∉ (otherArgsStores rounds AL).map Prod.fst
    rw [map_fst_otherArgsStores]
    exact hsfxO r hr
  have hmap : (AL.task.map fun i => (mv g').getD i 0) = AL.task.map fun i => g'.getD i 0 :=
    RowTaskArgs.map_congr fun i hi => hmvA i (by simp [RowArgIdx.outputs, hi])
  obtain ⟨hss, hstt⟩ := DescKind.firstRowTask_suffixes hok hchild
  refine RowArgIdx.call_of_stores (hmap.trans hLt) ?_ ?_ (hst.of_suffixes hss hstt hmvE hsfx)
  · rw [hmvA _ (by simp [RowArgIdx.outputs]), D.tableBudget_of_visitContext hv]; exact hLb
  · rw [hmvA _ (by simp [RowArgIdx.outputs])]; exact hLp

/-- **The first call of a copy descriptor is the call of the registers** after the writes of
`copyArgsBody` and a move `mv` that writes the environment of the visit `v` and keeps the
arguments and the pushed suffix stacks. -/
theorem copyArgs_calls {m N M d P : ℕ} {A AL : RowArgIdx} {R : DecodeIdx}
    {Y : RowCallIdx} {D : Desc m} {p : EstimatorParams} {τ : RowTaskData m}
    {σ : EnvData 3} {v : DescVisitData} {i j : Fin (m + 1)} {g : List ℕ}
    {mv : List ℕ → List ℕ} (hnd : (copyArgsOutputs AL Y).Nodup) (hkind : D.kind = .copy i j)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ) (hst : Y.Stores τ σ g)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hN : g.getD R.ports 0 = N) (hfst : g.getD R.first 0 = D.kind.copySymbols.1)
    (hsnd : g.getD R.second 0 = D.kind.copySymbols.2) (hP : g.getD R.prime 0 = P)
    (hv : D.visitContext p τ M d P σ = some v)
    (hmvA : ∀ r ∈ copyArgsOutputs AL Y,
      (mv (writes g (loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g))).getD
        r 0 = (writes g (loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g)).getD
          r 0)
    (hmvE : ∀ j,
      (mv (writes g (loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g))).getD
        (Y.env j) 0 = RowCall.channelCode (v.environment j)) :
    AL.call m Y (mv (writes g (loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g))) =
      ⟨τ.copy P (D.exponent τ.frame.a d) i j, v.tableBudget, v.environment, D.left % N⟩ := by
  set g' := writes g (loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g)
  obtain ⟨hLt, hLb, hLp, hSt⟩ := copyArgs_writes (A := A) (AL := AL) (σ' := v.environment) hnd
    hkind ht hst hk hM hd hdiff hs hl hN hfst hsnd hP
  have hout : ∀ r ∈ AL.outputs, r ∈ copyArgsOutputs AL Y := fun r hr =>
    List.mem_append_left _ hr
  have hmap : (AL.task.map fun i => (mv g').getD i 0) = AL.task.map fun i => g'.getD i 0 :=
    RowTaskArgs.map_congr fun i hi => hmvA i (hout _ (by simp [RowArgIdx.outputs, hi]))
  refine RowArgIdx.call_of_stores (hmap.trans hLt) ?_ ?_
    (hSt _ hmvE fun r hr => hmvA r (List.mem_append_right _ hr))
  · rw [hmvA _ (hout _ (by simp [RowArgIdx.outputs])), D.tableBudget_of_visitContext hv]
    exact hLb
  · rw [hmvA _ (hout _ (by simp [RowArgIdx.outputs]))]; exact hLp

/-! ### The procedures -/

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **A line in a call frame.** The procedure `self` sets the global registers by `st` (cleared by
`cl`), moves them by `mvSt` (moved back by `mvCl`), and asks `line`. It answers the digits of the
line at the moved registers. -/
private theorem callFrame_digitProc {self inner st cl mvSt mvCl line pl J D b n : ℕ}
    {Ok Ok₁ Ok₂ : List ℕ → Prop} {F mv : List ℕ → List ℕ} {x : List ℕ → ℕ → ℤ}
    (hself : P.body self = setBody st inner cl) (hinner : P.body inner = setBody mvSt line mvCl)
    (hst : SetGlobals P w W G pl st Ok (fun g => g) F J n)
    (hcl : SetGlobals P w W G pl cl Ok F (fun g => g) J n)
    (hmv : SetGlobals P w W G pl mvSt Ok₁ (fun g => g) mv J n)
    (hmvb : SetGlobals P w W G pl mvCl Ok₁ mv (fun g => g) J n)
    (hline : DigitProc P w W G pl line Ok₂ x J D b)
    (hOk₁ : ∀ g, Ok g → Ok₁ (F g)) (hOk₂ : ∀ g, Ok₁ g → Ok₂ (mv g))
    (hx : ∀ g, Ok₂ g → IsSignedStream (x g)) (hW : 18 ≤ W) :
    DigitProc P w W G pl self Ok (fun g => x (mv (F g))) J D (max (max b n + 10) n + 10) := by
  have hi := setBody_digitProc (x := x) hinner hmv hmvb hline hOk₂
    (fun g hg => hx _ (hOk₂ g hg)) hW
  exact setBody_digitProc (x := fun g => x (mv g)) hself hst hcl hi hOk₁
    (fun g hg => hx _ (hOk₂ _ (hOk₁ g hg))) hW

/-- **A preparation, direct or negative line with its call set up.** The procedure `self` asks
the test `tst` whether the first task `T` of the descriptor exists, and then `dr`, which sets up
the call in a call frame around the row procedure `line`. If at the registers so set the call is
the first call of the descriptor at the visit `v` and the cursor is unchanged, `self` answers the
line of the descriptor. -/
theorem otherCall_digitProc {m : ℕ} {read : DescriptorRead m} {Y : RowCallIdx} {AL : RowArgIdx}
    {self tst dr inner st cl mvSt mvCl line pl J D b n nt c rounds N d P' : ℕ}
    {Ok Ok₁ Ok₂ : List ℕ → Prop} {F mv : List ℕ → List ℕ} {Dd : Desc m} {τ : RowTaskData m}
    {T : Option (RowTaskData m)} {v : DescVisitData}
    (hself : P.body self = gateBody tst dr) (hdr : P.body dr = setBody st inner cl)
    (hinner : P.body inner = setBody mvSt line mvCl)
    (htst : TestProc P w W G pl tst Ok (fun _ => T.isSome) J nt)
    (hst : SetGlobals P w W G pl st (fun g => Ok g ∧ T.isSome) (fun g => g) F J n)
    (hcl : SetGlobals P w W G pl cl (fun g => Ok g ∧ T.isSome) F (fun g => g) J n)
    (hmv : SetGlobals P w W G pl mvSt Ok₁ (fun g => g) mv J n)
    (hmvb : SetGlobals P w W G pl mvCl Ok₁ mv (fun g => g) J n)
    (hline : DigitProc P w W G pl line Ok₂
      (fun g t => (read.row (AL.call m Y g) (Y.curAt g) t).val) J D b)
    (hOk₁ : ∀ g, Ok g → T.isSome → Ok₁ (F g)) (hOk₂ : ∀ g, Ok₁ g → Ok₂ (mv g))
    (he : Dd.kind ≠ .exact) (hp : Dd.kind ≠ .product) (hc : Dd.kind.isCopy = false)
    (hT : Dd.kind.firstRowTask τ rounds P' (Dd.exponent τ.frame.a d) = T)
    (hcalls : ∀ g, Ok g → ∀ child, T = some child →
      AL.call m Y (mv (F g)) = ⟨child, v.tableBudget, v.environment, Dd.left % N⟩)
    (hcur : ∀ g, Ok g → T.isSome → Y.curAt (mv (F g)) = Y.curAt g)
    (hW : 18 ≤ W) :
    DigitProc P w W G pl self Ok
      (fun g t => (Dd.lineDigits read c τ rounds N d P' v (Y.curAt g) t).val) J D
      (max (max (max b n + 10) n + 10) nt + 4) := by
  have hf := callFrame_digitProc hdr hinner hst hcl hmv hmvb hline
    (fun g hg => hOk₁ g hg.1 hg.2) hOk₂ (fun _ _ => isSignedStream_val _) hW
  have ho := otherLine_digitProc (task := fun _ => T)
    (row := fun g child => read.row ⟨child, v.tableBudget, v.environment, Dd.left % N⟩
      (Y.curAt g)) hself htst
    (hf.congr fun g hg => by
      obtain ⟨child, hch⟩ := Option.isSome_iff_exists.1 hg.2
      funext t
      rw [hcalls g hg.1 child hch, hcur g hg.1 hg.2, hch]
      rfl) (by have : (encNat 12).length = 4 := by decide
               omega)
  refine ho.congr fun g _ => funext fun t => ?_
  rw [Desc.lineDigits_of_other Dd read c τ rounds N d P' v _ he hp hc, hT]

/-- **A copy line with its call set up.** The procedure `self` sets up the first call of the copy
descriptor in a call frame around the copy line `line`. If at the registers so set the call is the
first call of the descriptor at the visit `v` and the cursor is unchanged, `self` answers the line
of the descriptor. -/
theorem copyCall_digitProc {m : ℕ} {read : DescriptorRead m} {Y : RowCallIdx} {AL : RowArgIdx}
    {self inner st cl mvSt mvCl line pl J D b n c rounds N d P' : ℕ}
    {Ok Ok₁ Ok₂ : List ℕ → Prop} {F mv : List ℕ → List ℕ} {Dd : Desc m} {τ : RowTaskData m}
    {v : DescVisitData} {i j : Fin (m + 1)}
    (hself : P.body self = setBody st inner cl) (hinner : P.body inner = setBody mvSt line mvCl)
    (hst : SetGlobals P w W G pl st Ok (fun g => g) F J n)
    (hcl : SetGlobals P w W G pl cl Ok F (fun g => g) J n)
    (hmv : SetGlobals P w W G pl mvSt Ok₁ (fun g => g) mv J n)
    (hmvb : SetGlobals P w W G pl mvCl Ok₁ mv (fun g => g) J n)
    (hline : DigitProc P w W G pl line Ok₂ (fun g t =>
      (copyDigits (decide (i = 0)) rounds (read.row (AL.call m Y g) (Y.curAt g / (m + 1)))
        (fun l => read.vector ((AL.call m Y g).sourceDetectorCall l) (Y.curAt g / (m + 1)))
        t).val) J D b)
    (hOk₁ : ∀ g, Ok g → Ok₁ (F g)) (hOk₂ : ∀ g, Ok₁ g → Ok₂ (mv g))
    (hk : Dd.kind = .copy i j)
    (hcalls : ∀ g, Ok g → AL.call m Y (mv (F g)) =
      ⟨τ.copy P' (Dd.exponent τ.frame.a d) i j, v.tableBudget, v.environment, Dd.left % N⟩)
    (hcur : ∀ g, Ok g → Y.curAt (mv (F g)) = Y.curAt g) (hW : 18 ≤ W) :
    DigitProc P w W G pl self Ok
      (fun g t => (Dd.lineDigits read c τ rounds N d P' v (Y.curAt g) t).val) J D
      (max (max b n + 10) n + 10) := by
  refine (callFrame_digitProc hself hinner hst hcl hmv hmvb hline hOk₁ hOk₂
    (fun _ _ => isSignedStream_val _) hW).congr fun g hg => funext fun t => ?_
  rw [Desc.lineDigits_of_copy Dd read c τ rounds N d P' v _ hk, hcalls g hg, hcur g hg]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
