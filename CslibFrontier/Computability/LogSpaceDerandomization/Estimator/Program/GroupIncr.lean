/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Decode
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupOld
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The endpoint test of the increment of a group

The increment of a group at the representative `y` of a candidate sums the contributions of the
descriptors of the group that end at `y` with the signal of the request
(`DescriptorRead.incrementDigits`). The leaf of its sum tree asks a test procedure whether the
decoded descriptor does (the test of `incrementLeaves_sumHyp`). The evaluator holds no endpoint
across a call, so this test compares candidates: the new term `n + e` of the group, for the length
`n` of the list before the group and the number `e` of the descriptor, and the candidate `c'` of
`y` (`encodedCand_oldLen_add_eq_some_iff`, in `GroupOrdinal`).

The comparison is a procedure `same` on the pair of the codes of the two candidates, as in the
representative test (`PositionDescent.RepCalls`). That test compares only candidates below `c'`
with a position, while the new term `n + e` may be above `c'` and may have no endpoint; and the
increment asks it inside the sum tree, whose registers it writes. So the comparisons of the
increment are their own hypothesis (`EndCallsAt`), at every global registers of width at most `G`
that agree with those of the request outside the registers that the increment writes.

## Main definitions

* `EndCallsAt`: the comparisons of the new terms of a group with a candidate.
* `incrTestBody`: the endpoint test, a signal check and a call of `same`.

## Main results

* `incrTestBody_testProc`: the endpoint test answers whether the decoded descriptor ends at `y`
  with the signal of the request.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The test procedure -/

/-- **The endpoint test** of the decoded descriptor, with the number of its kind in global
register `ik` and its number in `ix`, against the candidate in `ii` of the group in `ig`, with the
budget in `ib` and the signal of the request in `is`. The signal of a kind is `1` exactly for the
number `0` (`DescKind.signal`), and that of the request is `1` exactly for a nonzero register; if
they differ the test answers `0`. Otherwise the primitive `cap` gives the length `n` of the list
before the group from the budget and the group, and procedure `same` compares the new term `n + e`
with the candidate, on the pair of their codes. -/
@[expose] def incrTestBody (a : DescentIdx) (ik is ix ii ib ig cap same : ℕ) : Stmt :=
  .seq (.load 1 ik) <| .seq (.load 2 is) <|
  .ite (.eqB (.eqB (.reg 1) (.const 0)) (.eqB (.reg 2) (.const 0))) (.const 1)
    (.seq (.load 3 ix) <| .seq (.load 4 ii) <| .seq (.load 5 ib) <| .seq (.load 6 ig) <|
      .seq (.prim 7 cap [.reg 5, .reg 6]) <|
      .seq (.assign 8 (candCodeE (.add (.reg 7) (.reg 3)) (.reg 7))) <|
      .seq (.assign 9 (candCodeE (.reg 4) (.reg 7))) <|
      .seq (.prim 10 a.pair [.reg 8, .reg 9]) (.call 0 same [.reg 10]))
    (.assign 0 (.const 0))

/-- The signal of a request with the register value `v` is that of the kind `κ` exactly when
exactly one of `v` and the number of `κ` is zero. -/
private theorem signal_eq_iff {m v : ℕ} (κ : DescKind (Fin (m + 1))) :
    (if v = 0 then (0 : Fin 2) else 1) = κ.signal ↔
      ((decide ((kindEquiv m κ).val = 0)).toNat = (decide (v = 0)).toNat) = False := by
  cases κ <;> by_cases hv : v = 0 <;> simp [hv, DescKind.signal, kindEquiv_val]

/-! ### Specifications -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool) (W G : ℕ)
  (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx)

/-- **The comparisons of the new terms of a group** with a candidate, at the budget `M` and the
group `j`. At the registers `g₀` of a request for a candidate `c'` with a position, and at every
global registers `g` of width at most `G` (the frames a call can start from) that agree with `g₀`
outside the registers `wr`, procedure `same`, on the pair of the codes of the new term `n + e`
(`e` below the number of descriptors of the group) and of `c'`, returns whether the two
candidates are equal, and keeps the global registers. Here `n` is the length of the list before
the group. -/
@[expose] def EndCallsAt (S : Spec) (same nS : ℕ) (wr : List ℕ) (j : ℕ) : Prop :=
  ∀ g₀, E.At A Ok M j g₀ →
    candRead P read p N ζBits ηBits c margin Y A j g₀ (g₀.getD E.index 0) ≠ none →
    ∀ g, width g ≤ G → (∀ r ∉ wr, g.getD r 0 = g₀.getD r 0) →
    ∀ e < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j),
      S.Call Q w W G same g
        [Nat.pair (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
            (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + e))
          (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
            (g₀.getD E.index 0))] nS
        fun g' v => g' = g ∧ v = (decide (candRead P read p N ζBits ηBits c margin Y A j g₀
          (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + e) =
          candRead P read p N ζBits ηBits c margin Y A j g₀ (g₀.getD E.index 0))).toNat

variable {P read p N ζBits ηBits c margin M Q w W G Ok Y A E}

/-- **The endpoint test meets the test of the sum tree** (`incrementLeaves_sumHyp`). At the
registers `g₀` of a request of the group `j` whose candidate is the candidate `y` of the task `τ`
(`hτ`, `hy`), the test `incrTestBody` answers, at the global registers `g` of `Ok'`, whether the
descriptor of `g` ends at `y` with the signal of the request. The registers `g` hold the number
`e` of a descriptor of the group in `R.idx` and the number of its kind in `R.kind`, and agree with
`g₀` outside `wr`, where the place register is and the registers of the request are not. The
comparisons are `EndCallsAt`; the endpoints of the descriptors are below `P` (`hlt`); the frame
holds the loaded registers, `n` and the codes, all below `2 ^ s`. -/
theorem incrTestBody_testProc {a : DescentIdx} {S : Spec} {R : DecodeIdx} {tst cap same nS pl J n
    L s j : ℕ} {wr : List ℕ} {Ok' : List ℕ → Prop} {g₀ : List ℕ} {τ : RowTask P concreteParams}
    {σ : Environment P 3} {x y : ZMod P}
    (ht : Q.body tst = incrTestBody a R.kind E.signal R.idx E.index A.budget E.group cap same)
    (hcap : PrimComputes Q cap fun M j =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (hpair : PrimComputes Q a.pair Nat.pair)
    (hE : EndCallsAt P read p N ζBits ηBits c margin M Q w W G Ok Y A E S same nS wr j)
    (hA : E.At A Ok M j g₀)
    (hτ : candRead P read p N ζBits ηBits c margin Y A j g₀ =
      encodedCand read p N ζBits ηBits c margin τ M σ x j)
    (hy : encodedCand read p N ζBits ηBits c margin τ M σ x j (g₀.getD E.index 0) = some y)
    (hOk : ∀ g, Ok' g → Small L s g ∧ (∀ r ∉ wr, g.getD r 0 = g₀.getD r 0) ∧
      R.desc concreteParams.m g =
        Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) (g.getD R.idx 0) ∧
      g.getD R.idx 0 < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) ∧
      g.getD R.kind 0 = (kindEquiv concreteParams.m (R.desc concreteParams.m g).kind).val)
    (hlt : ∀ e < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j), ∀ v,
      (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint
        read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
        read.position x.val = some v → v < P)
    (hsz : ∀ e < descCount concreteParams.m p.walk N (dyadicSlack (groups M) j),
      Nat.pair (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
          (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + e))
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
          (g₀.getD E.index 0)) < 2 ^ s)
    (hN : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j < 2 ^ s)
    (hpl : pl ∈ wr) (hsig : E.signal ∉ wr) (hidx : E.index ∉ wr) (hbud : A.budget ∉ wr)
    (hgrp : E.group ∉ wr) (hplk : R.kind ≠ pl) (hplx : R.idx ≠ pl) (hplL : pl < L)
    (hJ : J < 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hn : 16 * (2 * s + 1) + 1 + nS ≤ n) :
    TestProc Q w W G pl tst Ok' (fun g => decide ((R.desc concreteParams.m g).encodedEndpoint
      read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
      read.position x.val = some y.val ∧
      E.signalAt g₀ = (R.desc concreteParams.m g).kind.signal)) J n := by
  intro g hg t ht'
  rw [ht, incrTestBody]
  obtain ⟨hgs, hagr, hdesc, hidxlt, hkind⟩ := hOk g hg
  have hne : ∀ r, r ∉ wr → r ≠ pl := fun r hr h => hr (h ▸ hpl)
  have hgw : Small L s (write g pl t) := hgs.write hplL (by omega)
  have hG' := hgw.width_le.trans hG
  have rd : ∀ r, r ≠ pl → (write g pl t).getD r 0 = g.getD r 0 := fun r h => getD_write_ne h
  have r0 : ∀ r, r ∉ wr → (write g pl t).getD r 0 = g₀.getD r 0 := fun r h =>
    (rd r (hne r h)).trans (hagr r h)
  have h1 : 1 < 2 ^ s := by
    have hc : candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
        (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + 1) = 2 := by
      simp [candCode, Encodable.encodeSum]
    have h2 := hsz 1 (by rw [descCount] at hidxlt ⊢; omega)
    have := (Nat.left_le_pair _ _).trans_lt h2
    omega
  have hsz' := hsz _ hidxlt
  have hiff := encodedCand_oldLen_add_eq_some_iff read p N ζBits ηBits c margin τ M σ x j _ y
    (hlt _ hidxlt)
  generalize hn₀ : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j = n₀
    at hsz' hN hiff
  have hcode₁ := (Nat.left_le_pair _ _).trans_lt hsz'
  have hcode₂ := (Nat.right_le_pair _ _).trans_lt hsz'
  have hsg := signal_eq_iff (m := concreteParams.m) (v := g₀.getD E.signal 0)
    (R.desc concreteParams.m g).kind
  refine Triple.load_seq_of_small (i := 1) hW hG' (c := 16) (r := [])
    ⟨Nat.zero_le _, by simp⟩ (by omega) (hgw.getD_lt _) fun s1 => ?_
  refine Triple.load_seq_of_small (i := 2) hW hG' s1 (by omega) (hgw.getD_lt _) fun s2 => ?_
  rw [rd _ hplk, hkind, r0 _ hsig] at s2 ⊢
  by_cases hag : E.signalAt g₀ = (R.desc concreteParams.m g).kind.signal
  swap
  · have hc : (decide ((kindEquiv concreteParams.m (R.desc concreteParams.m g).kind).val =
        0)).toNat = (decide (g₀.getD E.signal 0 = 0)).toNat := by
      by_contra h
      exact hag (hsg.mpr (eq_false h))
    refine Triple.ite_of_ge ?_ (Triple.assign_of_small (i := 0) hW hG' s2
      (by omega) (by simp) fun _ => ⟨rfl, ?_⟩)
    · simp [Expr.eval_eqB, getD_write, hc]
    · simp [getD_write, hag]
  have hc : ¬ (decide ((kindEquiv concreteParams.m (R.desc concreteParams.m g).kind).val =
      0)).toNat = (decide (g₀.getD E.signal 0 = 0)).toNat := by
    have := hsg.mp hag
    simpa using this
  refine Triple.ite_of_lt (by simp [Expr.eval_eqB, getD_write, hc]) ?_
  refine Triple.load_seq_of_small (i := 3) hW hG' s2 (by omega) (hgw.getD_lt _) fun s3 => ?_
  refine Triple.load_seq_of_small (i := 4) hW hG' s3 (by omega) (hgw.getD_lt _) fun s4 => ?_
  refine Triple.load_seq_of_small (i := 5) hW hG' s4 (by omega) (hgw.getD_lt _) fun s5 => ?_
  refine Triple.load_seq_of_small (i := 6) hW hG' s5 (by omega) (hgw.getD_lt _) fun s6 => ?_
  rw [rd _ hplx, r0 _ hidx, r0 _ hbud, r0 _ hgrp, hA.2.1, hA.2.2.1] at s6 ⊢
  have e7 : ∀ r : List ℕ, r.getD 5 0 = M → r.getD 6 0 = j →
      (Q.prim cap).f ([Expr.reg 5, .reg 6].map (·.eval r), w) = n₀ := fun r h5 h6 => by
    simp [hcap, h5, h6, hn₀, List.getD_cons_zero, List.getD_cons_succ]
  refine Triple.prim_seq_of_small (i := 7) hW hG' s6 (by omega)
    (by rw [e7 _ (by simp [getD_write]) (by simp [getD_write])]; exact hN) fun s7 => ?_
  rw [e7 _ (by simp [getD_write]) (by simp [getD_write])] at s7 ⊢
  refine Triple.assign_seq_of_small (i := 8) hW hG' s7 (by omega)
    (by simpa [eval_candCodeE, getD_write] using hcode₁) fun s8 => ?_
  rw [show (candCodeE _ _).eval _ = candCode n₀ (n₀ + g.getD R.idx 0) by
    simp [eval_candCodeE, getD_write]] at s8 ⊢
  refine Triple.assign_seq_of_small (i := 9) hW hG' s8 (by omega)
    (by simpa [eval_candCodeE, getD_write] using hcode₂) fun s9 => ?_
  rw [show (candCodeE _ _).eval _ = candCode n₀ (g₀.getD E.index 0) by
    simp [eval_candCodeE, getD_write]] at s9 ⊢
  refine tPair (i := 10) hW hpair hG' s9 (by omega) (by simpa [getD_write] using hsz')
    fun s10 => ?_
  have hpos : candRead P read p N ζBits ηBits c margin Y A j g₀ (g₀.getD E.index 0) ≠ none := by
    rw [hτ, hy]
    exact Option.some_ne_none y
  refine Triple.call_of_small_of_call (i := 0) hW hn (by simp [getD_write, hn₀])
    (hE g₀ hA hpos (write g pl t) hG' r0 _ hidxlt) hG' s10
    (by omega) fun g' v ⟨hg', hv⟩ => ⟨hg' ▸ hG', ?_, fun _ => ⟨hg', ?_⟩⟩
  · rw [hv]
    exact (Bool.toNat_le _).trans_lt h1
  · rw [getD_write_self, hv, hτ, hy, hn₀]
    simp only [hag, and_true]
    simp only [hdesc]
    by_cases h : encodedCand read p N ζBits ηBits c margin τ M σ x j (n₀ + g.getD R.idx 0) = some y
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
