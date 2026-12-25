/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.StartTest
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentRowSpec

/-!
# The start test procedure of the capped descent

The descent of the exposed ports of a row (`expDescent root`) starts at the ports that the start
test `capAdmits root` admits. Its row procedures meet the specifications of `DescentRowSpec`; for
the start test that is `PositionDescent.admitsSpec`: at a state `x` of the layout and a port `i`,
the procedure keeps the global registers and returns `capAdmits root x i`.

This file shows that the start test procedure `startTestBody` meets `admitsSpec`
(`expAdmits_holdsAt`), from the entry operand and final rank procedures of the row-call
interface (`EntryOperandProc`, `FinalRankProc`) and the facts that the layout gives: the global
registers with the port in the port argument register store the call of `root` at that port, the
cursor register holds the cursor, the place and port registers are small, and the layout
determines the state.

## Main results

* `expAdmits_holdsAt`: the start test procedure meets `admitsSpec` for `expDescent root`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

variable {P : ℕ} [Fact P.Prime]

open Classical in
/-- **The start test procedure of the capped descent.** Let the procedure `adm` have the body
`startTestBody` with the source test `src` and the entry operand and final rank procedures `de`
and `dr` (`EntryOperandProc`, `FinalRankProc`), and let the layout `Rb` give, at a legal state `x`
whose global registers fit `G`:
- the source test returns the source bit of `root` at `x` and keeps the global registers (`hsrc`);
- at a port `i < K`, the place and port registers are in range and small, and with `i` in the
  port register the registers store the call of `root` at `i`, the cursor read by the row-call
  interface is `x` modulo `P`, and the registers satisfy `Ok` and fit `G` (`hlay`);
- the global registers determine the state (`huniq`).

Then `adm` meets the specification of the start test of `expDescent root`, within any budget `n`
that pays the source test with its frame and the scan at the budget of `root`. -/
theorem expAdmits_holdsAt {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
    {N ζBits ηBits c margin precision K : ℕ} {base : Move ℕ}
    {low : RowCallData concreteParams.m → Move ℕ} {M₀ tokens : ℕ} (root : DescentRow P)
    {Lb : ℕ → Prop} {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {Q : WithCalls} {w : List Bool}
    {W G n adm src de dr pl : ℕ} {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx}
    {J D α c₀ s nX : ℕ}
    (hbody : Q.body adm = startTestBody src de dr pl A.port
      (min N (compatibleCapacity concreteParams.K 1 0)) precision (c + 4 + margin + 3))
    (he : EntryOperandProc P Q w W G pl de Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hr : FinalRankProc P Q w W G pl dr Ok Y A read p J D α c₀ N ζBits ηBits c margin)
    (hD : 2 ≤ D) (hKJ : precision + 1 ≤ J) (hpp : pl ≠ A.port) (hs : precision + 5 ≤ s)
    (hW : 9 * (2 * s + 1) ≤ W)
    (hK : K ≤ 2 ^ s)
    (hsrc : ∀ {g x}, Rb (g.getD · 0) g x → Lb x → width g ≤ G →
      Q.Triple w W G nX (· = (g, [])) (Q.body src) fun z => z.1 = g ∧
        z.2.getD 0 0 = (decide (root.task.frame.X (copyBase P concreteParams) root.env
          (x : ZMod P))).toNat)
    (hlay : ∀ {g x i}, Rb (g.getD · 0) g x → Lb x → i < K →
      width g ≤ G → pl < g.length ∧ A.port < g.length ∧ g.getD pl 0 < 2 ^ s ∧
        g.getD A.port 0 < 2 ^ s ∧ Ok (write g A.port i) ∧
        A.call concreteParams.m Y (write g A.port i) = root.call i ∧
        Y.curAt (write g A.port i) = (x : ZMod P).val ∧ width (write g A.port i) ≤ G)
    (huniq : ∀ {g x x'}, Rb (g.getD · 0) g x → Rb (g.getD · 0) g x' → x = x')
    (hnX : 7 * (2 * s + 1) + 1 + nX ≤ n)
    (hnS : D * (precision + 1) + (α * root.budget + c₀) + 5 * (2 * s + 1) + 13 ≤ n)
    (g args : List ℕ) :
    ((expDescent (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits) (ηBits := ηBits)
      (c := c) (margin := margin) (precision := precision) (K := K) (base := base) (low := low)
      (M₀ := M₀) (tokens := tokens) root).admitsSpec Lb Rb G n).HoldsAt Q w W G adm g args := by
  intro hpre
  simp only [PositionDescent.admitsSpec] at hpre ⊢
  obtain ⟨x, i, rfl, hRb, hLb, hi : i < K, hg⟩ := hpre
  obtain ⟨hpl, hport, hp₀, ho₀, hOk, hcall, hcur, hg₁⟩ := hlay hRb hLb hi hg
  have hi' : i < 2 ^ s := hi.trans_le hK
  have hw : width [0, 0, 0, 0, 0, 0, i] ≤ 7 * (2 * s + 1) :=
    Small.width_le ⟨by simp, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hi' | exact Nat.two_pow_pos s⟩
  rw [hbody]
  refine (startTest_capAdmits root (hsrc hRb hLb hg)
    ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow (by omega))) hi' hW (by omega) fun _ _ =>
      ⟨he, hr, hD, hKJ, hpp, hs, hpl, hport, hOk, hcall, hcur, hp₀, ho₀, hg₁,
        hnS⟩).conseq (fun _ h => h)
    fun z ⟨h₁, h₂⟩ x' hRb' => ⟨h₁, ?_⟩
  rw [h₂, List.getD_cons_zero, huniq hRb' hRb]
  rfl

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
