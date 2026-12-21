/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.MultiPass
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FramedCallback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.SelectTapes

/-!
# Multi-pass folds of computable functions

A multi-pass fold reads a list, encoded as the concatenation of the tokens of its elements, several
times. Each pass folds `next` over the elements, emitting `emit` for each of them, then emits
`passEmit` of the resulting state and moves on to `passEnd` of it. The passes stop once `cont` of
the state is false, and the fold ends by emitting `finish` of the final state. Workspace is
controlled by initialization, finalization and the peak state, element and callback bounds,
without a separate full-input-copy term.

## Main definitions

* `Turing.MultiTapeTM.passState`: the state at the start of a pass.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.multiPassFold`: multi-pass folds are
  computable, charging each pass and bounding workspace by the initialization, finalization and
  peak state, element and callback bounds.
-/

namespace Turing.MultiTapeTM

universe u

variable {α σ : Type*}

/-- The state at the start of pass `i` of a multi-pass fold over `l`: a pass folds `next` over `l`
and then applies `passEnd`. -/
@[expose] public def passState (init : σ) (next : σ × α → σ) (passEnd : σ → σ) (l : List α) :
    ℕ → σ
  | 0 => init
  | i + 1 => passEnd (streamState (passState init next passEnd l i) next l l.length)

/-- The flag after a pass: `[true]` if another pass follows, blank otherwise. -/
@[expose] public def flagWord (b : Bool) : List Bool := if b then [true] else []

/-- The continuation flag has a direct linear certificate and constant output length. -/
public theorem linear_flagWord : ComputableInDegree flagWord encBool encBits 1 0 :=
  ComputableInDegree.of_finite flagWord

section

variable {α σ : Type u} {γ ε ε' φ ω : Type*}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : ε ↪ List Bool}
    {encE' : ε' ↪ List Bool} {encF : φ ↪ List Bool} {encIn : γ ↪ List Bool}
    {encOut : ω ↪ List Bool} {Q : Type} [Finite Q]
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (elems : γ → List α) (hL : ∀ x, encIn x = (elems x).flatMap tok)
    {init : γ → σ} {next : σ × α → σ} {emit : σ × α → ε} {passEmit : σ → ε'}
    {passEnd : σ → σ} {cont : σ → Bool} {finish : σ → φ} {g : γ → ω} {passes : γ → ℕ}
    {tI sI : γ → ℕ} {tN sN tE sE : σ × α → ℕ} {tPE sPE tPN sPN tC sC tF sF : σ → ℕ}
    {cI cN cPE cPN₁ cPN₂ cC₁ cF : ℕ}
    (hinitClean : ComputableTidilyInTimeAndSpace init encIn (encDelimited encS)
      (fun x => tI x + cI * ((encS (init x)).length + 1))
      (fun x => sI x + cI * ((encS (init x)).length + 1)))
    (hnextClean : ComputableTidilyInTimeAndSpace next (encProd encS encA) (encDelimited encS)
      (fun p => tN p + cN * ((encS (next p)).length + 1))
      (fun p => sN p + cN * ((encS (next p)).length + 1)))
    (hemitClean : ComputableTidilyInTimeAndSpace emit (encProd encS encA) encE tE sE)
    (hpassEmitClean : ComputableTidilyInTimeAndSpace passEmit (encDelimited encS) encE'
      (fun s => tPE s + cPE * ((encS s).length + 1))
      (fun s => sPE s + cPE * ((encS s).length + 1)))
    (hpassEndClean : ComputableTidilyInTimeAndSpace passEnd (encDelimited encS) (encDelimited encS)
      (fun s => tPN s + cPN₁ * ((encS s).length + 1) + cPN₂ * ((encS (passEnd s)).length + 1))
      (fun s => sPN s + cPN₁ * ((encS s).length + 1) + cPN₂ * ((encS (passEnd s)).length + 1)))
    (hcontClean : ComputableTidilyInTimeAndSpace cont (encDelimited encS) encBool
      (fun s => tC s + cC₁ * ((encS s).length + 1))
      (fun s => sC s + cC₁ * ((encS s).length + 1)))
    (hfinishClean : ComputableTidilyInTimeAndSpace finish (encDelimited encS) encF
      (fun s => tF s + cF * ((encS s).length + 1))
      (fun s => sF s + cF * ((encS s).length + 1)))
    (hinit : ComputableInTimeAndSpace init encIn encS tI sI)
    (hnext : ComputableInTimeAndSpace next (encProd encS encA) encS tN sN)
    (hemit : ComputableInTimeAndSpace emit (encProd encS encA) encE tE sE)
    (hpassEmit : ComputableInTimeAndSpace passEmit encS encE' tPE sPE)
    (hpassEnd : ComputableInTimeAndSpace passEnd encS encS tPN sPN)
    (hcont : ComputableInTimeAndSpace cont encS encBool tC sC)
    (hfinish : ComputableInTimeAndSpace finish encS encF tF sF)
    (hpasses : ∀ x, ∀ i ≤ passes x,
      cont (passState (init x) next passEnd (elems x) (i + 1)) = decide (i < passes x))
    (hg : ∀ x, encOut (g x) = ((List.range (passes x + 1)).map fun i =>
      streamEmit next (fun p => encE (emit p)) (passState (init x) next passEnd (elems x) i)
        (elems x) ++ encE' (passEmit (streamState (passState (init x) next passEnd (elems x) i)
          next (elems x) (elems x).length))).flatten ++
      encF (finish (passState (init x) next passEnd (elems x) (passes x + 1))))
    {tMax sMax lMax : γ → ℕ}
    (htMax : ∀ x, ∀ i ≤ passes x, ∀ j (hj : j < (elems x).length),
      tN (streamState (passState (init x) next passEnd (elems x) i) next (elems x) j,
          (elems x)[j]) +
        tE (streamState (passState (init x) next passEnd (elems x) i) next (elems x) j,
          (elems x)[j]) ≤ tMax x)
    (hsMax : ∀ x, ∀ i ≤ passes x, ∀ j (hj : j < (elems x).length),
      sN (streamState (passState (init x) next passEnd (elems x) i) next (elems x) j,
          (elems x)[j]) +
        sE (streamState (passState (init x) next passEnd (elems x) i) next (elems x) j,
          (elems x)[j]) ≤ sMax x)
    (htEnd : ∀ x, ∀ i ≤ passes x,
      tPE (streamState (passState (init x) next passEnd (elems x) i) next (elems x)
          (elems x).length) +
        tPN (streamState (passState (init x) next passEnd (elems x) i) next (elems x)
          (elems x).length) +
        tC (passState (init x) next passEnd (elems x) (i + 1)) ≤ tMax x)
    (hsEnd : ∀ x, ∀ i ≤ passes x,
      sPE (streamState (passState (init x) next passEnd (elems x) i) next (elems x)
          (elems x).length) +
        sPN (streamState (passState (init x) next passEnd (elems x) i) next (elems x)
          (elems x).length) +
        sC (passState (init x) next passEnd (elems x) (i + 1)) ≤ sMax x)
    (hS : ∀ x, ∀ i ≤ passes x, ∀ j ≤ (elems x).length,
      (encS (streamState (passState (init x) next passEnd (elems x) i) next (elems x) j)).length ≤
        lMax x)
    (hSlast : ∀ x,
      (encS (passState (init x) next passEnd (elems x) (passes x + 1))).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x)

include hinitClean hnextClean hemitClean hpassEmitClean hpassEndClean hcontClean hfinishClean
  htok hread hL hpasses hg htMax hsMax htEnd hsEnd hS hSlast hA in
-- vendored: share token decoding and callback/copying bounds with the typed streaming phase.
private theorem multiPassFold_normalized :
    ∃ c, ComputableInTimeAndSpace g encIn encOut
      (fun x => c * (tI x + tF (passState (init x) next passEnd (elems x) (passes x + 1)) +
        (passes x + 1) * ((encIn x).length + ((elems x).length + 1) * (tMax x + lMax x + 1))))
      (fun x => c * (sI x + sF (passState (init x) next passEnd (elems x) (passes x + 1)) +
        sMax x + lMax x + 1)) := by
  -- unpack the framed realizing machines
  obtain ⟨kI, SI, _, tmI, htmI⟩ := hinitClean
  obtain ⟨kN, SN, _, tmN, htmN⟩ := hnextClean
  obtain ⟨kF, SF, _, tmF, htmF⟩ := hfinishClean
  obtain ⟨kPE, SPE, _, tmPE, htmPE⟩ := hpassEmitClean
  obtain ⟨kPN, SPN, _, tmPN, htmPN⟩ := hpassEndClean
  obtain ⟨cfl, hfl⟩ := Internal.NormalForm.linear linear_flagWord
  obtain ⟨cC₂, kC, SC, _, tmC, htmC⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfl hcontClean
  obtain ⟨kE, SE, _, tmE, htmE⟩ := hemitClean
  -- the tapes: those of the machines, then state `V`, next state `N`, copy flag `F`, pass flag `C`
  obtain ⟨M, hM⟩ : ∃ M, M = kI + kE + kN + kF + kPE + kPN + kC + 8 := ⟨_, rfl⟩
  let V : Fin (M + 4) := ⟨M, by omega⟩
  let N : Fin (M + 4) := ⟨M + 1, by omega⟩
  let F : Fin (M + 4) := ⟨M + 2, by omega⟩
  let C : Fin (M + 4) := ⟨M + 3, by omega⟩
  have ⟨hVN, hVF, hNF, hVC⟩ : V ≠ N ∧ V ≠ F ∧ N ≠ F ∧ V ≠ C := by simp [V, N, F, C, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := M + 4) (by omega) (Fin.last kI) V
  obtain ⟨eE, hE⟩ := TransformsTapes.exists_extendTapes_self (K := M + 4) _ (by omega) V
    fun a => (htmE a).inputFromWord true
  obtain ⟨eN, hN⟩ := TransformsTapes.exists_extendTapes_pair (K := M + 4) _ (by simp [Fin.ext_iff])
    (by omega) hVN fun a => (htmN a).onWords true
  obtain ⟨eF, hF⟩ := TransformsTapes.exists_extendTapes_self (K := M + 4) _ (by omega) V
    fun a => (htmF a).inputFromWord true
  obtain ⟨ePE, hPE⟩ := TransformsTapes.exists_extendTapes_self (K := M + 4) _ (by omega) V
    fun a => (htmPE a).inputFromWord true
  obtain ⟨ePN, hPN⟩ :=
    TransformsTapes.exists_extendTapes_pair (K := M + 4) _ (by simp [Fin.ext_iff])
    (by omega) hVN fun a => (htmPN a).onWords true
  obtain ⟨eC, hC⟩ := TransformsTapes.exists_extendTapes_pair (K := M + 4) _ (by simp [Fin.ext_iff])
    (by omega) hVC fun a => (htmC a).onWords true
  let pass := passTM r ((tmE.inputFromWord true).extendTapes eE) ((tmN.onWords true).extendTapes eN)
    ((tmPE.inputFromWord true).extendTapes ePE) ((tmPN.onWords true).extendTapes ePN)
    ((tmC.onWords true).extendTapes eC) V N F C hVN hVF hNF
  obtain ⟨D, hD⟩ : ∃ D, D = cI + cN + cF + cPE + cPN₁ + cPN₂ + cC₁ + cfl + cC₂ + M + 100 :=
    ⟨_, rfl⟩
  -- the state type nests the states of eight machines, beyond the default instance size limit
  refine ⟨200 * (D * D * D), _, _, by set_option synthInstance.maxSize 1024 in infer_instance,
    multiPassTM (tmI.outputToWord.extendTapes eI) pass ((tmF.inputFromWord true).extendTapes eF)
      V C, fun x => ?_⟩
  dsimp only
  have ⟨hLx, hpx, htM, hsM, htE, hsE, hSx, hSxl, hAx⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨hL x, hpasses x, htMax x, hsMax x, htEnd x, hsEnd x, hS x, hSlast x, hA x⟩
  set l := elems x
  set ps : ℕ → σ := passState (init x) next passEnd l
  set L := lMax x
  set T := tMax x
  set Sm := sMax x
  obtain ⟨W, hW⟩ : ∃ W, W = (encIn x).length + (l.length + 1) * (T + L + 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Sm + L + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by omega
  have hD_le {a : ℕ} : a ≤ D * a := Nat.le_mul_of_pos_left a hD1
  have hLD : 100 * (L + 1) ≤ D * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have hDL : D ≤ D * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hDY : D * Y = D * Sm + D * (L + 1) := by grind only
  have hmul {c a} (hc : c ≤ D) (ha : a ≤ L) : c * (a + 1) ≤ D * (L + 1) := by gcongr
  have hpsS {i} (hi : i ≤ passes x + 1) : (encS (ps i)).length ≤ L :=
    (Nat.lt_or_eq_of_le hi).elim (fun h => hSx i (by omega) 0 (Nat.zero_le _)) (· ▸ hSxl)
  let cs : ℕ → List Bool
    | 0 => []
    | i + 1 => flagWord (cont (ps (i + 1)))
  have hcs_len : ∀ i, (cs i).length ≤ 1
    | 0 => by simp [cs]
    | i + 1 => by cases h : cont (ps (i + 1)) <;> simp [cs, flagWord, h]
  -- each pass runs the streaming loop, end-of-pass callbacks, flag computation and input rewind
  have hpass : ∀ i ≤ passes x, TransformsTapes pass
      (fun inp ws => inp = encIn x ∧ ws = passTapes V C (delimit (encS (ps i))) (cs i))
      (fun _ _ ws' em => ws' = passTapes V C (delimit (encS (ps (i + 1)))) (cs (i + 1)) ∧
        em = streamEmit next (fun p => encE (emit p)) (ps i) l ++
          encE' (passEmit (streamState (ps i) next l l.length)))
      (8 * (D * W)) (60 * (D * D * Y)) := by
    intro i hi
    have hloop := transformsTapesAt_streamLoop_encoded r tok htok hread hVN hVF hNF (ps i) l
      next (fun p => encE (emit p)) hE hN
      (roundCost := fun _ => T + 2 * (D * (L + 1)))
      (sMax := Sm + 8 * (D * (L + 1))) (lMax := L) ?_ ?_ (hSx i hi) hAx
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, ← hLx] at hloop
      have hn₀ := hSx i hi l.length le_rfl
      have hn₁ := hpsS (by omega : i + 1 ≤ passes x + 1)
      have := hmul (by omega : cPE ≤ D) hn₀
      have := hmul (by omega : cPN₁ ≤ D) hn₀
      have := hmul (by omega : cPN₂ ≤ D) hn₁
      have := hmul (by omega : cC₁ ≤ D) hn₁
      have := hcs_len i
      have : (flagWord (cont (ps (i + 1)))).length ≤ 1 := hcs_len (i + 1)
      have hpe : passEnd (streamState (ps i) next l l.length) = ps (i + 1) := rfl
      refine (transformsTapes_passTM (r := r) hVN hVF hNF hVC _ _ _ _ _ _ _ _
        hloop (hPE _) (hPN _) (hC _)).imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) ?_ ?_ <;>
        simp only [Function.comp_apply, encDelimited_apply, length_delimit, encBool_apply,
          List.length_singleton, encBits_apply, hpe]
      · have := htE i hi
        have := hD_le (a := T)
        have := hD_le (a := (encIn x).length)
        have := Nat.mul_le_mul_left l.length
          (show T + 2 * (D * (L + 1)) ≤ 8 * (D * T) + 8 * (D * (L + 1)) by omega)
        have : 8 * (D * W) = 8 * (D * (encIn x).length) +
            l.length * (8 * (D * T) + 8 * (D * (L + 1))) + 8 * (D * T) + 8 * (D * (L + 1)) := by
          grind only
        omega
      · have := hsE i hi
        have := hD_le (a := Sm)
        have : 2 * (M + 4) * (Sm + 8 * (D * (L + 1)) + 16 * L + 4 * (M + 4) + 26) ≤
            28 * (D * D * Y) :=
          (Nat.mul_le_mul (by omega : 2 * (M + 4) ≤ 2 * D)
            (by omega : _ ≤ 14 * (D * Y))).trans_eq (by grind only)
        have : D * Y ≤ D * D * Y := Nat.mul_le_mul_right Y hD_le
        omega
    all_goals
      intro j hj
      have := hSx i hi j hj.le
      have h₁ := hSx i hi (j + 1) hj
      have := hAx j hj
      have := hmul (by omega : cN ≤ D) h₁
      simp only [encDelimited_apply, length_delimit, ← streamState_succ (ps i) next l hj,
        encProd_apply, List.length_append]
    · have := htM i hi j hj
      omega
    · have := hsM i hi j hj
      omega
  -- assemble initialization, passes and finalization
  have h := computesTidily_multiPassTM hVC (encIn x) (passes x) _ _ _ _
    ((htmI x).outputToWord_onTape heI) hpass rfl
    (fun i hi => by simp [cs, hpx i hi.le, hi, flagWord])
    (by simp [cs, hpx _ le_rfl, flagWord]) (hF (ps (passes x + 1)))
  rw [hg x]
  have hP0 : (encS (init x)).length ≤ L := hpsS (Nat.zero_le _)
  have hPlast := hpsS le_rfl
  have := hmul (by omega : cI ≤ D) hP0
  have := hmul (by omega : cF ≤ D) hPlast
  have hDE : D ≤ D * D * D := Nat.le_mul_of_pos_left _ (Nat.mul_pos hD1 hD1)
  have hE1 : 1 ≤ D * D * D := hD1.trans hDE
  have hdist (a b c : ℕ) : 200 * (D * D * D) * (a + b + c) =
      200 * (D * D * D * a) + 200 * (D * D * D * b) + 200 * (D * D * D * c) := by grind only
  refine (h.mono ?_ ?_).computesInTimeAndSpace <;>
    simp only [encDelimited_apply, length_delimit]
  · have hLW : L + 1 ≤ W := by
      have : T + L + 1 ≤ (l.length + 1) * (T + L + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    have hPW : L + 1 ≤ (passes x + 1) * W := hLW.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hDW1 : 1 ≤ D * W := Nat.mul_pos hD1 (by omega)
    have hpt : (passes x + 1) * (8 * (D * W) + 1) ≤ 9 * (D * ((passes x + 1) * W)) :=
      (Nat.mul_le_mul_left _ (show 8 * (D * W) + 1 ≤ 9 * (D * W) by omega)).trans_eq
        (by rw [Nat.mul_left_comm, Nat.mul_left_comm D])
    have := Nat.mul_le_mul_left D hPW
    have := Nat.mul_le_mul_right ((passes x + 1) * W) hDE
    have := Nat.le_mul_of_pos_left (tI x) hE1
    have := Nat.le_mul_of_pos_left (tF (ps (passes x + 1))) hE1
    rw [← hW, hdist]
    omega
  · have hsp : 2 * (M + 4) * (60 * (D * D * Y)) ≤ 120 * (D * D * D * Y) :=
      (Nat.mul_le_mul_right _ (show 2 * (M + 4) ≤ 2 * D by omega)).trans_eq (by grind only)
    have := Nat.mul_le_mul_right Y hDE
    have := Nat.le_mul_of_pos_left (sI x) hE1
    have := Nat.le_mul_of_pos_left (sF (ps (passes x + 1))) hE1
    rw [show sI x + sF (ps (passes x + 1)) + Sm + L + 1 =
        sI x + sF (ps (passes x + 1)) + Y by omega, hdist]
    omega

private theorem normalized_sum_le {a b c u v w bound K : ℕ}
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (h : u + v + w ≤ bound) :
    a * (u + 1) + b * (v + 1) + c * (w + 1) ≤ K * (bound + 3) :=
  calc
    _ ≤ K * (u + 1) + K * (v + 1) + K * (w + 1) := by gcongr
    _ = K * (u + v + w + 3) := by grind only
    _ ≤ _ := by gcongr

private theorem normalized_round_le {a b u v bound K : ℕ}
    (ha : a ≤ K) (hb : b ≤ K) (h : u + v ≤ bound) :
    a * (u + 1) + b * (v + 1) ≤ K * (bound + 3) := by
  simpa using normalized_sum_le (c := 0) (w := 0) ha hb (Nat.zero_le _) (by simpa using h)

/-- The two calls surrounding the passes charge their constant costs to a nonempty fold. -/
private theorem foldBudget_le {a b u v K cost cost' : ℕ} (ha : a ≤ K) (hb : b ≤ K)
    (hcost : cost' ≤ K * cost) (hpos : 0 < cost) :
    a * (u + 1) + b * (v + 1) + cost' ≤ 3 * K * (u + v + cost) := by
  have hK : K ≤ K * cost := Nat.le_mul_of_pos_right _ hpos
  calc
    _ ≤ K * (u + 1) + K * (v + 1) + K * cost := by gcongr
    _ ≤ 3 * K * (u + v + cost) := by grind only

include hinit hnext hemit hpassEmit hpassEnd hcont hfinish
  htok hread hL hpasses hg htMax hsMax htEnd hsEnd hS hSlast hA in
/-- **Multi-pass folds are computable.** The input `x` is encoded by concatenating the
non-empty tokens `tok a` of the elements `elems x`, from each of which the finite-state reader `r`
reads `encA a`. Pass `i` starts from `passState … i`. The fold makes `passes x + 1` passes, which
`cont` signals after each of them. If all the parts are computable and `g x` is encoded by
what the passes emit followed by `finish` of the final state, then `g` is computable. Its
time is that of a streaming fold for every pass. The bounds `tMax`, `sMax` and `lMax` bound the
time and space of a round and of the end of a pass, and the lengths of the states and elements.
Workspace also accounts for initialization and finalization, without a separate full-input-copy
term. All these bounds may depend on the input. -/
public theorem ComputableInTimeAndSpace.multiPassFold :
    ∃ c, ComputableInTimeAndSpace g encIn encOut
      (fun x => c * (tI x + tF (passState (init x) next passEnd (elems x) (passes x + 1)) +
        (passes x + 1) * ((encIn x).length + ((elems x).length + 1) * (tMax x + lMax x + 1))))
      (fun x => c * (sI x + sF (passState (init x) next passEnd (elems x) (passes x + 1)) +
        sMax x + lMax x + 1)) := by
  have hsplit {a u v : ℕ} : a * (u + v + 1) ≤ a * (u + 1) + a * (v + 1) := by grind only
  have hsplit3 {a u v w : ℕ} :
      a * (u + v + w + 1) ≤ a * (u + 1) + a * (v + 1) + a * (w + 1) := by grind only
  obtain ⟨aI, hinitB⟩ := Internal.NormalForm.bigO (Internal.delimitOutput hinit)
  obtain ⟨aN, hnextB⟩ := Internal.NormalForm.bigO (Internal.delimitOutput hnext)
  obtain ⟨aE, _, hemitClean⟩ := Internal.NormalForm.exactBounds hemit
  obtain ⟨aPE, hpassEmitB⟩ := Internal.NormalForm.bigO (Internal.undelimitInput hpassEmit)
  obtain ⟨cPN₀, hPN₀⟩ := Internal.undelimitInput hpassEnd
  obtain ⟨cPN₁, hPN₁⟩ := Internal.delimitOutput hPN₀
  have hPNstep (u l₁ l₂ : ℕ) :
      cPN₁ * (cPN₀ * (u + l₁ + 1) + l₂ + 1) ≤ (cPN₁ * (cPN₀ + 1)) * (u + l₁ + l₂ + 1) := by
    grind only
  obtain ⟨aPN, hpassEndB⟩ := Internal.NormalForm.bigO
    ⟨cPN₁ * (cPN₀ + 1), hPN₁.mono (fun _ => hPNstep _ _ _) (fun _ => hPNstep _ _ _)⟩
  obtain ⟨aC, hcontB⟩ := Internal.NormalForm.bigO (Internal.undelimitInput hcont)
  obtain ⟨aF, hfinishB⟩ := Internal.NormalForm.bigO (Internal.undelimitInput hfinish)
  let K := aI + aN + aE + aPE + aPN + aC + aF + 1
  obtain ⟨c, h⟩ := multiPassFold_normalized r tok htok hread elems hL
    (ComputableTidilyInTimeAndSpace.mono hinitB (fun _ => hsplit) (fun _ => hsplit))
    (ComputableTidilyInTimeAndSpace.mono hnextB (fun _ => hsplit) (fun _ => hsplit)) hemitClean
    (ComputableTidilyInTimeAndSpace.mono hpassEmitB (fun _ => hsplit) (fun _ => hsplit))
    (ComputableTidilyInTimeAndSpace.mono hpassEndB (fun _ => hsplit3) (fun _ => hsplit3))
    (ComputableTidilyInTimeAndSpace.mono hcontB (fun _ => hsplit) (fun _ => hsplit))
    (ComputableTidilyInTimeAndSpace.mono hfinishB (fun _ => hsplit) (fun _ => hsplit))
    hpasses hg (tMax := fun x => K * (tMax x + 3)) (sMax := fun x => K * (sMax x + 3))
    (fun x i hi j hj => normalized_round_le (by omega) (by omega) (htMax x i hi j hj))
    (fun x i hi j hj => normalized_round_le (by omega) (by omega) (hsMax x i hi j hj))
    (fun x i hi => normalized_sum_le (by omega) (by omega) (by omega) (htEnd x i hi))
    (fun x i hi => normalized_sum_le (by omega) (by omega) (by omega) (hsEnd x i hi))
    hS hSlast hA
  -- A positive charge for every pass absorbs the additive costs of normalizing its callbacks.
  have hpeak (s l : ℕ) : K * (s + 3) + l + 1 ≤ (4 * K) * (s + l + 1) := by grind only
  refine ⟨c * (3 * (4 * K)), h.mono (fun x => ?_) (fun x => ?_)⟩ <;>
    rw [Nat.mul_assoc] <;> apply Nat.mul_le_mul_left
  · apply foldBudget_le (K := 4 * K) (by omega) (by omega) _ (by positivity)
    rw [Nat.mul_left_comm]
    gcongr
    rw [Nat.mul_add (4 * K), Nat.mul_left_comm (4 * K)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_left _ (hpeak _ _))
  · simpa only [Nat.add_assoc] using foldBudget_le (a := aI) (b := aF) (K := 4 * K)
      (u := sI x) (v := sF _) (by omega) (by omega) (hpeak (sMax x) (lMax x)) (by positivity)

end

end Turing.MultiTapeTM
