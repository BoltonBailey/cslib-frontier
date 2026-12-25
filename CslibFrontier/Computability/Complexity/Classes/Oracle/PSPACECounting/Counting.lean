/-
Copyright (c) 2026 Samuel Schlesinger, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACE
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting.OracleLoop
import CslibFrontier.Computability.Complexity.Classes.SharpP.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Relativized certificate counting in polynomial space

Enumerating all `2 ^ r a` certificates of polynomial unary length `r a` with a fixed-width binary
counter (`Cslib.BitString.increment`), evaluating a polynomial-space oracle verifier `V` on each
certificate, and accumulating the acceptance count in binary computes any polynomial-time function
of `(a, acceptCount V a (r a))` within `Cslib.Complexity.ComputableInPolySpaceWithOracle A`
(`Cslib.Complexity.computableInPolySpaceWithOracle_acceptCount_map`).

The streaming state `CountSimConfig` pairs the instance, remaining witness count, current binary
witness counter, binary acceptance accumulator, and optional active `FiniteConfig` of the verifier
machine, then compiles directly via `ComputableInPolySpaceWithOracle.of_polyTime_oracleLoop`.
Correctness of the final count reuses `Cslib.Complexity.streamAcceptCount_eq_acceptCount`.

## Main results

* `Cslib.Complexity.computableInPolySpaceWithOracle_acceptCount_map`: evaluate any polynomial-time
  postprocessing of `acceptCount V a (r a)` within `ComputableInPolySpaceWithOracle A`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 3.4][AroraBarak09]
  (oracle Turing machine setup)
* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder For*, Section 4.1,
  p. 19, and Lemma 4.3, p. 20][Fortnow2026Oracle] (background motivation for relativized `PP` and
  `⊕P` containments inside `PSPACE^A`)
-/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapeMachine (FiniteConfig)
open Cslib.BitString (increment)

/-! ### Streaming certificate-counting state -/

/-- State of the relativized certificate-counting simulator. -/
private structure CountSimConfig (α : Type) (k : ℕ) (State : Type) where
  /-- The problem instance. -/
  input : α
  /-- Number of certificates remaining to evaluate (starts at `2 ^ r input`). -/
  remaining : ℕ
  /-- Current candidate certificate of fixed length `r input`. -/
  witness : List Bool
  /-- Number of accepted certificates seen so far. -/
  acc : ℕ
  /-- Active verifier configuration on `(input, witness)`, or `none` between certificates. -/
  verif : Option (FiniteConfig k Bool State Unit)

noncomputable section
variable {α : Type} {k : ℕ} {State : Type} [Finite State]

/-- Framed encoding of `CountSimConfig` using `encNat` for `remaining`/`acc` and `encSilentOption`
for the active verifier configuration. -/
private enc_structure encCountSimConfig (enc : α ↪ List Bool) : CountSimConfig α k State where
  input : enc,
  remaining : encNat,
  witness : encBits,
  acc : encNat,
  verif : (encSilentOption (encFiniteConfig (k := k) (State := State) (Oracle := Unit)))

end

attribute [local fun_prop]
  encCountSimConfig_input_polyTime encCountSimConfig_remaining_polyTime
  encCountSimConfig_witness_polyTime encCountSimConfig_acc_polyTime
  encCountSimConfig_verif_polyTime encCountSimConfig_mk_polyTime

/-- Initial counting state on instance `a` for witness length `r a`. -/
private def countSimInit {α : Type} {k : ℕ} {State : Type} (r : α → ℕ) (a : α) :
    CountSimConfig α k State :=
  ⟨a, 2 ^ r a, List.replicate (r a) false, 0, none⟩

/-- Terminal test: no verifier run is active and all `2 ^ r a` certificates have been processed. -/
private def countSimDone {α : Type} {k : ℕ} {State : Type} (st : CountSimConfig α k State) : Bool :=
  st.verif.isNone && decide (st.remaining = 0)

/-- Query word forwarded to `A`: the active verifier's pending request, or `[]` between runs. -/
private def countSimQuery {α : Type} {k : ℕ} {State : Type}
    (machineV : MultiTapePTM k Bool State Unit) (st : CountSimConfig α k State) : List Bool :=
  match st.verif with
  | some cfg => machineV.pendingRequest cfg
  | none => []

/-- One local or oracle-answered transition of the relativized counting simulator. -/
private def countSimStep {α : Type} {k : ℕ} {State : Type}
    (enc : α ↪ List Bool) (machineV : MultiTapePTM k Bool State Unit)
    (p : CountSimConfig α k State × Bool) : CountSimConfig α k State :=
  let st := p.1
  match st.verif with
  | none =>
    if st.remaining = 0 then st
    else
      ⟨st.input, st.remaining, st.witness, st.acc,
        some (FiniteConfig.init machineV.initial (encProd enc encBits (st.input, st.witness)))⟩
  | some cfg =>
    if cfg.tapes.state.isNone then
      ⟨st.input, st.remaining - 1, increment st.witness,
        st.acc + if cfg.tapes.output.headD false then 1 else 0, none⟩
    else
      ⟨st.input, st.remaining, st.witness, st.acc, some (machineV.replyStep cfg p.2)⟩

/-! ### Polynomial-time certificates for the counting operations -/

/-- `countSimInit` is polynomial-time for a polynomial-time unary witness length `r`. -/
private lemma countSimInit_polyTime {α : Type} {k : ℕ} {State : Type} [Finite State]
    {enc : α ↪ List Bool} {r : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (countSimInit (k := k) (State := State) r) enc
      (encCountSimConfig enc) := by
  have _ := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate hr (.const false))
  realize_ppt [countSimInit]

/-- `countSimDone`, `countSimQuery`, and postprocessing `(st.input, st.acc)` are polynomial-time. -/
private lemma countSimObs_polyTime {α β : Type} {k : ℕ} {State : Type} [Finite State]
    {enc : α ↪ List Bool} {output : β ↪ List Bool}
    (machineV : MultiTapePTM k Bool State Unit)
    {post : α × ℕ → β} (hpost : ComputableInPolyTime post (encProd enc encNat) output) :
    ComputableInPolyTime (countSimDone (α := α) (k := k) (State := State))
      (encCountSimConfig enc) encBool ∧
    ComputableInPolyTime (countSimQuery (α := α) machineV) (encCountSimConfig enc) encBits ∧
    ComputableInPolyTime (fun st : CountSimConfig α k State => output (post (st.input, st.acc)))
      (encCountSimConfig enc) encBits := by
  have _ := machineV.pendingRequest_pt
  have _ : ComputableInPolyTime (fun p : α × ℕ => output (post p))
      (encProd enc encNat) encBits := hpost.encoding_comp
  refine ⟨by realize_ppt [countSimDone], by realize_ppt [countSimQuery], by realize_ppt⟩

/-- `countSimStep` is polynomial-time in `(st, bit)`. -/
private lemma countSimStep_polyTime {α : Type} {k : ℕ} {State : Type} [Finite State]
    (enc : α ↪ List Bool) (machineV : MultiTapePTM k Bool State Unit) :
    ComputableInPolyTime (countSimStep enc machineV)
      (encProd (encCountSimConfig enc) encBool) (encCountSimConfig enc) := by
  have _ := machineV.replyStep_pt
  have _ := ComputableInPolyTime.increment
  have _ : ComputableInPolyTime (Option.isNone (α := State))
      (encFinite (Option State)) encBool := .of_finite _
  have _ : ComputableInPolyTime (encProd enc encBits) (encProd enc encBits) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  realize_ppt [countSimStep]

/-! ### Exact counting simulation invariants -/

/-- Evaluating one certificate `w` advances `(a, w, acc)` by one `acceptCountStep V`, decrements
`remaining`, and visits only reachable configurations of `machineV` on `(a, w)`. -/
private lemma countSimStep_one_witness {α : Type} {k : ℕ} {State : Type}
    {A : Set (List Bool)} (enc : α ↪ List Bool)
    (machineV : MultiTapePTM k Bool State Unit)
    (a : α) (m : ℕ) (w : List Bool) (acc : ℕ) {T_V : ℕ} {b : Bool}
    (hV_live : ∀ j < T_V, ((machineV.answerStep (languageOracle A))^[j]
      (FiniteConfig.init machineV.initial (encProd enc encBits (a, w)))).tapes.state ≠ none)
    (hV_halt : ((machineV.answerStep (languageOracle A))^[T_V]
      (FiniteConfig.init machineV.initial (encProd enc encBits (a, w)))).tapes.state = none)
    (hV_out : ((machineV.answerStep (languageOracle A))^[T_V]
      (FiniteConfig.init machineV.initial (encProd enc encBits (a, w)))).tapes.output = [b]) :
    let step := oracleLoopStep A countSimDone (countSimQuery machineV) (countSimStep enc machineV)
    let st₀ : CountSimConfig α k State := ⟨a, m + 1, w, acc, none⟩
    step^[T_V + 2] st₀ = ⟨a, m, increment w, acc + if b then 1 else 0, none⟩ ∧
    ∀ t ≤ T_V + 1,
      (step^[t] st₀).input = a ∧
      (step^[t] st₀).remaining = m + 1 ∧
      (step^[t] st₀).witness = w ∧
      (step^[t] st₀).acc = acc ∧
      ((step^[t] st₀).verif = none ∨
        ∃ j ≤ T_V, (step^[t] st₀).verif = some ((machineV.answerStep (languageOracle A))^[j]
          (FiniteConfig.init machineV.initial (encProd enc encBits (a, w))))) := by
  classical
  dsimp only
  set cfg₀ := FiniteConfig.init machineV.initial (encProd enc encBits (a, w))
  set vStep := machineV.answerStep (languageOracle A)
  set step := oracleLoopStep A countSimDone (countSimQuery machineV) (countSimStep enc machineV)
  set st₀ : CountSimConfig α k State := ⟨a, m + 1, w, acc, none⟩
  have horacle : languageOracle (Operation := Unit) A = fun q => [decide (q.2 ∈ A)] :=
    funext (languageOracle_apply A)
  have hrun : ∀ j ≤ T_V, step^[j + 1] st₀ = ⟨a, m + 1, w, acc, some (vStep^[j] cfg₀)⟩ := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, step, st₀,
        oracleLoopStep, countSimDone, countSimStep, Option.isNone_none, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, cfg₀]
    | succ j ih =>
      rw [show j + 1 + 1 = (j + 1) + 1 from rfl, Function.iterate_succ_apply',
        ih (Nat.le_of_succ_le hj)]
      have hlive : (vStep^[j] cfg₀).tapes.state.isNone = false :=
        Option.isNone_eq_false_iff.mpr (Option.ne_none_iff_isSome.mp
          (hV_live j (Nat.lt_of_succ_le hj)))
      dsimp only [step, oracleLoopStep, countSimDone, countSimQuery, countSimStep]
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlive]
      rw [Function.iterate_succ_apply',
        show vStep (vStep^[j] cfg₀) = machineV.replyStep (vStep^[j] cfg₀)
          (decide (machineV.pendingRequest (vStep^[j] cfg₀) ∈ A)) by
            simpa only [vStep, horacle] using
              (machineV.replyStep_pendingRequest (fun u => decide (u ∈ A)) (vStep^[j] cfg₀)).symm]
      congr 2
  constructor
  · rw [show T_V + 2 = (T_V + 1) + 1 from rfl, Function.iterate_succ_apply', hrun T_V le_rfl]
    dsimp only [step, oracleLoopStep, countSimDone, countSimStep]
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hV_halt,
      Option.isNone_none, Nat.add_sub_cancel, hV_out, List.headD_cons]
  · intro t ht
    cases t with
    | zero => exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    | succ j =>
      rw [hrun j (Nat.le_of_succ_le_succ ht)]
      exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨j, Nat.le_of_succ_le_succ ht, rfl⟩⟩

/-- After `j ≤ 2 ^ r a` certificate rounds, the counting simulator matches `(acceptCountStep V)^[j]`
and keeps every intermediate state's fields and active verifier configuration bounded. -/
private lemma countSimStep_run_witnesses {α : Type} {k : ℕ} {State : Type}
    {A : Set (List Bool)} (enc : α ↪ List Bool)
    (machineV : MultiTapePTM k Bool State Unit) (V : α × List Bool → Bool) (r : α → ℕ)
    (hV_dec : ∀ a w, ∃ T_V,
      ((machineV.answerStep (languageOracle A))^[T_V]
        (FiniteConfig.init machineV.initial (encProd enc encBits (a, w)))).tapes.state = none ∧
      ((machineV.answerStep (languageOracle A))^[T_V]
        (FiniteConfig.init machineV.initial (encProd enc encBits (a, w)))).tapes.output =
          [V (a, w)])
    (a : α) {j : ℕ} (hj : j ≤ 2 ^ r a) :
    let step := oracleLoopStep A countSimDone (countSimQuery machineV) (countSimStep enc machineV)
    let st₀ : CountSimConfig α k State := countSimInit r a
    let streamed := (acceptCountStep V)^[j] (a, List.replicate (r a) false, 0)
    ∃ N,
      step^[N] st₀ = ⟨a, 2 ^ r a - j, streamed.2.1, streamed.2.2, none⟩ ∧
      ∀ t ≤ N,
        (step^[t] st₀).input = a ∧
        (step^[t] st₀).remaining ≤ 2 ^ r a ∧
        (step^[t] st₀).witness.length = r a ∧
        (step^[t] st₀).acc ≤ 2 ^ r a ∧
        ((step^[t] st₀).verif = none ∨
          ∃ u, (step^[t] st₀).verif = some ((machineV.answerStep (languageOracle A))^[u]
            (FiniteConfig.init machineV.initial
              (encProd enc encBits (a, (step^[t] st₀).witness))))) := by
  classical
  dsimp only
  set step := oracleLoopStep A countSimDone (countSimQuery machineV) (countSimStep enc machineV)
  set st₀ : CountSimConfig α k State := countSimInit r a
  have hstream : ∀ m, ∃ w acc,
      (acceptCountStep V)^[m] (a, List.replicate (r a) false, 0) = (a, w, acc) ∧
        w.length = r a ∧ acc ≤ m := fun m => by
    induction m with
    | zero => exact ⟨_, 0, rfl, List.length_replicate, le_rfl⟩
    | succ m ih =>
      obtain ⟨w, acc, hs, hl, ha⟩ := ih
      refine ⟨increment w, acc + if V (a, w) then 1 else 0,
        (Function.iterate_succ_apply' _ _ _).trans (congrArg (acceptCountStep V) hs),
        (Cslib.BitString.length_increment w).trans hl, by split_ifs <;> omega⟩
  induction j with
  | zero =>
    refine ⟨0, by simp only [Function.iterate_zero, id_eq, Nat.sub_zero, st₀, countSimInit], ?_⟩
    intro t ht; rw [Nat.eq_zero_of_le_zero ht]
    exact ⟨rfl, le_rfl, List.length_replicate, Nat.zero_le _, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨N, hN, hbound⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨w, acc, hs, hs2, hs3⟩ := hstream j
    simp only [hs] at hN
    have hrem_eq : 2 ^ r a - j = (2 ^ r a - (j + 1)) + 1 := by omega
    obtain ⟨T_raw, hraw_halt, hraw_out⟩ := hV_dec a w
    obtain ⟨T_V, hV_live, hV_halt, hV_out⟩ :=
      machineV.exists_minimal_halt_answerStep (languageOracle A) hraw_halt hraw_out
    obtain ⟨hone_end, hone_mid⟩ := countSimStep_one_witness (k := k) (State := State)
      enc machineV a (2 ^ r a - (j + 1)) w acc hV_live hV_halt hV_out
    have hend : step^[N + (T_V + 2)] st₀ =
        ⟨a, 2 ^ r a - (j + 1), increment w, acc + if V (a, w) then 1 else 0, none⟩ := by
      rw [Nat.add_comm, Function.iterate_add_apply, hN, hrem_eq]; exact hone_end
    refine ⟨N + (T_V + 2), by rw [Function.iterate_succ_apply', hs]; exact hend, fun t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · by_cases htN : t ≤ N
      · exact hbound t htN
      · have hstep_t : step^[t] st₀ = step^[t - N] ⟨a, 2 ^ r a - (j + 1) + 1, w, acc, none⟩ := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_ge htN)]
          rw [Function.iterate_add_apply, hN, hrem_eq]
        obtain ⟨hi, hr', hw', ha', hv'⟩ := hone_mid (t - N) (by omega)
        rw [hstep_t]
        refine ⟨hi, hr'.trans_le (by omega), (congrArg List.length hw').trans hs2,
          ha'.trans_le (by omega),
          hv'.elim Or.inl fun ⟨u, _, hsome⟩ => Or.inr ⟨u, by rw [hw']; exact hsome⟩⟩
    · rw [hend]
      exact ⟨rfl, Nat.sub_le _ _, (Cslib.BitString.length_increment w).trans hs2,
        by dsimp only; split_ifs <;> omega, Or.inl rfl⟩

/-! ### Public relativized counting theorem -/

public section

/-- Evaluate any polynomial-time postprocessing of `acceptCount V a (r a)` within
`ComputableInPolySpaceWithOracle A`, for any verifier `V` computable in polynomial space relative
to `A` and polynomial-time unary witness length `r`. -/
theorem computableInPolySpaceWithOracle_acceptCount_map {α β : Type} {A : Set (List Bool)}
    {enc : α ↪ List Bool} {output : β ↪ List Bool}
    {V : α × List Bool → Bool} {r : α → ℕ} {post : α × ℕ → β}
    (hV : ComputableInPolySpaceWithOracle A V (encProd enc encBits) encBool)
    (hr : ComputableInPolyTime r enc encUnary)
    (hpost : ComputableInPolyTime post (encProd enc encNat) output) :
    ComputableInPolySpaceWithOracle A (fun a => post (a, acceptCount V a (r a))) enc output := by
  obtain ⟨k, State, hfin, machineV, S_V, hS_V, hV_run⟩ := hV
  let _ : Finite State := hfin
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_of_polySpaceWithOracle machineV (languageOracle A) S_V
    (fun p => encBool (V p)) hV_run
  obtain ⟨c_V, d_V, hS_V_le⟩ := hS_V.exists_le
  let W : α → ℕ := fun a => 2 * (enc a).length + 1 + r a
  let B_ver : α → ℕ := fun a => cf * (W a + c_V * (W a + 1) ^ d_V + 1)
  let B : α → ℕ := fun a => 2 * (enc a).length + 6 * r a + B_ver a + 9
  obtain ⟨hdone_pt, hquery_pt, hextract_pt⟩ := countSimObs_polyTime machineV hpost
  refine ComputableInPolySpaceWithOracle.of_polyTime_oracleLoop
    (encS := encCountSimConfig enc)
    (init := countSimInit (k := k) (State := State) r)
    (done := countSimDone (α := α) (k := k) (State := State))
    (queryWord := countSimQuery (α := α) machineV)
    (step := countSimStep enc machineV)
    (extract := fun st : CountSimConfig α k State => output (post (st.input, st.acc)))
    (B := B)
    (countSimInit_polyTime hr) hdone_pt hquery_pt (countSimStep_polyTime enc machineV) hextract_pt
    (by growth_poly) fun a => ?_
  obtain ⟨N, hN, hbound⟩ := countSimStep_run_witnesses (k := k) (State := State) enc machineV V r
    (fun a' w => (hV_run (a', w)).1) a (j := 2 ^ r a) le_rfl
  rw [Nat.sub_self] at hN
  refine ⟨N, by simp only [hN, countSimDone, Option.isNone_none, decide_true, Bool.and_self],
    by simp only [hN, ← streamAcceptCount_eq_acceptCount V a (r a), streamAcceptCount],
    fun t ht => ?_⟩
  obtain ⟨hin, hrem, hwlen, hacc, hver⟩ := hbound t ht
  have hrem_len := length_encNat_le_of_le_two_pow hrem
  have hacc_len := length_encNat_le_of_le_two_pow hacc
  have hver_len : (encSilentOption encFiniteConfig
      ((oracleLoopStep A countSimDone (countSimQuery machineV)
        (countSimStep enc machineV))^[t] (countSimInit r a)).verif).length ≤ B_ver a + 1 := by
    rcases hver with hnone | ⟨u, hsome⟩
    · rw [hnone, encSilentOption_none]; exact Nat.zero_le _
    · rw [hsome, encSilentOption_some, List.length_cons]
      have hpair_len : (encProd enc encBits (a, ((oracleLoopStep A countSimDone
          (countSimQuery machineV) (countSimStep enc machineV))^[t]
          (countSimInit r a)).witness)).length = W a := by
        enc_len [hwlen, W]
      refine Nat.succ_le_succ ((hcf (a, _) u).trans ?_)
      have hS_bound := hpair_len ▸ hS_V_le (a, _)
      rw [hpair_len]
      exact Nat.mul_le_mul_left cf (Nat.add_le_add_right (Nat.add_le_add_left hS_bound _) 1)
  enc_len [encCountSimConfig_apply, hin, hwlen, B]

end

end Cslib.Complexity
