/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile.Collapse
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import Mathlib.Data.List.GetD

/-!
# Prefix expansion, threshold substitution, and `SYM ∘ AND_K ∘ THR` SAT

Supporting pipeline stages for the **decision (`SAT`) form** after Williams's
faster-than-brute-force algorithm for constant-depth `ACC⁰[m] ∘ THR` circuits ([Williams2014Thr],
Theorem 1.2, p. 3 and Section 2.1, pp. 10–11; conference version in STOC 2014), assembled in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT` (`exists_accThrSAT_decider`).
[Williams2014Thr], Theorem 1.2 proves the stronger **counting (`#SAT`)** theorem via `2ℓ` symmetric
`Bit_i` circuits, which remains open; this pipeline implements the decision (`SAT`) form via a
single prefix OR-expansion, serving as the SAT-algorithm step toward [MurrayWilliams2018],
Theorem 1.3 (the circuit lower bound itself remains open):

1. **Prefix OR-expansion (`ThrSAT.expandAccThr`)**: fixes the first `k = min ℓ c.1` inputs in all
   `N = 2 ^ k` ways, absorbing each prefix into the bottom threshold gates' thresholds via
   `IntLTF.hardwirePrefix` and forming `N` disjoint-input copies of the top `ACC⁰[m]` circuit
   combined by a single top-level OR gate.
2. **Fan-in bound and threshold substitution (`ThrSAT.compileSymAndFixed_fanIn_le`,
   `ThrSAT.substBottomLTFs`, `ThrSAT.accThrCompiled`)**: bounds the AND fan-in of
   `compileSymAndFixed`, substitutes the hardwired bottom threshold gates into each positive
   bit-mask AND gate in polynomial time, and certifies the full three-stage compiler on native
   multi-tape Turing machines (`ThrSAT.computableInO_accThrCompiled`).
3. **`SYM ∘ AND_K ∘ THR` satisfiability (`ThrSAT.symAndThrSAT`)**: combines
   `computableInO_symAndThrCountList` (`SymAnd.ACC0.ThrEval`) with streaming evaluation of
   `SymOutParam.eval` (`ThrSAT.computableInO_symAndThrSAT`), together with the exact compiled SAT
   equivalence (`ThrSAT.symAndThrSAT_eq_true_iff`, `ThrSAT.symAndThrSAT_accThrCompiled_iff`) and
   polynomial-time `MOD_0 → OR` normalization (`ThrSAT.modZeroToModOne`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.BotHalf`, `.ExpandedAccThr`, `.expandAccThr`: remaining
  arity, expanded bottom threshold layer, and expanded top circuit carried across compilation.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.substBottomLTFs`, `.accThrCompiled`: threshold substitution
  and the full three-stage `AccThrCircuit` → `SYM ∘ AND_K ∘ THR` compiler.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.symAndThrSAT`: satisfiability of a
  `(SymAndThrInstance, SymOutParam)` pair.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.modZeroToModOne`: arity- and depth-preserving replacement
  of `MOD_0` gates by unbounded `OR` gates.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.compileSymAndFixed_fanIn_le`: AND fan-in bound of
  `compileSymAndFixed`.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.computableInO_accThrCompiled`: multi-tape TM complexity of
  the composed three-stage compiler.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.symAndThrSAT_eq_true_iff`: exact satisfiability
  characterization of `symAndThrSAT`.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.computableInO_symAndThrSAT`: multi-tape TM complexity of
  `symAndThrSAT`.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.symAndThrSAT_accThrCompiled_iff`: exact satisfiability
  equivalence for the compiled `SYM ∘ AND_K ∘ THR` instance.
* `Cslib.Circuits.Boolean.SymAnd.ThrSAT.polyTime_modZeroToModOne`: polynomial-time `MOD_0 → OR`
  normalization without increasing encoding length.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Theorem 1.2, p. 3 and Section 2.1, pp. 10–11][Williams2014Thr]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrSAT

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### 1. Prefix hardwiring and OR-expansion for `AccThrCircuit` -/

/-- Prefix assignment to `Fin n` setting bits `< k` from `a` and bits `≥ k` from `x`. -/
private def assignPrefix (k n a : ℕ) (x : BitString (n - k)) : BitString n :=
  fun i => if hi : i.val < k then a.testBit i.val else x ⟨i.val - k, by omega⟩

/-- Hardwire the first `k` inputs of a serialized threshold gate `L` to the binary digits of `a` by
dropping the first `k` weights and subtracting the active prefix weight sum from the threshold. -/
private def hardwirePrefixCode (k a : ℕ) (L : IntLTFCode) : IntLTFCode :=
  ⟨L.weights.drop k,
    L.threshold -
      (((L.weights.take k).zip (Nat.bits a)).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum⟩

/-- Expand a list of bottom threshold gate codes over all `N` prefix assignments `0, …, N - 1`. -/
private def botOrExpand (k N : ℕ) (bot : List IntLTFCode) : List IntLTFCode :=
  (List.range N).flatMap fun a => bot.map (hardwirePrefixCode k a)

/-- Disjoint-input OR-expansion of a single-output `Unbounded.extSignature` circuit over `N`
copies: `N` parallel copies via `Circuit.replicate` combined by a single top-level OR gate. -/
private def topOrExpand (N : ℕ) {b : ℕ} (C : Circuit Unbounded.extSignature b 1) :
    Circuit Unbounded.extSignature (N * b) 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or N))
    fun j => finProdFinEquiv (j, (0 : Fin 1))).comp (C.replicate N)

private theorem size_topOrExpand (N : ℕ) {b : ℕ} (C : Circuit Unbounded.extSignature b 1) :
    (topOrExpand N C).size = 1 + N * C.size := by
  simp only [topOrExpand, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_replicate]
  omega

private theorem depth_topOrExpand_le (N : ℕ) {b : ℕ} (C : Circuit Unbounded.extSignature b 1) :
    (topOrExpand N C).depth ≤ C.depth + 1 :=
  (Circuit.depth_comp_le _ _).trans <| by
    rw [Circuit.depth_oneGate, Nat.add_comm 1]
    exact Nat.add_le_add_right (C.depth_replicate_le N) 1

private theorem eval_topOrExpand_iff {g : ∀ k, BitString k → Bool} (N : ℕ) {b : ℕ}
    (C : Circuit Unbounded.extSignature b 1) (v : BitString (N * b)) :
    (topOrExpand N C).eval (Unbounded.extInterpretation g) v 0 = true ↔
      ∃ a : Fin N, C.eval (Unbounded.extInterpretation g) (BitString.block v a) 0 = true := by
  simp only [topOrExpand, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_replicate_apply,
    Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_true_eq]

private theorem sum_zip_bits_aux : ∀ (ws : List ℤ) (bs : List Bool) (k : ℕ),
    ws.length ≤ k → bs.length ≤ k →
    ((ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum =
      ∑ i : Fin k, if bs.getD i.val false then ws.getD i.val 0 else 0
  | [], _, _, _, _ => by simp
  | _, [], _, _, _ => by simp
  | _ :: _, _ :: _, 0, hw, _ => by simp at hw
  | w :: ws, b :: bs, k + 1, hw, hb => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
      sum_zip_bits_aux ws bs k (by simpa using hw) (by simpa using hb)]
    simp

private theorem hardwirePrefixCode_eq_code_hardwirePrefix {k m a : ℕ} (ha : a < 2 ^ k)
    (g : IntLTF (k + m)) :
    hardwirePrefixCode k a g.code = (g.hardwirePrefix fun i => a.testBit i.val).code := by
  have hbits : (Nat.bits a).length ≤ k := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr ha
  refine congrArg₂ IntLTFCode.mk ?_ (congrArg (g.threshold - ·) ?_)
  · refine List.ext_getElem (by simp [IntLTF.code]) fun i h₁ h₂ => ?_
    simp [IntLTF.code, IntLTF.hardwirePrefix]
  · rw [sum_zip_bits_aux _ _ k (List.length_take_le k _) hbits]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < (g.code.weights.take k).length := by simp [IntLTF.code, i.isLt]
    rw [BinarySub.bits_getD, List.getD_eq_getElem _ _ hi]
    simp only [IntLTF.code, List.getElem_take, List.getElem_ofFn]
    rfl

private theorem evalIntLTFCode_hardwirePrefixCode {n k a : ℕ} (hk : k ≤ n) (ha : a < 2 ^ k)
    (g : IntLTF n) (x : BitString (n - k)) :
    evalIntLTFCode (n - k) (hardwirePrefixCode k a g.code) x =
      g.eval (assignPrefix k n a x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : k + m - k = m := Nat.add_sub_cancel_left k m
  have hcast : ∀ {r : ℕ} (h : r = m) (v : BitString r),
      evalIntLTFCode r (hardwirePrefixCode k a g.code) v =
        evalIntLTFCode m (hardwirePrefixCode k a g.code) (h ▸ v) := by
    rintro _ rfl _
    rfl
  have hcast_app : ∀ {r : ℕ} (h : r = m) (v : BitString r) (j : ℕ) (hj : j < m),
      (h ▸ v : BitString m) ⟨j, hj⟩ = v ⟨j, h.symm ▸ hj⟩ := by
    rintro _ rfl _ _ _
    rfl
  rw [hcast hsub x, hardwirePrefixCode_eq_code_hardwirePrefix ha g, evalIntLTFCode_code,
    IntLTF.eval_hardwirePrefix]
  refine congrArg g.eval (funext fun i => ?_)
  unfold assignPrefix
  split_ifs with hi
  · exact (congrArg (Fin.append _ (hsub ▸ x)) (Fin.ext rfl : i = Fin.castAdd m ⟨i.val, hi⟩)).trans
      (Fin.append_left _ _ ⟨i.val, hi⟩)
  · have hidx : i = Fin.natAdd k ⟨i.val - k, by omega⟩ := Fin.ext (by simp; omega)
    exact ((congrArg (Fin.append _ (hsub ▸ x)) hidx).trans
      (Fin.append_right _ _ ⟨i.val - k, by omega⟩)).trans (hcast_app hsub x (i.val - k) (by omega))

private theorem length_botOrExpand (k N : ℕ) (bot : List IntLTFCode) :
    (botOrExpand k N bot).length = N * bot.length := by
  simp [botOrExpand, List.length_flatMap, List.sum_replicate]

private theorem getElem_botOrExpand {k N : ℕ} {bot : List IntLTFCode}
    {a j : ℕ} (ha : a < N) (hj : j < bot.length)
    (hidx : a * bot.length + j < (botOrExpand k N bot).length) :
    (botOrExpand k N bot)[a * bot.length + j]'hidx = hardwirePrefixCode k a (bot[j]'hj) := by
  induction N with
  | zero => exact absurd ha (Nat.not_lt_zero _)
  | succ m ih =>
    have hsplit : botOrExpand k (m + 1) bot =
        botOrExpand k m bot ++ bot.map (hardwirePrefixCode k m) := by
      simp only [botOrExpand, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : (botOrExpand k m bot).length = m * bot.length := length_botOrExpand k m bot
    by_cases hlt : a < m
    · have hleft : a * bot.length + j < (botOrExpand k m bot).length := by
        rw [hlen]
        exact (Nat.add_lt_add_left hj _).trans_le
          ((Nat.succ_mul a _).symm.le.trans (Nat.mul_le_mul_right _ hlt))
      simp only [hsplit]
      rw [List.getElem_append_left hleft]
      exact ih hlt hleft
    · have heq : a = m := by omega
      subst heq
      have hge : (botOrExpand k a bot).length ≤ a * bot.length + j := by rw [hlen]; omega
      simp only [hsplit]
      rw [List.getElem_append_right hge]
      simp [hlen, List.getElem_map]

private theorem weightBits_hardwirePrefixCode_le {n k a : ℕ} (hk : k ≤ n) (ha : a < 2 ^ k)
    (g : IntLTF n) :
    let L := hardwirePrefixCode k a g.code
    L.threshold.natAbs.size + 1 ≤ g.maxWeightBits + (k + 1).size ∧
      ∀ w ∈ L.weights, w.natAbs.size + 1 ≤ g.maxWeightBits + (k + 1).size := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [hardwirePrefixCode_eq_code_hardwirePrefix ha g]
  set g' := g.hardwirePrefix fun i => a.testBit i.val
  have hmax : g'.maxWeightBits ≤ g.maxWeightBits + (k + 1).size :=
    g.maxWeightBits_hardwirePrefix_le _
  have hth : g'.threshold.natAbs.size + 1 ≤ g'.maxWeightBits := by
    simpa only [length_encIntBin] using g'.length_encIntBin_threshold_le
  refine ⟨hth.trans hmax, fun w hw => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  have hwi : (g'.weights i).natAbs.size + 1 ≤ g'.maxWeightBits := by
    simpa only [length_encIntBin] using g'.length_encIntBin_weight_le i
  exact hwi.trans hmax

/-- Bottom half carried across top-circuit compilation: remaining input arity `n'` and the
`2 ^ k * bottomCount` hardwired bottom threshold gate codes. -/
structure BotHalf where
  /-- Remaining number of unfixed Boolean inputs `c.1 - min ℓ c.1`. -/
  n' : ℕ
  /-- Hardwired bottom integer threshold gate codes across all `2 ^ k` prefixes. -/
  bot : List IntLTFCode

private enc_structure encBotHalf : BotHalf where
  n' : encUnary, bot : (encList encIntLTFCode)

/-- Prefix-expanded `ACC⁰ ∘ THR` instance: hardwired bottom threshold layer paired with the
disjoint-input OR-expanded top `ACC⁰` circuit. -/
structure ExpandedAccThr where
  /-- Remaining arity and hardwired bottom integer threshold gates. -/
  botHalf : BotHalf
  /-- Replicated single-output top `ACC⁰` circuit with a top-level OR gate. -/
  top : Σ b', Circuit Unbounded.extSignature b' 1

private enc_structure encExpandedAccThr : ExpandedAccThr where
  botHalf : encBotHalf, top : (Unbounded.encExtCircuit 1)

/-- Prefix-expanded `ACC⁰ ∘ THR` instance: hardwired bottom threshold layer paired with the
disjoint-input OR-expanded top `ACC⁰[m]` circuit. -/
def expandAccThr (ℓ : ℕ) (c : Σ n, AccThrCircuit n 1) : ExpandedAccThr :=
  let k := min ℓ c.1
  let N := 2 ^ k
  ⟨⟨c.1 - k, botOrExpand k N c.2.code.bottom⟩, ⟨N * c.2.bottomCount, topOrExpand N c.2.top⟩⟩

/-- Remaining input arity of `expandAccThr ℓ c`. -/
theorem expandAccThr_n' (ℓ : ℕ) (c : Σ n, AccThrCircuit n 1) :
    (expandAccThr ℓ c).botHalf.n' = c.1 - min ℓ c.1 := by rfl

/-- Input arity plus gate count of the expanded top circuit of `expandAccThr ℓ c`. -/
theorem expandAccThr_top_sum (ℓ : ℕ) (c : Σ n, AccThrCircuit n 1) :
    (expandAccThr ℓ c).top.1 + (expandAccThr ℓ c).top.2.size =
      2 ^ min ℓ c.1 * c.2.size + 1 := by
  dsimp only [expandAccThr]
  rw [size_topOrExpand, AccThrCircuit.size, Nat.mul_add]
  omega

private theorem expandAccThr_top_depth_le (ℓ : ℕ) (c : Σ n, AccThrCircuit n 1) :
    (expandAccThr ℓ c).top.2.depth ≤ c.2.topDepth + 1 :=
  depth_topOrExpand_le _ _

/-- The expanded bottom threshold list length matches the expanded top circuit's input arity. -/
theorem expandAccThr_bot_length (ℓ : ℕ) (c : Σ n, AccThrCircuit n 1) :
    (expandAccThr ℓ c).botHalf.bot.length = (expandAccThr ℓ c).top.1 := by
  simp only [expandAccThr, length_botOrExpand, AccThrCircuit.code, List.length_ofFn]

private theorem eval_expandAccThr_top_iff {g : ∀ k, BitString k → Bool} (ℓ : ℕ)
    (c : Σ n, AccThrCircuit n 1) (x : BitString (c.1 - min ℓ c.1)) :
    (expandAccThr ℓ c).top.2.eval (Unbounded.extInterpretation g)
        (fun i => evalIntLTFCode (c.1 - min ℓ c.1)
          ((expandAccThr ℓ c).botHalf.bot[i.val]'(by rw [expandAccThr_bot_length]; exact i.isLt))
          x) 0 =
        true ↔
      ∃ a : Fin (2 ^ min ℓ c.1),
        c.2.top.eval (Unbounded.extInterpretation g)
          (fun j => (c.2.bottom j).eval (assignPrefix (min ℓ c.1) c.1 a.val x)) 0 = true := by
  dsimp only [expandAccThr]
  rw [eval_topOrExpand_iff]
  refine exists_congr fun a => Iff.of_eq <| congrArg
    (fun v => c.2.top.eval (Unbounded.extInterpretation g) v 0 = true) (funext fun j => ?_)
  simp only [BitString.block_apply]
  have hbl : c.2.code.bottom.length = c.2.bottomCount := List.length_ofFn
  have hidx_eq : (finProdFinEquiv (a, j)).val = a.val * c.2.code.bottom.length + j.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hbl]
    rw [Nat.add_comm, Nat.mul_comm]
  have hget : (botOrExpand (min ℓ c.1) (2 ^ min ℓ c.1) c.2.code.bottom)[
        (finProdFinEquiv (a, j)).val]'(by
          rw [length_botOrExpand, hbl]
          exact (finProdFinEquiv (a, j)).isLt) =
      hardwirePrefixCode (min ℓ c.1) a.val (c.2.bottom j).code := by
    have hlt_exp : a.val * c.2.code.bottom.length + j.val <
        (botOrExpand (min ℓ c.1) (2 ^ min ℓ c.1) c.2.code.bottom).length := by
      rw [← hidx_eq, length_botOrExpand, hbl]
      exact (finProdFinEquiv (a, j)).isLt
    simpa only [hidx_eq, AccThrCircuit.code, List.getElem_ofFn] using
      getElem_botOrExpand (k := min ℓ c.1) (N := 2 ^ min ℓ c.1) (bot := c.2.code.bottom)
        a.isLt (hbl.symm ▸ j.isLt) hlt_exp
  exact (congrArg (fun L => evalIntLTFCode (c.1 - min ℓ c.1) L x) hget).trans
    (evalIntLTFCode_hardwirePrefixCode (Nat.min_le_right ℓ c.1) a.isLt (c.2.bottom j) x)

/-- Weight-length and bit-width bounds on every hardwired threshold gate of `expandAccThr ℓ c`. -/
theorem expandAccThr_bot_bounds (ℓ : ℕ) (c : Σ n, AccThrCircuit n 1) :
    ∀ L ∈ (expandAccThr ℓ c).botHalf.bot,
      L.weights.length = (expandAccThr ℓ c).botHalf.n' ∧
      L.threshold.natAbs.size + 1 ≤ c.2.maxWeightBits + (min ℓ c.1 + 1).size ∧
      ∀ w ∈ L.weights, w.natAbs.size + 1 ≤ c.2.maxWeightBits + (min ℓ c.1 + 1).size := by
  intro L hL
  simp only [expandAccThr, botOrExpand, List.mem_flatMap, List.mem_range, List.mem_map,
    AccThrCircuit.code, List.mem_ofFn] at hL
  obtain ⟨a, ha, _, ⟨j, rfl⟩, rfl⟩ := hL
  obtain ⟨ht, hw⟩ :=
    weightBits_hardwirePrefixCode_le (Nat.min_le_right ℓ c.1) ha (c.2.bottom j)
  have hj := c.2.maxWeightBits_bottom_le j
  refine ⟨by simp [hardwirePrefixCode, IntLTF.code, expandAccThr], by omega,
    fun w hmw => (hw w hmw).trans (by omega)⟩

private theorem polyTime_accThr_pair :
    ComputableInPolyTime (fun c : Σ n, AccThrCircuit n 1 => (c.1, c.2.code))
      (encAccThrCircuit 1) (encProd encUnary encAccThrCode) :=
  ComputableInPolyTime.of_eq fun c => encAccThrCircuit_apply c

/-- Reading the unary input arity `c.1` from `encAccThrCircuit 1` is polynomial-time. -/
theorem polyTime_accThr_n :
    ComputableInPolyTime (fun c : Σ n, AccThrCircuit n 1 => c.1)
      (encAccThrCircuit 1) encUnary :=
  polyTime_accThr_pair.fst'

private theorem polyTime_accThr_code {α : Type} {encIn : α ↪ List Bool}
    {f : α → Σ n, AccThrCircuit n 1}
    (hf : ComputableInPolyTime f encIn (encAccThrCircuit 1)) :
    ComputableInPolyTime (fun x => (f x).2.code) encIn encAccThrCode :=
  polyTime_accThr_pair.snd'.comp hf

section ExpandPolyTime

open ComputableInPolyTime

private theorem polyTime_accThr_topCode :
    ComputableInPolyTime (fun c : Σ n, AccThrCircuit n 1 => c.2.code.top)
      (encAccThrCircuit 1) (Circuit.encCode Unbounded.encExtOp) :=
  encAccThrCode_top_polyTime polyTime_accThr_pair.snd'

/-- Extracting the top `Unbounded.extSignature` circuit from `encAccThrCircuit 1` is
polynomial-time. -/
theorem polyTime_accThr_topCircuit :
    ComputableInPolyTime
      (fun c : Σ n, AccThrCircuit n 1 => (⟨c.2.bottomCount, c.2.top⟩ :
        Σ b, Circuit Unbounded.extSignature b 1))
      (encAccThrCircuit 1) (Unbounded.encExtCircuit 1) :=
  (((length_list _).comp (encAccThrCode_bottom_polyTime polyTime_accThr_pair.snd')).prod
    polyTime_accThr_topCode).of_enc_eq fun c => by
      rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
      simp [AccThrCircuit.code]

private structure ExpandArgs where
  circ : Σ n, AccThrCircuit n 1
  k : ℕ
  N : ℕ

private enc_structure encExpandArgs : ExpandArgs where
  circ : (encAccThrCircuit 1), k : encUnary, N : encUnary

private theorem polyTime_hardwirePrefixCode {α : Type} {encIn : α ↪ List Bool}
    {k a : α → ℕ} {L : α → IntLTFCode}
    (hk : ComputableInPolyTime k encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime L encIn encIntLTFCode) :
    ComputableInPolyTime (fun x => hardwirePrefixCode (k x) (a x) (L x))
      encIn encIntLTFCode := by
  have hw := encIntLTFCode_weights_polyTime hL
  have hzip := (zip encIntBin encBool).comp
    ((listTakeWithInput hw hk).prod (bitsToList.comp (natBits.comp (unary_to_binary.comp ha))))
  exact encIntLTFCode_mk_polyTime (listDropWithInput hw hk)
    (intBin_sub' (encIntLTFCode_threshold_polyTime hL)
      (intBin_sum.comp
        ((map (ite (snd encIntBin encBool) (fst encIntBin encBool) (const 0))).comp hzip)))

private theorem polyTime_expandArgs_botHalf :
    ComputableInPolyTime
      (fun p : ExpandArgs =>
        (⟨p.circ.1 - p.k, botOrExpand p.k p.N p.circ.2.code.bottom⟩ : BotHalf))
      encExpandArgs encBotHalf := by
  have hcirc := encExpandArgs_circ_polyTime (id' (encIn := encExpandArgs))
  have hk := encExpandArgs_k_polyTime (id' (encIn := encExpandArgs))
  have hp1 := fst encExpandArgs encUnary
  exact encBotHalf_mk_polyTime (unary_sub' (polyTime_accThr_n.comp hcirc) hk)
    (flatMapWithInput (range.comp (encExpandArgs_N_polyTime (id' (encIn := encExpandArgs))))
      (mapWithInput (encAccThrCode_bottom_polyTime (polyTime_accThr_code (hcirc.comp hp1)))
        (polyTime_hardwirePrefixCode (hk.comp (hp1.comp (fst _ _)))
          ((snd encExpandArgs encUnary).comp (fst _ _)) (snd _ _))))

private theorem polyTime_expandArgs_top :
    ComputableInPolyTime
      (fun p : ExpandArgs => (⟨p.N * p.circ.2.bottomCount, topOrExpand p.N p.circ.2.top⟩ :
        Σ b', Circuit Unbounded.extSignature b' 1))
      encExpandArgs (Unbounded.encExtCircuit 1) := by
  have hcirc := encExpandArgs_circ_polyTime (id' (encIn := encExpandArgs))
  have hN := encExpandArgs_N_polyTime (id' (encIn := encExpandArgs))
  have hbU : ComputableInPolyTime (fun p : ExpandArgs => p.circ.2.bottomCount)
      encExpandArgs encUnary :=
    ((length_list _).comp (encAccThrCode_bottom_polyTime (polyTime_accThr_code hcirc))).of_enc_eq
      fun p => by simp [AccThrCircuit.code]
  have hNb := unary_mul' hN hbU
  have hrep := Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp hbU) hN
    (encAccThrCode_top_polyTime (polyTime_accThr_code hcirc))
  have horCode : ComputableInPolyTime
      (fun p : ExpandArgs =>
        (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or p.N))
          fun j => finProdFinEquiv (j, (0 : Fin 1))).code)
      encExpandArgs (Circuit.encCode Unbounded.encExtOp) := by
    have hcode := ((ComputableInPolyTime.cons (Circuit.encGate Unbounded.encExtOp)).comp
      (((Unbounded.computableInPolyTime_extOr.comp hN).prod
        ((range.comp hN).reencodeList unary_to_binary)).prod (const []))).prod
      ((ComputableInPolyTime.cons encNat).comp ((unary_to_binary.comp hN).prod (const [])))
    exact hcode.of_enc_eq fun p => congrArg (Circuit.encCode Unbounded.encExtOp) <| by
      rw [Circuit.code_oneGate]
      refine Prod.ext (congrArg (fun l => [(Unbounded.ExtOp.ac (.or p.N), l)]) ?_) (by simp)
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp [finProdFinEquiv]
  exact (hNb.prod (Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hNb)
    horCode hrep)).of_enc_eq fun p => by
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
    rfl

private theorem polyTime_expandArgs :
    ComputableInPolyTime
      (fun p : ExpandArgs =>
        (⟨⟨p.circ.1 - p.k, botOrExpand p.k p.N p.circ.2.code.bottom⟩,
          ⟨p.N * p.circ.2.bottomCount, topOrExpand p.N p.circ.2.top⟩⟩ : ExpandedAccThr))
      encExpandArgs encExpandedAccThr :=
  encExpandedAccThr_mk_polyTime polyTime_expandArgs_botHalf polyTime_expandArgs_top

end ExpandPolyTime

private theorem computableInO_expandAccThr :
    ∃ C, ComputableInOWithOutput
      (fun p : (Σ n, AccThrCircuit n 1) × ℕ => expandAccThr p.2 p.1)
      (encProd (encAccThrCircuit 1) encUnary)
      encExpandedAccThr
      (fun p => ((encAccThrCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C)
      (fun p => ((encAccThrCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2 + 1) ^ C) := by
  let encIn := encProd (encAccThrCircuit 1) encUnary
  have hkP : ComputableInPolyTime
      (fun p : (Σ n, AccThrCircuit n 1) × ℕ => min p.2 p.1.1) encIn encUnary :=
    ComputableInPolyTime.unary_min' (.snd _ _) (polyTime_accThr_n.comp (.fst _ _))
  have hkBinP : ComputableInPolyTime
      (fun p : (Σ n, AccThrCircuit n 1) × ℕ => min p.2 p.1.1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hkP
  obtain ⟨dk, _, hkDeg⟩ := hkP.exists_degree
  obtain ⟨dkb, _, hkbDeg⟩ := hkBinP.exists_degree
  obtain ⟨dr, _, hrDeg⟩ := polyTime_expandArgs.exists_degree
  have hpow := computableInO_pow2_unary.comp hkbDeg.inO
  have hargs : ComputableInOWithOutput
      (fun p : (Σ n, AccThrCircuit n 1) × ℕ =>
        (⟨p.1, min p.2 p.1.1, 2 ^ min p.2 p.1.1⟩ : ExpandArgs))
      encIn encExpandArgs _ _ :=
    ((ComputableInOWithOutput.fst (encAccThrCircuit 1) encUnary).prod
      (hkDeg.inO.prod hpow)).of_enc_eq
      fun p => by simp only [Function.comp_apply, encExpandArgs_apply, encExpandArgsFields]
  have hcomp : ComputableInOWithOutput
      (fun p : (Σ n, AccThrCircuit n 1) × ℕ => expandAccThr p.2 p.1)
      encIn encExpandedAccThr _ _ :=
    (hrDeg.inO.comp hargs).of_enc_eq fun _ => rfl
  let B₀ : (Σ n, AccThrCircuit n 1) × ℕ → ℕ :=
    fun p => (encAccThrCircuit 1 p.1).length + 2 ^ min p.2 p.1.1 + p.2
  let C := max (max dk dkb) (max dr 3)
  have hdk : dk ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hdkb : dkb ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hdr : dr ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCne : C ≠ 0 := by omega
  have hIn : (fun p => (encIn p).length) ≼ B₀ :=
    BigOLe.of_le_linear 2 1 fun p => by
      have h2 := Nat.zero_le (2 ^ min p.2 p.1.1)
      simp only [encIn, length_encProd, encUnary_apply, List.length_replicate, B₀]
      omega
  have hArg1 : (fun p : (Σ n, AccThrCircuit n 1) × ℕ =>
      (encExpandArgs ⟨p.1, min p.2 p.1.1, 2 ^ min p.2 p.1.1⟩).length + 1) ≼ B₀ :=
    BigOLe.of_le_linear 12 1 fun p => by
      have hk := Nat.lt_two_pow_self (n := min p.2 p.1.1)
      simp only [encExpandArgs_apply, encExpandArgsFields, length_encProd, encUnary_apply,
        List.length_replicate, B₀]
      omega
  have h2k : (fun p : (Σ n, AccThrCircuit n 1) × ℕ => 2 ^ min p.2 p.1.1) ≼ B₀ :=
    BigOLe.of_le fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hkB : (fun p : (Σ n, AccThrCircuit n 1) × ℕ => min p.2 p.1.1) ≼ B₀ :=
    BigOLe.of_le fun _ =>
      Nat.lt_two_pow_self.le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hPad : (fun p : (Σ n, AccThrCircuit n 1) × ℕ =>
      (min p.2 p.1.1 + 1) * (2 ^ min p.2 p.1.1 + (min p.2 p.1.1 + 1) ^ 2)) ≼
      fun p => (B₀ p + 1) ^ C :=
    BigOLe.of_le_linear 4 0 fun p => by
      have hk := Nat.lt_two_pow_self (n := min p.2 p.1.1)
      have h1 : min p.2 p.1.1 + 1 ≤ B₀ p + 1 :=
        Nat.add_le_add_right (hk.le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))) 1
      have hsq := Nat.pow_le_pow_left h1 2
      have hB2 : B₀ p + 1 ≤ (B₀ p + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
      exact (((Nat.mul_le_mul h1 (show 2 ^ min p.2 p.1.1 + (min p.2 p.1.1 + 1) ^ 2 ≤
          2 * (B₀ p + 1) ^ 2 by
            dsimp only [B₀] at hsq hB2 ⊢
            omega)).trans_eq (by rw [Nat.mul_left_comm, ← pow_succ'])).trans
        (Nat.mul_le_mul_right _ (by decide))).trans ((Nat.mul_le_mul_left 4
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right _ _).trans (le_max_right _ _)))).trans
        (Nat.le_add_right _ 0))
  exact ⟨C, hcomp.weaken (by bigO) (by bigO)⟩

/-! ### 2. Fan-in bound for `compileSymAndFixed` and threshold substitution -/

/-- Every AND gate emitted by `compileSymAndFixed d m c` reads at most
`(2 * B₀) ^ 5 ^ (d * (m + 2))` inputs. -/
theorem compileSymAndFixed_fanIn_le (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    ∀ g ∈ (compileSymAndFixed d m c).1.gates,
      #(gateSet (compileSymAndFixed d m c).1.n g) ≤ (2 * B₀) ^ 5 ^ (d * (m + 2)) := by
  intro ℓ B₀ g hg
  set res := compileSymAndFixed d m c
  have hN : c.1 + c.2.size < 2 ^ ℓ := Nat.lt_pow_succ_log_self one_lt_two _
  obtain ⟨hLs, hT⟩ := ACC0Compile.towerS_lift_bounds_core c.2.program d hm hN
  rw [ACC0Compile.baseBound_eq] at hLs hT
  have hf : (ACC0ToSymAnd.top ℓ (Sum.inl (c.2.outputs 0) :
      ACC0ToSymAnd.Slot c.1 c.2.size m)).fanIn ≤ B₀ :=
    (ACC0ToSymAnd.fanIn_top_le _).trans (by omega)
  have hs : (ACC0ToSymAnd.top ℓ (Sum.inl (c.2.outputs 0) :
      ACC0ToSymAnd.Slot c.1 c.2.size m)).size ≤ 2 ^ B₀ := by
    rw [ACC0ToSymAnd.size_top, Cslib.BinaryField.card (by omega)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlen : ((ACC0ToSymAnd.towerS c.2.program m ℓ d).map ACC0ToSymAnd.SLayer.lift).length ≤
      d * (m + 2) := by
    rw [List.length_map, ACC0ToSymAnd.length_towerS]
    exact Nat.mul_le_mul_left d (by have := ACC0ToSymAnd.length_primes_le m; omega)
  have hcomp_fan : (ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)).fanIn ≤
      (2 * B₀) ^ 5 ^ (d * (m + 2)) :=
    (SymAnd.fanIn_restrict_le _ _).trans <|
      (SymAnd.fanIn_collapseRun_le _ _ hLs hT hf hs).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hlen))
  have hfan_eq : (res.1.toSymAnd res.2.eval).fanIn =
      (ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)).fanIn := by
    have htrans : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (S : SymAnd (Fin n₁)),
        (hn ▸ S : SymAnd (Fin n₂)).fanIn = S.fanIn := by
      rintro n _ rfl S
      rfl
    rw [← compileSymAndFixed_eq_compile d hm c, htrans]
  exact (SymAnd.card_le_fanIn (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩))).trans
    (hfan_eq ▸ hcomp_fan)

/-- Select the threshold gates from `bot` whose corresponding mask bit is `true`. -/
private def selectLTFs (bot : List IntLTFCode) (mask : List Bool) : List IntLTFCode :=
  ((bot.zip mask).filter fun p => p.2).map Prod.fst

/-- Substitute hardwired bottom threshold gates `bh.bot` into a compiled `(SymAndInstance,
SymOutParam)` pair to produce a `SymAndThrInstance` paired with the same symmetric output gate. -/
def substBottomLTFs (bh : BotHalf) (q : SymAndInstance × SymOutParam) :
    SymAndThrInstance × SymOutParam :=
  (⟨bh.n', q.1.gates.map (selectLTFs bh.bot)⟩, q.2)

/-- Input arity of `substBottomLTFs bh q`. -/
theorem substBottomLTFs_n (bh : BotHalf) (q : SymAndInstance × SymOutParam) :
    (substBottomLTFs bh q).1.n = bh.n' := by rfl

/-- Number of AND gates of `substBottomLTFs bh q`. -/
theorem substBottomLTFs_gates_length (bh : BotHalf) (q : SymAndInstance × SymOutParam) :
    (substBottomLTFs bh q).1.gates.length = q.1.gates.length := by
  exact List.length_map _

/-- Output symmetric gate parameters of `substBottomLTFs bh q`. -/
theorem substBottomLTFs_snd (bh : BotHalf) (q : SymAndInstance × SymOutParam) :
    (substBottomLTFs bh q).2 = q.2 := by rfl

private theorem mem_selectLTFs_imp {bot : List IntLTFCode} {mask : List Bool} {L : IntLTFCode}
    (hL : L ∈ selectLTFs bot mask) : L ∈ bot := by
  simp only [selectLTFs, List.mem_map, List.mem_filter] at hL
  obtain ⟨⟨L', b⟩, ⟨hzip, _⟩, rfl⟩ := hL
  exact (List.of_mem_zip hzip).1

private theorem length_selectLTFs_eq {n : ℕ} {bot : List IntLTFCode} {mask : List Bool}
    (hbot : bot.length = n) (hmask : mask.length = n) :
    (selectLTFs bot mask).length = #(gateSet n mask) := by
  have hzip_eq : bot.zip mask =
      List.ofFn fun i : Fin n => (bot[i.val]'(by omega), mask[i.val]'(by omega)) := by
    refine List.ext_getElem (by simp [hbot, hmask]) fun i hi₁ hi₂ => ?_
    simp [List.getElem_zip]
  rw [selectLTFs, List.length_map, ← List.countP_eq_length_filter, hzip_eq, List.countP_ofFn,
    gateSet]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getD_eq_getElem _ _ (by omega : i.val < mask.length)]

private theorem all_evalIntLTFCode_selectLTFs_iff {n n' : ℕ} {bot : List IntLTFCode}
    {mask : List Bool} (hbot : bot.length = n) (hmask : mask.length = n) (x : BitString n') :
    ((selectLTFs bot mask).all fun L => evalIntLTFCode n' L x) = true ↔
      ∀ i ∈ gateSet n mask, evalIntLTFCode n' (bot[i.val]'(by omega)) x = true := by
  simp only [List.all_eq_true, selectLTFs, List.mem_map, List.mem_filter, gateSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    rw [List.getD_eq_getElem _ _ (by omega : i.val < mask.length)] at hi
    have hmem : (bot[i.val]'(by omega), mask[i.val]'(by omega)) ∈ bot.zip mask := by
      rw [List.mem_iff_getElem]
      exact ⟨i.val, by simp [hbot, hmask, i.isLt], by simp [List.getElem_zip]⟩
    exact h _ ⟨_, ⟨hmem, hi⟩, rfl⟩
  · rintro h L ⟨⟨L', b⟩, ⟨hzip, hb⟩, rfl⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hzip
    have hi_n : i < n := by
      simp only [List.length_zip, hbot, hmask, min_self] at hi
      exact hi
    rw [List.getElem_zip] at heq
    have hL' : L' = bot[i]'(by omega) := (Prod.mk.inj heq).1.symm
    have hb' : mask[i]'(by omega) = true := (Prod.mk.inj heq).2.trans hb
    rw [hL']
    exact h ⟨i, hi_n⟩ (by rwa [List.getD_eq_getElem _ _ (by omega : i < mask.length)])

private theorem count_substBottomLTFs {bh : BotHalf} {sym : SymAndInstance} {out : SymOutParam}
    (hbot : bh.bot.length = sym.n) (hmask : ∀ g ∈ sym.gates, g.length = sym.n)
    (x : BitString bh.n') :
    (substBottomLTFs bh (sym, out)).1.count x =
      (sym.toSymAnd out.eval).count fun i =>
        evalIntLTFCode bh.n' (bh.bot[i.val]'(by omega)) x := by
  simp only [substBottomLTFs, SymAndThrInstance.count, SymAnd.count, SymAndInstance.toSymAnd]
  rw [Multiset.coe_countP, List.countP_map, List.countP_map]
  refine List.countP_congr fun g hg => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact all_evalIntLTFCode_selectLTFs_iff hbot (hmask g hg) x

/-- Maximum AND fan-in of `substBottomLTFs` is bounded by the maximum `gateSet` cardinality. -/
theorem maxFanIn_substBottomLTFs_le {bh : BotHalf} {sym : SymAndInstance}
    {out : SymOutParam} {F : ℕ} (hbot : bh.bot.length = sym.n)
    (hmask : ∀ g ∈ sym.gates, g.length = sym.n) (hF : ∀ g ∈ sym.gates, #(gateSet sym.n g) ≤ F) :
    (substBottomLTFs bh (sym, out)).1.maxFanIn ≤ F := by
  refine listMax_le fun gs hgs => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgs
  rw [length_selectLTFs_eq hbot (hmask g hg)]
  exact hF g hg

/-- Maximum weight bit-width of `substBottomLTFs` is bounded by the uniform bound on `bh.bot`. -/
theorem maxWeightBits_substBottomLTFs_le {bh : BotHalf} {sym : SymAndInstance}
    {out : SymOutParam} {W : ℕ}
    (hW : ∀ L ∈ bh.bot, L.threshold.natAbs.size + 1 ≤ W ∧
      ∀ w ∈ L.weights, w.natAbs.size + 1 ≤ W) :
    (substBottomLTFs bh (sym, out)).1.maxWeightBits ≤ W := by
  refine listMax_le fun gs hgs => ?_
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hgs
  refine listMax_le fun L hL => ?_
  obtain ⟨ht, hw⟩ := hW L (mem_selectLTFs_imp hL)
  exact max_le ht (listMax_le hw)

/-- Weight-list length invariant for `substBottomLTFs`. -/
theorem weights_length_substBottomLTFs_le {bh : BotHalf} {sym : SymAndInstance}
    {out : SymOutParam} (hlen : ∀ L ∈ bh.bot, L.weights.length = bh.n') :
    ∀ gs ∈ (substBottomLTFs bh (sym, out)).1.gates,
      ∀ L ∈ gs, L.weights.length ≤ (substBottomLTFs bh (sym, out)).1.n := by
  intro gs hgs L hL
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hgs
  exact (hlen L (mem_selectLTFs_imp hL)).le

private theorem polyTime_substBottomLTFs :
    ComputableInPolyTime
      (fun p : BotHalf × (SymAndInstance × SymOutParam) => substBottomLTFs p.1 p.2)
      (encProd encBotHalf (encProd encSymAndInstance encSymOutParam))
      (encProd encSymAndThrInstance encSymOutParam) := by
  open ComputableInPolyTime in
  have hsel : ComputableInPolyTime (fun p : List IntLTFCode × List Bool => selectLTFs p.1 p.2)
      (encProd (encList encIntLTFCode) encBits) (encList encIntLTFCode) :=
    ((map (fst encIntLTFCode encBool)).comp (filter (snd encIntLTFCode encBool))).comp
      ((zip encIntLTFCode encBool).comp
        ((fst _ _).prod (bitsToList.comp (snd (encList encIntLTFCode) encBits))))
  have h1 := fst encBotHalf (encProd encSymAndInstance encSymOutParam)
  have h2 := snd encBotHalf (encProd encSymAndInstance encSymOutParam)
  exact (encSymAndThrInstance_mk_polyTime (unary_to_binary.comp (encBotHalf_n'_polyTime h1))
    (mapWith hsel (encBotHalf_bot_polyTime h1) (encSymAndInstance_gates_polyTime h2.fst'))).prod
    h2.snd'

/-! ### 3. Evaluating `SYM ∘ AND_K ∘ THR` satisfiability (`symAndThrSAT`) -/

/-- Satisfiability of a `(SymAndThrInstance, SymOutParam)` pair: checks whether some entry of
`q.1.countList` is accepted by `q.2.eval`. -/
@[expose] def symAndThrSAT (q : SymAndThrInstance × SymOutParam) : Bool :=
  q.1.countList.any q.2.eval

/-- `symAndThrSAT (x, p)` is `true` iff some `v : BitString x.n` satisfies `p.eval (x.count v)`. -/
theorem symAndThrSAT_eq_true_iff (q : SymAndThrInstance × SymOutParam) :
    symAndThrSAT q = true ↔ ∃ v : BitString q.1.n, q.2.eval (q.1.count v) = true := by
  simp only [symAndThrSAT, List.any_eq_true]
  constructor
  · rintro ⟨cnt, hmem, hev⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨(BitString.equivFin q.1.n).symm ⟨k, by simpa using hk⟩, ?_⟩
    rwa [q.1.getElem_countList k hk] at hev
  · rintro ⟨v, hv⟩
    let k : Fin (2 ^ q.1.n) := BitString.equivFin q.1.n v
    have hk : k.val < q.1.countList.length := by simp [k.isLt]
    refine ⟨q.1.countList[k.val]'hk, List.getElem_mem hk, ?_⟩
    rw [q.1.getElem_countList k.val hk]
    have hv' : (BitString.equivFin q.1.n).symm ⟨k.val, by simp [k.isLt]⟩ = v :=
      (BitString.equivFin q.1.n).symm_apply_apply v
    rwa [hv']

private theorem symAndThrEvalTime_mono {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) (x : SymAndThrInstance) :
    symAndThrEvalTime c₁ x ≤ symAndThrEvalTime c₂ x := by
  unfold symAndThrEvalTime
  split_ifs
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hc)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hc)

private theorem length_encSymAndThrInstance_le_evalTime {c : ℕ} (hc : 1 ≤ c)
    (x : SymAndThrInstance) :
    (encSymAndThrInstance x).length ≤ symAndThrEvalTime c x := by
  unfold symAndThrEvalTime
  split_ifs
  · have h1 : 1 ≤ (x.n + x.maxFanIn + x.maxWeightBits +
        (encSymAndThrInstance x).length.size + 1) ^ c :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
    exact (by omega : (encSymAndThrInstance x).length ≤
      2 ^ x.n + (encSymAndThrInstance x).length + 1).trans (Nat.le_mul_of_pos_right _ h1)
  · have h1 : (encSymAndThrInstance x).length ≤ ((encSymAndThrInstance x).length + x.n + 1) ^ c :=
      (by omega : (encSymAndThrInstance x).length ≤
        (encSymAndThrInstance x).length + x.n + 1).trans (Nat.le_self_pow (by omega) _)
    exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Multi-tape TM complexity of `symAndThrSAT`: evaluates `q.1.countList` via
`computableInO_symAndThrCountList` and streams `q.2.eval` via
`ComputableInOWithOutput.streamAnyWith`. -/
theorem computableInO_symAndThrSAT :
    ∃ c, 1 ≤ c ∧
      ComputableInOWithOutput symAndThrSAT (encProd encSymAndThrInstance encSymOutParam) encBool
      (fun q => symAndThrEvalTime c q.1 +
        (2 ^ q.1.n + 1) * ((encSymOutParam q.2).length + q.1.gates.length.size + 1) ^ c)
      (fun q => symAndThrEvalTime c q.1 +
        (2 ^ q.1.n + 1) * ((encSymOutParam q.2).length + q.1.gates.length.size + 1) ^ c) := by
  obtain ⟨c₁, hcnt⟩ := computableInO_symAndThrCountList
  obtain ⟨d₂, hany⟩ := ComputableInOWithOutput.streamAnyWith SymOutParam.computableInPolyTime_eval
  have hstage1 : ComputableInOWithOutput
      (fun q : SymAndThrInstance × SymOutParam => (q.2, q.1.countList))
      (encProd encSymAndThrInstance encSymOutParam) (encProd encSymOutParam (encList encNat)) _ _ :=
    (ComputableInOWithOutput.snd encSymAndThrInstance encSymOutParam).prod
      (hcnt.comp (ComputableInOWithOutput.fst encSymAndThrInstance encSymOutParam))
  have hcomp : ComputableInOWithOutput symAndThrSAT
      (encProd encSymAndThrInstance encSymOutParam) encBool _ _ :=
    (hany.comp hstage1).of_enc_eq fun _ => rfl
  let c := max (max c₁ d₂) 1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc₁ : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hd₂ : d₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  let T : SymAndThrInstance × SymOutParam → ℕ := fun q =>
    symAndThrEvalTime c q.1 +
      (2 ^ q.1.n + 1) * ((encSymOutParam q.2).length + q.1.gates.length.size + 1) ^ c
  have hE2 : (fun q : SymAndThrInstance × SymOutParam => (encSymOutParam q.2).length) ≼ T :=
    BigOLe.of_le fun q => (((by omega : (encSymOutParam q.2).length ≤ _).trans
      (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans
      (Nat.le_add_left _ _)
  have hA : (fun q : SymAndThrInstance × SymOutParam => symAndThrEvalTime c₁ q.1) ≼ T :=
    BigOLe.of_le fun q => (symAndThrEvalTime_mono hc₁ q.1).trans (Nat.le_add_right _ _)
  have hIn : (fun q => (encProd encSymAndThrInstance encSymOutParam q).length) ≼ T :=
    BigOLe.of_le_linear 2 1 fun q => by
      have h1 := length_encSymAndThrInstance_le_evalTime hc1 q.1
      have h2 : (encSymOutParam q.2).length ≤
          (2 ^ q.1.n + 1) * ((encSymOutParam q.2).length + q.1.gates.length.size + 1) ^ c :=
        ((by omega : (encSymOutParam q.2).length ≤ _).trans
          (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have h3 := length_encProd encSymAndThrInstance encSymOutParam q
      dsimp only [T]
      omega
  have hcnt_sz (q : SymAndThrInstance × SymOutParam) :
      ∀ z ∈ q.1.countList, (encNat z).length ≤ q.1.gates.length.size := fun z hz => by
    rw [encNat_apply]
    simpa only [← Nat.size_eq_bits_len] using Nat.size_le_size (q.1.countList_le_gates_length hz)
  have hOut : (fun q : SymAndThrInstance × SymOutParam =>
      (encList encNat q.1.countList).length) ≼ T :=
    BigOLe.of_le_linear 2 0 fun q => by
      set P := (encSymOutParam q.2).length + q.1.gates.length.size + 1
      have h1 : (encList encNat q.1.countList).length ≤
          2 ^ q.1.n * (2 * q.1.gates.length.size + 1) := by
        simpa only [SymAndThrInstance.length_countList] using
          length_encList_le encNat _ (hcnt_sz q)
      have h2 : 2 * q.1.gates.length.size + 1 ≤ 2 * P ^ c :=
        (by omega : 2 * q.1.gates.length.size + 1 ≤ 2 * P).trans
          (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by omega) _))
      have hlist : (encList encNat q.1.countList).length ≤ 2 * ((2 ^ q.1.n + 1) * P ^ c) :=
        (h1.trans (Nat.mul_le_mul_left _ h2)).trans
          (by rw [← Nat.mul_assoc, mul_comm (2 ^ q.1.n) 2, Nat.mul_assoc]
              exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      dsimp only [T, P] at hlist ⊢
      omega
  have hPd (q : SymAndThrInstance × SymOutParam) :
      ((encSymOutParam q.2).length +
        listMax (fun z => (encNat z).length) q.1.countList + 1) ^ d₂ ≤
        ((encSymOutParam q.2).length + q.1.gates.length.size + 1) ^ c :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left (listMax_le (hcnt_sz q)) _) 1)
      d₂).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd₂)
  have hStrT : (fun q : SymAndThrInstance × SymOutParam =>
      (q.1.countList.length + 1) * ((encSymOutParam q.2).length +
        listMax (fun z => (encNat z).length) q.1.countList + 1) ^ d₂) ≼ T :=
    BigOLe.of_le fun q =>
      q.1.length_countList ▸ (Nat.mul_le_mul_left _ (hPd q)).trans (Nat.le_add_left _ _)
  have hStrS : (fun q : SymAndThrInstance × SymOutParam =>
      ((encSymOutParam q.2).length +
        listMax (fun z => (encNat z).length) q.1.countList + 1) ^ d₂) ≼ T :=
    BigOLe.of_le fun q =>
      ((hPd q).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)
  exact ⟨c, hc1, hcomp.weaken (by bigO) (by bigO)⟩

/-! ### 4. Composed three-stage compiler (`accThrCompiled`) -/

/-- Full three-stage compilation of an `AccThrCircuit` with prefix parameter `p_root` into a
`SYM ∘ AND_K ∘ THR` instance and symmetric output predicate: prefix OR-expansion
(`expandAccThr`), fixed-depth `ACC⁰ → SYM ∘ AND` compilation (`compileSymAndFixed`), and bottom
threshold substitution (`substBottomLTFs`). -/
@[expose] def accThrCompiled (d m p_root : ℕ) (c : Σ n, AccThrCircuit n 1) :
    SymAndThrInstance × SymOutParam :=
  let exp := expandAccThr (Nat.nthRoot p_root c.1) c
  substBottomLTFs exp.botHalf (compileSymAndFixed (d + 1) m exp.top)

/-- Exact satisfiability equivalence for the compiled `SYM ∘ AND_K ∘ THR` instance: for every
`m > 0` and every `c` of top depth at most `d`, `symAndThrSAT (accThrCompiled d m p_root c)` holds
iff `c` is satisfiable under `MOD_m` semantics. -/
theorem symAndThrSAT_accThrCompiled_iff (d : ℕ) {m : ℕ} (hm : 0 < m) (p_root : ℕ)
    (c : Σ n, AccThrCircuit n 1) (hd : c.2.topDepth ≤ d) :
    symAndThrSAT (accThrCompiled d m p_root c) = true ↔
      ∃ y : BitString c.1, c.2.eval m y 0 = true := by
  set k := min (Nat.nthRoot p_root c.1) c.1
  set exp := expandAccThr (Nat.nthRoot p_root c.1) c
  set sym := compileSymAndFixed (d + 1) m exp.top
  have hk : k ≤ c.1 := Nat.min_le_right _ _
  have hd' : exp.top.2.depth ≤ d + 1 :=
    (expandAccThr_top_depth_le _ c).trans (Nat.add_le_add_right hd 1)
  have hbounds := compileSymAndFixed_bounds (d + 1) hm exp.top
  dsimp only at hbounds
  have hev_sym (v : BitString sym.1.n) :
      (sym.1.toSymAnd sym.2.eval).eval v =
        exp.top.2.eval (Unbounded.extInterpretation (modGate m))
          (fun i => v ⟨i.val, hbounds.1.symm ▸ i.isLt⟩) 0 := by
    have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (S : SymAnd (Fin n₁)) (v : BitString n₁),
        (hn ▸ S : SymAnd (Fin n₂)).eval (fun i => v ⟨i.val, hn.symm ▸ i.isLt⟩) = S.eval v := by
      rintro n _ rfl S v
      rfl
    rw [← hcast sym.1.n exp.top.1 hbounds.1 (sym.1.toSymAnd sym.2.eval) v]
    exact congrFun (eval_compileSymAndFixed (d + 1) hm exp.top hd') _
  have heval_x (x : BitString (c.1 - k)) :
      sym.2.eval ((substBottomLTFs exp.botHalf sym).1.count x) = true ↔
        ∃ a : Fin (2 ^ k), c.2.eval m (assignPrefix k c.1 a.val x) 0 = true := by
    rw [count_substBottomLTFs (bh := exp.botHalf) (sym := sym.1) (out := sym.2)
      ((expandAccThr_bot_length _ c).trans hbounds.1.symm)
      (fun g hg => (hbounds.2.1 g hg).trans hbounds.1.symm) x]
    change (sym.1.toSymAnd sym.2.eval).eval _ = true ↔ _
    rw [hev_sym]
    exact eval_expandAccThr_top_iff (Nat.nthRoot p_root c.1) c x
  rw [accThrCompiled, symAndThrSAT_eq_true_iff]
  refine ⟨fun ⟨x, hx⟩ => let ⟨a, ha⟩ := (heval_x x).1 hx; ⟨assignPrefix k c.1 a.val x, ha⟩,
    fun ⟨y, hy⟩ => ?_⟩
  let x : BitString (c.1 - k) := fun i => y ⟨k + i.val, by omega⟩
  let yLo : BitString k := fun i => y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  refine ⟨x, (heval_x x).2 ⟨BitString.equivFin k yLo, ?_⟩⟩
  rwa [show assignPrefix k c.1 (BitString.equivFin k yLo).val x = y from funext fun i => by
    unfold assignPrefix
    split_ifs with hi
    · simpa only [BitString.equivFin_symm_apply] using
        congrFun ((BitString.equivFin k).symm_apply_apply yLo) ⟨i.val, hi⟩
    · exact congrArg y (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.1 hi)))]

/-- Multi-tape TM complexity and intermediate top-circuit encoding-length bound for
`accThrCompiled`. -/
theorem computableInO_accThrCompiled (d m p_root : ℕ) :
    ∃ (dr C_exp C_comp d_pre c_expLen : ℕ),
      1 ≤ d_pre ∧
      let T_exp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
        (encAccThrCircuit 1 c).length + ((encAccThrCircuit 1 c).length + 1) ^ dr +
          ((encAccThrCircuit 1 c).length + 2 ^ min (Nat.nthRoot p_root c.1) c.1 +
            Nat.nthRoot p_root c.1 + 1) ^ C_exp
      let T_comp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
        let exp := expandAccThr (Nat.nthRoot p_root c.1) c
        ((Unbounded.encExtCircuit 1 exp.top).length + 1) ^ C_comp *
          2 ^ (C_comp * (Nat.log 2 (exp.top.1 + exp.top.2.size) + 2) ^
            (5 ^ ((d + 1) * (m + 2)) + 1))
      ComputableInOWithOutput (accThrCompiled d m p_root)
        (encAccThrCircuit 1) (encProd encSymAndThrInstance encSymOutParam)
        (fun c => (T_exp c + T_comp c + 1) ^ d_pre)
        (fun c => (T_exp c + T_comp c + 1) ^ d_pre) ∧
      (∀ c, (Unbounded.encExtCircuit 1 (expandAccThr (Nat.nthRoot p_root c.1) c).top).length ≤
        c_expLen * (T_exp c + 1)) := by
  obtain ⟨dr, _, hrootDeg⟩ :=
    (ComputableInPolyTime.unary_nthRoot' (ComputableInPolyTime.const p_root)
      polyTime_accThr_n).exists_degree
  obtain ⟨C_exp, hexp⟩ := computableInO_expandAccThr
  let T_exp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    (encAccThrCircuit 1 c).length + ((encAccThrCircuit 1 c).length + 1) ^ dr +
      ((encAccThrCircuit 1 c).length + 2 ^ min (Nat.nthRoot p_root c.1) c.1 +
        Nat.nthRoot p_root c.1 + 1) ^ C_exp
  have hstage1 : ComputableInOWithOutput
      (fun c : Σ n, AccThrCircuit n 1 =>
        let exp := expandAccThr (Nat.nthRoot p_root c.1) c
        (exp.botHalf, exp.top))
      (encAccThrCircuit 1) (encProd encBotHalf (Unbounded.encExtCircuit 1)) T_exp T_exp :=
    (hexp.comp
      ((ComputableInOWithOutput.id' (encMid := encAccThrCircuit 1)).prod hrootDeg.inO)).of_enc_eq
      fun c => by simp only [Function.comp_apply, encExpandedAccThr_apply, encExpandedAccThrFields]
  have hlen1 : (fun c : Σ n, AccThrCircuit n 1 =>
      (encProd encBotHalf (Unbounded.encExtCircuit 1)
        (let exp := expandAccThr (Nat.nthRoot p_root c.1) c; (exp.botHalf, exp.top))).length) ≼
      T_exp := hstage1.length_le
  obtain ⟨c_expLen, hexpLen⟩ := hstage1.length_le
  obtain ⟨C_comp, hcomp⟩ := computableInO_compileSymAndFixed (d + 1) m
  let T_comp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    let exp := expandAccThr (Nat.nthRoot p_root c.1) c
    ((Unbounded.encExtCircuit 1 exp.top).length + 1) ^ C_comp *
      2 ^ (C_comp * (Nat.log 2 (exp.top.1 + exp.top.2.size) + 2) ^ (5 ^ ((d + 1) * (m + 2)) + 1))
  have hstage2_raw :=
    ((ComputableInOWithOutput.fst encBotHalf (Unbounded.encExtCircuit 1)).prod
      (hcomp.comp (ComputableInOWithOutput.snd encBotHalf (Unbounded.encExtCircuit 1)))).comp
        hstage1
  have hT_e : T_exp ≼ fun c => T_exp c + T_comp c := BigOLe.of_le fun _ => Nat.le_add_right _ _
  have hT_c : T_comp ≼ fun c => T_exp c + T_comp c := BigOLe.of_le fun _ => Nat.le_add_left _ _
  have hstage2 : ComputableInOWithOutput
      (fun c : Σ n, AccThrCircuit n 1 =>
        let exp := expandAccThr (Nat.nthRoot p_root c.1) c
        (exp.botHalf, compileSymAndFixed (d + 1) m exp.top))
      (encAccThrCircuit 1) (encProd encBotHalf (encProd encSymAndInstance encSymOutParam))
      (fun c => T_exp c + T_comp c) (fun c => T_exp c + T_comp c) :=
    hstage2_raw.weaken (by bigO) (by bigO)
  have hlen2 : (fun c : Σ n, AccThrCircuit n 1 =>
      (encProd encBotHalf (encProd encSymAndInstance encSymOutParam)
        ((expandAccThr (Nat.nthRoot p_root c.1) c).botHalf,
          compileSymAndFixed (d + 1) m (expandAccThr (Nat.nthRoot p_root c.1) c).top)).length) ≼
      fun c => T_exp c + T_comp c := hstage2.length_le
  obtain ⟨d_sub, _, hsubDeg⟩ := polyTime_substBottomLTFs.exists_degree
  let d_pre := max d_sub 1
  have hds : d_sub ≤ d_pre := le_max_left d_sub 1
  have hbase : (fun c => T_exp c + T_comp c) ≼ fun c => (T_exp c + T_comp c + 1) ^ d_pre :=
    BigOLe.le_pow _ (by dsimp only [d_pre]; omega)
  have hstage3 : ComputableInOWithOutput (accThrCompiled d m p_root)
      (encAccThrCircuit 1) (encProd encSymAndThrInstance encSymOutParam)
      (fun c => (T_exp c + T_comp c + 1) ^ d_pre) (fun c => (T_exp c + T_comp c + 1) ^ d_pre) :=
    ((hsubDeg.inO.comp hstage2).of_enc_eq fun _ => rfl).weaken (by bigO) (by bigO)
  refine ⟨dr, C_exp, C_comp, d_pre, c_expLen, le_max_right d_sub 1, hstage3, fun c => ?_⟩
  exact (by simp only [length_encProd]; omega : (Unbounded.encExtCircuit 1 _).length ≤
    (encProd encBotHalf (Unbounded.encExtCircuit 1) _).length).trans (hexpLen c)

/-! ### 5. Modulus-zero normalization (`MOD_0 → OR`) -/

/-- Replace every `MOD_0` gate in the top circuit of `C` with an unbounded `OR` gate of the same
arity, producing an `ACC⁰[1] ∘ THR` circuit equivalent to `C` under `MOD_0` semantics with equal
input arity, bottom threshold layer, and top depth. -/
def modZeroToModOne {n : ℕ} (C : AccThrCircuit n 1) : AccThrCircuit n 1 :=
  ⟨C.bottomCount, C.bottom, C.top.mapOp modZeroToExt⟩

/-- `modZeroToModOne` preserves `topDepth`. -/
theorem modZeroToModOne_topDepth {n : ℕ} (C : AccThrCircuit n 1) :
    (modZeroToModOne C).topDepth = C.topDepth :=
  Circuit.depth_mapOp (φ := modZeroToExt) C.top

/-- Under `MOD_1` semantics, `modZeroToModOne C` agrees with `C` under `MOD_0` semantics. -/
theorem modZeroToModOne_eval {n : ℕ} (C : AccThrCircuit n 1) (x : BitString n) :
    (modZeroToModOne C).eval 1 x = C.eval 0 x :=
  Circuit.eval_mapOp (φ := modZeroToExt) C.top _

/-- Replacing `MOD_0` gates by `OR` gates does not increase `encAccThrCircuit 1` length. -/
theorem length_encAccThrCircuit_modZeroToModOne_le (c : Σ n, AccThrCircuit n 1) :
    (encAccThrCircuit 1 ⟨c.1, modZeroToModOne c.2⟩).length ≤ (encAccThrCircuit 1 c).length := by
  have hgate : ∀ l ∈ c.2.top.program.code,
      (Circuit.encGate Unbounded.encExtOp (modZeroToExt l.1, l.2)).length ≤
        (Circuit.encGate Unbounded.encExtOp l).length := fun l _ => by
    have hop : (Unbounded.encExtOp (modZeroToExt l.1)).length ≤
        (Unbounded.encExtOp l.1).length := by
      cases l.1 with
      | ac op => exact le_rfl
      | gate k =>
        have hmk : modZeroToExt (.gate k) = .ac (.or k) := rfl
        rw [hmk]
        simp only [Unbounded.encExtOp, Function.Embedding.coeFn_mk,
          Unbounded.ExtOp.toNat, encUnary_apply, List.length_replicate]
        omega
    simp only [Circuit.encGate, length_encProd]
    omega
  have hlist := length_encList_map_le (Circuit.encGate Unbounded.encExtOp)
    (Circuit.encGate Unbounded.encExtOp) hgate
  have hprog : (c.2.top.mapOp modZeroToExt).code.1 =
      c.2.top.program.code.map fun l => (modZeroToExt l.1, l.2) :=
    Program.code_mapOp modZeroToExt c.2.top.program
  have hout : (c.2.top.mapOp modZeroToExt).code.2 = c.2.top.code.2 := rfl
  have hcode1 : c.2.top.code.1 = c.2.top.program.code := rfl
  rw [length_encAccThrCircuit_eq, length_encAccThrCircuit_eq, encAccThrCode_apply,
    encAccThrCode_apply]
  simp only [encAccThrCodeFields, length_encProd, modZeroToModOne, AccThrCircuit.code, hprog, hout]
  rw [hcode1]
  omega

/-- `modZeroToModOne` is computable in polynomial time on `encAccThrCircuit 1`. -/
theorem polyTime_modZeroToModOne :
    ComputableInPolyTime
      (fun c : Σ n, AccThrCircuit n 1 => (⟨c.1, modZeroToModOne c.2⟩ : Σ n, AccThrCircuit n 1))
      (encAccThrCircuit 1) (encAccThrCircuit 1) := by
  open ComputableInPolyTime in
  have hstep : ComputableInPolyTime
      (fun u : ℕ => if (decide (1 ≤ u) && decide (u % 3 < 1)) = true then u - 1 else u)
      encUnary encUnary :=
    ComputableInPolyTime.ite
      (bool_and' (unary_le' (const 1) id') (unary_lt' (unary_mod' id' (const 3)) (const 1)))
      (unary_sub' id' (const 1)) id'
  have hop : ComputableInPolyTime modZeroToExt Unbounded.encExtOp Unbounded.encExtOp :=
    (hstep.comp Unbounded.computableInPolyTime_extOp_toNat).of_enc_eq fun op =>
      congrArg encUnary <| by
        dsimp only [Function.comp_apply]
        split_ifs with h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          cases op with
          | ac op => cases op <;> simp only [Unbounded.ExtOp.toNat] at h <;> omega
          | gate k =>
            change (Unbounded.ExtOp.ac (.or k)).toNat = (Unbounded.ExtOp.gate k).toNat - 1
            simp only [Unbounded.ExtOp.toNat]
            omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
          cases op with
          | ac op => rfl
          | gate k =>
            simp only [Unbounded.ExtOp.toNat] at h
            omega
  have htop := encAccThrCode_top_polyTime polyTime_accThr_pair.snd'
  have hcode := encAccThrCode_mk_polyTime (encAccThrCode_bottom_polyTime polyTime_accThr_pair.snd')
    (((map ((hop.comp (fst Unbounded.encExtOp (encList encNat))).prod
      (snd Unbounded.encExtOp (encList encNat)))).comp ((fst _ _).comp htop)).prod
      ((snd _ _).comp htop))
  exact (polyTime_accThr_n.prod hcode).of_enc_eq fun c => by
    rw [encAccThrCircuit_apply]
    exact congrArg (encProd encUnary encAccThrCode) (Prod.ext rfl
      (congrArg (AccThrCode.mk c.2.code.bottom)
        (Prod.ext (Program.code_mapOp _ c.2.top.program) rfl)))

/-- Concrete prefix-hardwiring witness exercising negative weights. -/
private example :
    let gSat : IntLTF 2 := ⟨![2, -1], 1⟩
    evalIntLTFCode 1 (hardwirePrefixCode 1 1 gSat.code) ![true] = true ∧
      evalIntLTFCode 1 (hardwirePrefixCode 1 0 gSat.code) ![true] = false :=
  ⟨by decide, by decide⟩

end Cslib.Circuits.Boolean.SymAnd.ThrSAT
