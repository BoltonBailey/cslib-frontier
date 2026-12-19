/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Garbling.OutputSimulatable
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Tactic.PolyTime

/-!
# Tests and boundary separations for output-simulatable garbling and token-checked decoding

This ordinary `module` test suite exercises `tokenDecode` and `Scheme.withTokenDecoding` boundary
cases alongside Boneh–Shoup Definition 23.4 (`Scheme.OutputSimulatable`) separations:

* Boundary witnesses for `tokenDecode` and `Scheme.withTokenDecoding`: `G.outLen f = 0` (accepting
  `Y = []`, rejecting `Y = [false]`), malformed `decInfo` outside `Set.range encTokenDecInfo`,
  wrong `Y.length`, non-positive token width `w = 0`, colliding per-wire tags, and valid decoding.
* `tokenGateScheme` (built via `Scheme.withTokenDecoding`) satisfies `Scheme.OutputSimulatable`,
  unconditional `AutSecure` (`aut` success probability `≤ 2^(-(k+1))`), and perfect
  `ObvSimSecureUniversal` (`obv.sim` advantage `0`), whereas its parity-decoded sibling
  `baseGateScheme` shares the exact
  same oblivious view (`ObvSimSecureUniversal`, via `obvView_withTokenDecoding`).
* `transparentScheme` satisfies `Scheme.OutputSimulatable` yet fails `ObvSimSecure`.
* `colorTagGateScheme` exercises `Scheme.withTokenDecoding` with a non-identity `tag` (storing only
  each output token's colour bit): it satisfies `OutputTokenSpec.Sound`, `IsValid`, `WellTyped`,
  `IsEfficient`, and `ObvSimSecureUniversal`, yet fails `Scheme.OutputSimulatable`.
* `leakyDecTokenScheme` satisfies `Scheme.OutputSimulatable`, `ObvSimSecureUniversal`, and
  `AutSecure`, yet fails `PrvSimSecure`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.GarblingOutputSim

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ## Boundary witnesses for `tokenDecode` and `Scheme.withTokenDecoding` -/

/-- Minimal 0-output scheme exercising the `G.outLen f = 0` boundary of `OutputTokenSpec.Sound`
and `Scheme.withTokenDecoding` (including `tokenLen = 0`). -/
private def zeroOutScheme : Scheme Unit where
  inLen _ := 0
  outLen _ := 0
  size _ := 0
  ev _ _ := []
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ _ := []
  evalGarbled _ _ := []
  decode _ Y := if Y.isEmpty then some [] else none

private def zeroOutTokenSpec : OutputTokenSpec Unit zeroOutScheme where
  tokenLen _ _ := 0
  tokens _ _ _ := []

private theorem zeroOutTokenSpec_sound : zeroOutTokenSpec.Sound where
  length_tokens _ _ _ _ _ := rfl
  tokenLen_pos _ _ _ h := (Nat.lt_irrefl 0 h).elim
  token_lengths _ _ _ _ _ _ hp := nomatch hp
  tag_distinct _ _ _ _ _ _ hp := nomatch hp
  eval_eq_activeTokens _ _ _ _ _ _ _ := rfl
  tag_lengths_eq _ _ _ _ _ _ _ _ _ := rfl
  nonDegenerate _ _ _ _ _ _ _ := ⟨rfl, rfl⟩

/-- At `G.outLen f = 0`, `withTokenDecoding` accepts `Y = []` and rejects nonempty `Y`. -/
theorem withTokenDecoding_outLen_zero_boundary :
    let G0 := zeroOutScheme.withTokenDecoding zeroOutTokenSpec
    let d := (G0.gb 1 () []).decInfo
    G0.decode d [] = some [] ∧ G0.decode d [false] = none := by
  intro G0 d
  constructor
  · exact (decode_withTokenDecoding_eq_some_iff zeroOutTokenSpec_sound Nat.zero_lt_one rfl []
      []).mpr ⟨rfl, fun _ => rfl, fun h => (Nat.lt_irrefl 0 h).elim⟩
  · rw [Option.eq_none_iff_forall_ne_some]
    intro y hy
    have hnil := ((decode_withTokenDecoding_eq_some_iff zeroOutTokenSpec_sound Nat.zero_lt_one
      rfl [false] y).mp hy).2.1 rfl
    exact List.cons_ne_nil _ _ hnil

/-- Malformed `decInfo` words outside `Set.range encTokenDecInfo` are rejected by `tokenDecode`. -/
theorem tokenDecode_malformed_decInfo_rejected :
    tokenDecode (fun _ => id) [] [] = none ∧ tokenDecode (fun _ => id) [true] [] = none := by
  have hlen : ∀ x, 2 ≤ (encTokenDecInfo x).length := fun ⟨k, w, tp⟩ => by
    simp only [encTokenDecInfo, length_encProd]
    omega
  refine ⟨Option.eq_none_iff_forall_ne_some.mpr fun y hy => ?_,
    Option.eq_none_iff_forall_ne_some.mpr fun y hy => ?_⟩
  · obtain ⟨k, w, tp, hd, _⟩ := (tokenDecode_eq_some_iff _ _ _ _).mp hy
    have h1 := congrArg List.length hd
    have h2 := hlen (k, w, tp)
    simp only [List.length_nil] at h1
    omega
  · obtain ⟨k, w, tp, hd, _⟩ := (tokenDecode_eq_some_iff _ _ _ _).mp hy
    have h1 := congrArg List.length hd
    have h2 := hlen (k, w, tp)
    simp only [List.length_singleton] at h1
    omega

/-- `tokenDecode` on a well-formed 1-wire `w = 2` `decInfo` accepts the two valid wire tokens and
rejects wrong-length (`1` and `3`) or unrecognized (`[false, true]`) output words. -/
theorem tokenDecode_length_and_token_boundaries :
    let d := encTokenDecInfo (1, 2, [([false, false], [true, true])])
    tokenDecode (fun _ => id) d [false, false] = some [false] ∧
      tokenDecode (fun _ => id) d [true, true] = some [true] ∧
      tokenDecode (fun _ => id) d [false] = none ∧
      tokenDecode (fun _ => id) d [false, false, false] = none ∧
      tokenDecode (fun _ => id) d [false, true] = none := by
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (tokenDecode_eq_some_iff _ _ _ _).mpr
      ⟨1, 2, [([false, false], [true, true])], rfl, rfl, (fun h => nomatch h), fun _ =>
        ⟨by decide, rfl, fun o => ?_⟩⟩
    fin_cases o
    exact ⟨by decide, by decide⟩
  · refine (tokenDecode_eq_some_iff _ _ _ _).mpr
      ⟨1, 2, [([false, false], [true, true])], rfl, rfl, (fun h => nomatch h), fun _ =>
        ⟨by decide, rfl, fun o => ?_⟩⟩
    fin_cases o
    exact ⟨by decide, by decide⟩
  · refine Option.eq_none_iff_forall_ne_some.mpr fun y hy => ?_
    obtain ⟨k, w, tp, hd, _, _, hpos⟩ := (tokenDecode_eq_some_iff _ _ _ _).mp hy
    cases encTokenDecInfo.injective hd
    have hlen := (hpos (by decide)).2.1
    simp at hlen
  · refine Option.eq_none_iff_forall_ne_some.mpr fun y hy => ?_
    obtain ⟨k, w, tp, hd, _, _, hpos⟩ := (tokenDecode_eq_some_iff _ _ _ _).mp hy
    cases encTokenDecInfo.injective hd
    have hlen := (hpos (by decide)).2.1
    simp at hlen
  · refine Option.eq_none_iff_forall_ne_some.mpr fun y hy => ?_
    obtain ⟨k, w, tp, hd, _, _, hpos⟩ := (tokenDecode_eq_some_iff _ _ _ _).mp hy
    cases encTokenDecInfo.injective hd
    have hrow := ((hpos (by decide)).2.2 ⟨0, by decide⟩).2
    have hrow_eq : BitString.listRow 2 0 [false, true] = [false, true] := by decide
    simp only [id_eq, hrow_eq] at hrow
    split_ifs at hrow <;> simp at hrow

/-- `tokenDecode` rejects non-positive token width (`w = 0`) and colliding wire tags (`t₀ = t₁`)
even when `Y` has matching length. -/
theorem tokenDecode_zero_width_and_colliding_tags_rejected :
    tokenDecode (fun _ => id) (encTokenDecInfo (1, 0, [([], [true])])) [] = none ∧
      tokenDecode (fun _ => id) (encTokenDecInfo (1, 1, [([false], [false])])) [false] = none := by
  refine ⟨Option.eq_none_iff_forall_ne_some.mpr fun y hy => ?_,
    Option.eq_none_iff_forall_ne_some.mpr fun y hy => ?_⟩
  · obtain ⟨k, w, tp, hd, _, _, hpos⟩ := (tokenDecode_eq_some_iff _ _ _ _).mp hy
    cases encTokenDecInfo.injective hd
    exact Nat.lt_irrefl 0 (hpos (by decide)).1
  · obtain ⟨k, w, tp, hd, _, _, hpos⟩ := (tokenDecode_eq_some_iff _ _ _ _).mp hy
    cases encTokenDecInfo.injective hd
    exact ((hpos (by decide)).2.2 ⟨0, by decide⟩).1 rfl

/-! ## Self-contained 1-gate scheme: `baseGateScheme` vs `tokenGateScheme` -/

/-- Minimal unit side information for 1-bit `Bool`-gate functions `(1, 1, 1)`. -/
def unitSideInfo : SideInfo Bool Unit where
  phi _ := ()
  inLen _ := 1
  outLen _ := 1
  size _ := 1

private def baseGateCoinLen (k : ℕ) : ℕ := 2 + 4 * (k + 1)

private def coinInPerm (coins : List Bool) : Bool := coins.getD 0 false

private def coinOutPerm (coins : List Bool) : Bool := coins.getD 1 false

private def coinInKey (k : ℕ) (coins : List Bool) (c : Bool) : List Bool :=
  BitString.listRow (k + 1) (if c then 1 else 0) (coins.drop 2)

private def coinOutKey (k : ℕ) (coins : List Bool) (c : Bool) : List Bool :=
  BitString.listRow (k + 1) (if c then 3 else 2) (coins.drop 2)

private def inLabel (k : ℕ) (coins : List Bool) (c : Bool) : List Bool :=
  coinInKey k coins c ++ [c]

private def outLabel (k : ℕ) (coins : List Bool) (c : Bool) : List Bool :=
  coinOutKey k coins c ++ [c]

private theorem length_inLabel (k : ℕ) (coins : List Bool) (c : Bool) :
    (inLabel k coins c).length = k + 2 := by
  simp [inLabel, coinInKey]

private theorem length_outLabel (k : ℕ) (coins : List Bool) (c : Bool) :
    (outLabel k coins c).length = k + 2 := by
  simp [outLabel, coinOutKey]

private theorem outLabel_perm_ne_not (k : ℕ) (coins : List Bool) (q : Bool) :
    outLabel k coins q ≠ outLabel k coins (!q) := by
  intro h
  have hbit := congrArg (fun l => l.getD (k + 1) false) h
  have h0 : (coinOutKey k coins q).length = k + 1 := by simp [coinOutKey]
  have h1 : (coinOutKey k coins (!q)).length = k + 1 := by simp [coinOutKey]
  simp only [outLabel, List.getD_eq_getElem?_getD] at hbit
  rw [List.getElem?_append_right (by omega), h0, Nat.sub_self] at hbit
  rw [List.getElem?_append_right (by omega), h1, Nat.sub_self] at hbit
  cases q <;> simp at hbit

private def baseGateFn (k : ℕ) (b : Bool) (coins : List Bool) : List Bool :=
  List.zipWith xor (inLabel k coins false)
    (outLabel k coins (coinInPerm coins ^^ b ^^ coinOutPerm coins)) ++
  List.zipWith xor (inLabel k coins true)
    (outLabel k coins (!(coinInPerm coins) ^^ b ^^ coinOutPerm coins))

private def baseGateEncInfo (k : ℕ) (coins : List Bool) : List Bool :=
  inLabel k coins (coinInPerm coins) ++ inLabel k coins (!(coinInPerm coins))

private def baseGateEncode (e x : List Bool) : List Bool :=
  let w := e.length / 2
  if x.headD false then e.drop w else e.take w

private def baseGateEval (F X : List Bool) : List Bool :=
  let w := F.length / 2
  let c := X.getD (X.length - 1) false
  let row := if c then F.drop w else F.take w
  List.zipWith xor X row

private def parityDecode (d Y : List Bool) : Option (List Bool) :=
  if Y.isEmpty then none else some [Y.getD (Y.length - 1) false ^^ d.headD false]

/-- A 1-gate scheme with one-time-pad encrypted rows (`F`) and unauthenticated parity decoding
(`parityDecode`). -/
def baseGateScheme : Scheme Bool where
  inLen _ := 1
  outLen _ := 1
  size _ := 1
  ev b x := [x.headD false ^^ b]
  coinLen k _ _ _ := baseGateCoinLen k
  gb k b coins := ⟨baseGateFn k b coins, baseGateEncInfo k coins, [coinOutPerm coins]⟩
  encode := baseGateEncode
  evalGarbled := baseGateEval
  decode := parityDecode

private theorem eval_baseGate_eq (k : ℕ) (b : Bool) (coins x : List Bool) (_hx : x.length = 1) :
    baseGateEval (baseGateFn k b coins) (baseGateEncode (baseGateEncInfo k coins) x) =
      outLabel k coins ((x.headD false ^^ b) ^^ coinOutPerm coins) := by
  have hl_e : (baseGateEncInfo k coins).length = 2 * (k + 2) := by
    simp [baseGateEncInfo, length_inLabel]; omega
  have hl_F : (baseGateFn k b coins).length = 2 * (k + 2) := by
    simp [baseGateFn, length_inLabel, length_outLabel]; omega
  have hw_e : (baseGateEncInfo k coins).length / 2 = k + 2 := by omega
  have hw_F : (baseGateFn k b coins).length / 2 = k + 2 := by omega
  have henc : baseGateEncode (baseGateEncInfo k coins) x =
      inLabel k coins (x.headD false ^^ coinInPerm coins) := by
    simp only [baseGateEncode, baseGateEncInfo]
    cases hx0 : x.headD false <;> cases hp : coinInPerm coins
    · exact List.take_left' (by simp [length_inLabel]; omega)
    · exact List.take_left' (by simp [length_inLabel]; omega)
    · exact List.drop_left' (by simp [length_inLabel]; omega)
    · exact List.drop_left' (by simp [length_inLabel]; omega)
  rw [henc]
  simp only [baseGateEval, hw_F]
  have hcol : (inLabel k coins (x.headD false ^^ coinInPerm coins)).getD
      ((inLabel k coins (x.headD false ^^ coinInPerm coins)).length - 1) false =
      (x.headD false ^^ coinInPerm coins) := by
    simp [inLabel, coinInKey, List.getD_eq_getElem?_getD]
  rw [hcol]
  cases hxp : x.headD false ^^ coinInPerm coins
  · have hrow : (baseGateFn k b coins).take (k + 2) =
        List.zipWith xor (inLabel k coins false)
          (outLabel k coins (coinInPerm coins ^^ b ^^ coinOutPerm coins)) := by
      simp only [baseGateFn]
      have hlen_w : (List.zipWith xor (inLabel k coins false)
          (outLabel k coins (coinInPerm coins ^^ b ^^ coinOutPerm coins))).length = k + 2 := by
        simp [length_inLabel, length_outLabel]
      exact List.take_left' hlen_w
    have hpeq : coinInPerm coins = x.headD false := by
      revert hxp; cases x.headD false <;> cases coinInPerm coins <;> decide
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrow, hpeq]
    apply List.ext_getElem (by simp [length_inLabel, length_outLabel])
    intro i hi1 hi2
    simp only [List.getElem_zipWith]
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · have hrow : (baseGateFn k b coins).drop (k + 2) =
        List.zipWith xor (inLabel k coins true)
          (outLabel k coins (!(coinInPerm coins) ^^ b ^^ coinOutPerm coins)) := by
      simp only [baseGateFn]
      have hlen_w : (List.zipWith xor (inLabel k coins false)
          (outLabel k coins (coinInPerm coins ^^ b ^^ coinOutPerm coins))).length = k + 2 := by
        simp [length_inLabel, length_outLabel]
      exact List.drop_left' hlen_w
    have hpeq : (!coinInPerm coins) = x.headD false := by
      revert hxp; cases x.headD false <;> cases coinInPerm coins <;> decide
    simp only [↓reduceIte]
    rw [hrow, hpeq]
    apply List.ext_getElem (by simp [length_inLabel, length_outLabel])
    intro i hi1 hi2
    simp only [List.getElem_zipWith]
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem baseGateScheme_isValid : baseGateScheme.IsValid where
  length k _ f f' _ g hg g' hg' := by
    obtain ⟨coins, _, rfl⟩ := baseGateScheme.mem_support_eval_garble_iff.mp hg
    obtain ⟨coins', _, rfl⟩ := baseGateScheme.mem_support_eval_garble_iff.mp hg'
    simp [baseGateScheme, baseGateFn, baseGateEncInfo, length_inLabel, length_outLabel]
  nonDegenerate k _ f f' _ coins _ := by
    simp [baseGateScheme, baseGateEncInfo]
  correct k _ f x hx g hg := by
    obtain ⟨coins, _, rfl⟩ := baseGateScheme.mem_support_eval_garble_iff.mp hg
    have hev := eval_baseGate_eq k f coins x hx
    simp only [baseGateScheme] at hev ⊢
    rw [hev, parityDecode]
    have hlen : (outLabel k coins ((x.headD false ^^ f) ^^ coinOutPerm coins)).length = k + 2 :=
      length_outLabel _ _ _
    have hne : (outLabel k coins ((x.headD false ^^ f) ^^ coinOutPerm coins)).isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff]
      omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hcol : (outLabel k coins ((x.headD false ^^ f) ^^ coinOutPerm coins)).getD
        ((outLabel k coins ((x.headD false ^^ f) ^^ coinOutPerm coins)).length - 1) false =
        ((x.headD false ^^ f) ^^ coinOutPerm coins) := by
      simp [outLabel, coinOutKey, List.getD_eq_getElem?_getD]
    rw [hcol]
    cases x.headD false <;> cases f <;> cases coinOutPerm coins <;> rfl

theorem baseGateScheme_wellTyped : baseGateScheme.WellTyped :=
  ⟨fun _ _ _ => rfl,
   fun _ _ _ _ _ Y y hy => by
     simp only [baseGateScheme, parityDecode] at hy
     split_ifs at hy with he
     · simp at hy
     · rw [Option.mem_def] at hy
       cases Option.some.inj hy
       rfl⟩

private theorem zipWithXor_polyTime {γ : Type} {enc : γ ↪ List Bool} {a b : γ → List Bool}
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => List.zipWith xor (a x) (b x)) enc encBits := by
  have haL := (bits_encList_polyTime encBool).1.comp ha
  have hbL := (bits_encList_polyTime encBool).1.comp hb
  have hz := (ComputableInPolyTime.zip encBool encBool).comp (haL.prod hbL)
  have hm := (ComputableInPolyTime.map ComputableInPolyTime.bool_xor).comp hz
  have hbits := (bits_encList_polyTime encBool).2.comp hm
  convert hbits using 1
  funext x
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

private theorem coinInKey_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {k : γ → ℕ} {c : γ → List Bool} {col : γ → Bool}
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime c enc encBits)
    (hcol : ComputableInPolyTime col enc encBool) :
    ComputableInPolyTime (fun a => coinInKey (k a) (c a) (col a)) enc encBits :=
  ComputableInPolyTime.bitsRowWithInput (ComputableInPolyTime.unary_add' hk (.const 1))
    (hcol.ite (.const 1) (.const 0)) (ComputableInPolyTime.bitsDropWithInput hc (.const 2))

private theorem coinOutKey_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {k : γ → ℕ} {c : γ → List Bool} {col : γ → Bool}
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime c enc encBits)
    (hcol : ComputableInPolyTime col enc encBool) :
    ComputableInPolyTime (fun a => coinOutKey (k a) (c a) (col a)) enc encBits :=
  ComputableInPolyTime.bitsRowWithInput (ComputableInPolyTime.unary_add' hk (.const 1))
    (hcol.ite (.const 3) (.const 2)) (ComputableInPolyTime.bitsDropWithInput hc (.const 2))

private theorem baseGate_polyTime : baseGateScheme.IsEfficient encBool := by
  have hk0 : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => p.1)
      (encProd encUnary (encProd encBool encBits)) encUnary := by fun_prop
  have hperm0 : ∀ {γ : Type} {enc : γ ↪ List Bool} (c : γ → List Bool),
      ComputableInPolyTime c enc encBits →
      ComputableInPolyTime (fun a => coinInPerm (c a)) enc encBool := by
    intro γ enc c hc; unfold coinInPerm; polytime
  have hperm1 : ∀ {γ : Type} {enc : γ ↪ List Bool} (c : γ → List Bool),
      ComputableInPolyTime c enc encBits →
      ComputableInPolyTime (fun a => coinOutPerm (c a)) enc encBool := by
    intro γ enc c hc; unfold coinOutPerm; polytime
  have hinLab : ∀ {γ : Type} {enc : γ ↪ List Bool} (k : γ → ℕ) (c : γ → List Bool)
      (col : γ → Bool),
      ComputableInPolyTime k enc encUnary → ComputableInPolyTime c enc encBits →
      ComputableInPolyTime col enc encBool →
      ComputableInPolyTime (fun a => inLabel (k a) (c a) (col a)) enc encBits := by
    intro γ enc k c col hk hc hcol
    exact ComputableInPolyTime.bitsAppend (coinInKey_polyTime hk hc hcol)
      (ComputableInPolyTime.bitsCons hcol (.const []))
  refine ⟨.const 1, .const 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcoin : ComputableInPolyTime (fun p : ℕ × Bool => 2 + 4 * (p.1 + 1))
        (encProd encUnary encBool) encUnary :=
      ComputableInPolyTime.unary_add' (.const 2)
        (ComputableInPolyTime.unary_mul' (.const 4)
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _) (.const 1)))
    exact hcoin.of_enc_eq fun _ => rfl
  · let E := encProd encUnary (encProd encBool encBits)
    have hb : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => p.2.1) E encBool := by
      fun_prop
    have hc : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => p.2.2) E encBits := by
      fun_prop
    have hp0 := hperm0 _ hc
    have hp1 := hperm1 _ hc
    have hl0 := hinLab _ _ (fun _ => false) hk0 hc (.const false)
    have hl1 := hinLab _ _ (fun _ => true) hk0 hc (.const true)
    have hlp := hinLab _ _ (fun p => coinInPerm p.2.2) hk0 hc hp0
    have hlnp := hinLab _ _ (fun p => !(coinInPerm p.2.2)) hk0 hc
      (ComputableInPolyTime.bool_not.comp hp0)
    have ho0col : ComputableInPolyTime
        (fun p : ℕ × Bool × List Bool => coinInPerm p.2.2 ^^ p.2.1 ^^ coinOutPerm p.2.2) E
        encBool :=
      ComputableInPolyTime.bool_xor.comp
        ((ComputableInPolyTime.bool_xor.comp (hp0.prod hb)).prod hp1)
    have ho1col : ComputableInPolyTime
        (fun p : ℕ × Bool × List Bool => !(coinInPerm p.2.2) ^^ p.2.1 ^^ coinOutPerm p.2.2) E
        encBool :=
      ComputableInPolyTime.bool_xor.comp
        ((ComputableInPolyTime.bool_xor.comp
          ((ComputableInPolyTime.bool_not.comp hp0).prod hb)).prod hp1)
    have ho0 := ComputableInPolyTime.bitsAppend (coinOutKey_polyTime hk0 hc ho0col)
      (ComputableInPolyTime.bitsCons ho0col (.const []))
    have ho1 := ComputableInPolyTime.bitsAppend (coinOutKey_polyTime hk0 hc ho1col)
      (ComputableInPolyTime.bitsCons ho1col (.const []))
    have hfn : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => baseGateFn p.1 p.2.1 p.2.2)
        E encBits := by
      unfold baseGateFn
      exact ComputableInPolyTime.bitsAppend (zipWithXor_polyTime hl0 ho0)
        (zipWithXor_polyTime hl1 ho1)
    have henc : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => baseGateEncInfo p.1 p.2.2)
        E encBits := by
      unfold baseGateEncInfo
      exact ComputableInPolyTime.bitsAppend hlp hlnp
    have hdec : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => [coinOutPerm p.2.2])
        E encBits :=
      ComputableInPolyTime.bitsCons hp1 (.const [])
    exact Scheme.encGarbled_mk_polyTime hfn henc hdec
  · unfold baseGateScheme baseGateEncode; polytime
  · unfold baseGateScheme baseGateEval
    have hF : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) (encProd encBits encBits)
        encBits := by fun_prop
    have hX : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) (encProd encBits encBits)
        encBits := by fun_prop
    have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length / 2)
        (encProd encBits encBits) encUnary :=
      ComputableInPolyTime.unary_div' (ComputableInPolyTime.length_bits_comp hF) (.const 2)
    have hc : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.getD (p.2.length - 1) false)
        (encProd encBits encBits) encBool := by polytime
    have hrow : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          if p.2.getD (p.2.length - 1) false then p.1.drop (p.1.length / 2)
          else p.1.take (p.1.length / 2))
        (encProd encBits encBits) encBits :=
      hc.ite (hF.bitsDropWithInput hw) (hF.bitsTakeWithInput hw)
    exact zipWithXor_polyTime hX hrow
  · unfold baseGateScheme parityDecode; polytime
  · have hb : ComputableInPolyTime (fun p : Bool × List Bool => p.1) (encProd encBool encBits)
        encBool := by fun_prop
    have hx : ComputableInPolyTime (fun p : Bool × List Bool => p.2) (encProd encBool encBits)
        encBits := by fun_prop
    have hx0 : ComputableInPolyTime (fun p : Bool × List Bool => p.2.headD false)
        (encProd encBool encBits) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hx
    exact ComputableInPolyTime.bitsCons (ComputableInPolyTime.bool_xor.comp (hx0.prod hb))
      (.const [])

/-- Output token specification for `baseGateScheme`: `(outLabel k coins q, outLabel k coins (!q))`
where `q = coinOutPerm coins`. -/
def tokenGateSpec : OutputTokenSpec Bool baseGateScheme where
  tokenLen k _ := k + 2
  tokens k _ coins :=
    [(outLabel k coins (coinOutPerm coins), outLabel k coins (!(coinOutPerm coins)))]
  tag _ := id

theorem tokenGateSpec_sound : tokenGateSpec.Sound where
  length_tokens _ _ _ _ _ := rfl
  tokenLen_pos _ _ _ _ := by simp [tokenGateSpec]
  token_lengths k _ _ coins _ p hp := by
    simp only [tokenGateSpec, List.mem_singleton] at hp
    subst hp
    exact ⟨length_outLabel _ _ _, length_outLabel _ _ _⟩
  tag_distinct k _ _ coins _ p hp := by
    simp only [tokenGateSpec, List.mem_singleton] at hp
    subst hp
    exact outLabel_perm_ne_not k coins (coinOutPerm coins)
  eval_eq_activeTokens k _ f coins _ x hx := by
    have hev := eval_baseGate_eq k f coins x hx
    simp only [baseGateScheme, tokenGateSpec] at hev ⊢
    rw [hev]
    cases hbit : x.headD false ^^ f <;> simp
  tag_lengths_eq _ _ _ _ _ _ _ _ _ := by
    simp [tokenGateSpec, length_outLabel]
  nonDegenerate _ _ _ _ _ _ _ := ⟨rfl, rfl⟩

/-- The token-checked 1-gate scheme `baseGateScheme.withTokenDecoding tokenGateSpec`. -/
def tokenGateScheme : Scheme Bool := baseGateScheme.withTokenDecoding tokenGateSpec

theorem tokenGateScheme_isValid : tokenGateScheme.IsValid :=
  baseGateScheme_isValid.withTokenDecoding baseGateScheme_wellTyped tokenGateSpec_sound

theorem tokenGateScheme_wellTyped : tokenGateScheme.WellTyped :=
  baseGateScheme_wellTyped.withTokenDecoding tokenGateSpec_sound

private theorem tokenGateSpec_tokens_polyTime :
    ComputableInPolyTime (fun (k, f, coins) => tokenGateSpec.tokens k f coins)
      (encProd encUnary (encProd encBool encBits)) (encList (encProd encBits encBits)) := by
  let E := encProd encUnary (encProd encBool encBits)
  have hk : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => p.1) E encUnary :=
    ComputableInPolyTime.fst encUnary (encProd encBool encBits)
  have hc : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => p.2.2) E encBits :=
    (ComputableInPolyTime.snd encBool encBits).comp
      (ComputableInPolyTime.snd encUnary (encProd encBool encBits))
  have hp1 : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => coinOutPerm p.2.2) E encBool :=
    ComputableInPolyTime.bitsGetDWithInput hc (.const 1) false
  have houtLab : ∀ (col : (ℕ × Bool × List Bool) → Bool),
      ComputableInPolyTime col E encBool →
      ComputableInPolyTime (fun p => outLabel p.1 p.2.2 (col p)) E encBits :=
    fun col hcol => ComputableInPolyTime.bitsAppend (coinOutKey_polyTime hk hc hcol)
      (ComputableInPolyTime.bitsCons hcol (.const []))
  have hp := (houtLab _ hp1).prod (houtLab _ (ComputableInPolyTime.bool_not.comp hp1))
  have hcons := (ComputableInPolyTime.cons (encProd encBits encBits)).comp
    (hp.prod (.const ([] : List (List Bool × List Bool))))
  convert hcons using 1
  funext ⟨_, _, _⟩
  rfl

theorem tokenGateScheme_isEfficient : tokenGateScheme.IsEfficient encBool :=
  baseGate_polyTime.withTokenDecoding
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _) (.const 2))
    tokenGateSpec_tokens_polyTime (ComputableInPolyTime.snd _ _)

theorem tokenGateScheme_outputSimulatable : tokenGateScheme.OutputSimulatable :=
  outputSimulatable_withTokenDecoding rfl tokenGateSpec_sound

/-! ### Coin tuple equivalence for `tokenGateScheme` security proofs -/

private abbrev GateCoins (k : ℕ) :=
  Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1) × BitString (k + 1)

private def packCoins (k : ℕ) (c : GateCoins k) : BitString (baseGateCoinLen k) :=
  fun i =>
    if h0 : i.val = 0 then c.1
    else if h1 : i.val = 1 then c.2.1
    else if h2 : i.val < 2 + (k + 1) then c.2.2.1 ⟨i.val - 2, by omega⟩
    else if h3 : i.val < 2 + 2 * (k + 1) then c.2.2.2.1 ⟨i.val - (2 + (k + 1)), by omega⟩
    else if h4 : i.val < 2 + 3 * (k + 1) then c.2.2.2.2.1 ⟨i.val - (2 + 2 * (k + 1)), by omega⟩
    else c.2.2.2.2.2 ⟨i.val - (2 + 3 * (k + 1)), by
      have := i.isLt; simp [baseGateCoinLen] at this; omega⟩

private def unpackCoins (k : ℕ) (w : BitString (baseGateCoinLen k)) : GateCoins k :=
  (w ⟨0, by simp [baseGateCoinLen]⟩,
   w ⟨1, by simp [baseGateCoinLen]; omega⟩,
   fun j => w ⟨2 + j.val, by have := j.isLt; simp [baseGateCoinLen]; omega⟩,
   fun j => w ⟨2 + (k + 1) + j.val, by have := j.isLt; simp [baseGateCoinLen]; omega⟩,
   fun j => w ⟨2 + 2 * (k + 1) + j.val, by have := j.isLt; simp [baseGateCoinLen]; omega⟩,
   fun j => w ⟨2 + 3 * (k + 1) + j.val, by have := j.isLt; simp [baseGateCoinLen]; omega⟩)

private theorem packCoins_zero {k : ℕ} (c : GateCoins k)
    (h : 0 < baseGateCoinLen k := by simp [baseGateCoinLen]) :
    packCoins k c ⟨0, h⟩ = c.1 := by
  simp [packCoins]

private theorem packCoins_one {k : ℕ} (c : GateCoins k)
    (h : 1 < baseGateCoinLen k := by simp [baseGateCoinLen]; omega) :
    packCoins k c ⟨1, h⟩ = c.2.1 := by
  simp [packCoins]

private theorem packCoins_in0 {k : ℕ} (c : GateCoins k) (j : Fin (k + 1))
    (h : 2 + j.val < baseGateCoinLen k) :
    packCoins k c ⟨2 + j.val, h⟩ = c.2.2.1 j := by
  obtain ⟨jv, hjv⟩ := j
  dsimp [packCoins, baseGateCoinLen] at h ⊢
  split_ifs <;> first | omega | exact congrArg c.2.2.1 (Fin.ext (by dsimp; omega))

private theorem packCoins_in1 {k : ℕ} (c : GateCoins k) (j : Fin (k + 1))
    (h : 2 + (k + 1) + j.val < baseGateCoinLen k) :
    packCoins k c ⟨2 + (k + 1) + j.val, h⟩ = c.2.2.2.1 j := by
  obtain ⟨jv, hjv⟩ := j
  dsimp [packCoins, baseGateCoinLen] at h ⊢
  split_ifs <;> first | omega | exact congrArg c.2.2.2.1 (Fin.ext (by dsimp; omega))

private theorem packCoins_out0 {k : ℕ} (c : GateCoins k) (j : Fin (k + 1))
    (h : 2 + 2 * (k + 1) + j.val < baseGateCoinLen k) :
    packCoins k c ⟨2 + 2 * (k + 1) + j.val, h⟩ = c.2.2.2.2.1 j := by
  obtain ⟨jv, hjv⟩ := j
  dsimp [packCoins, baseGateCoinLen] at h ⊢
  split_ifs <;> first | omega | exact congrArg c.2.2.2.2.1 (Fin.ext (by dsimp; omega))

private theorem packCoins_out1 {k : ℕ} (c : GateCoins k) (j : Fin (k + 1))
    (h : 2 + 3 * (k + 1) + j.val < baseGateCoinLen k) :
    packCoins k c ⟨2 + 3 * (k + 1) + j.val, h⟩ = c.2.2.2.2.2 j := by
  obtain ⟨jv, hjv⟩ := j
  dsimp [packCoins, baseGateCoinLen] at h ⊢
  split_ifs <;> first | omega | exact congrArg c.2.2.2.2.2 (Fin.ext (by dsimp; omega))

private def gateCoinsEquiv (k : ℕ) : GateCoins k ≃ BitString (baseGateCoinLen k) where
  toFun := packCoins k
  invFun := unpackCoins k
  left_inv c := by
    rcases c with ⟨p, q, K0, K1, T0, T1⟩
    refine Prod.ext (packCoins_zero _) (Prod.ext (packCoins_one _)
      (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · funext j; exact packCoins_in0 _ j (by have := j.isLt; simp [baseGateCoinLen]; omega)
    · funext j; exact packCoins_in1 _ j (by have := j.isLt; simp [baseGateCoinLen]; omega)
    · funext j; exact packCoins_out0 _ j (by have := j.isLt; simp [baseGateCoinLen]; omega)
    · funext j; exact packCoins_out1 _ j (by have := j.isLt; simp [baseGateCoinLen]; omega)
  right_inv w := by
    funext i
    obtain ⟨iv, hiv⟩ := i
    have hlen : iv < 2 + 4 * (k + 1) := by simpa [baseGateCoinLen] using hiv
    simp only [packCoins, unpackCoins]
    split_ifs <;> exact congrArg w (Fin.ext (by dsimp; omega))

private theorem coinInPerm_pack {k : ℕ} (c : GateCoins k) :
    coinInPerm (List.ofFn (packCoins k c)) = c.1 := by
  have hlen : 0 < (List.ofFn (packCoins k c)).length := by
    rw [List.length_ofFn]; simp [baseGateCoinLen]
  rw [coinInPerm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_ofFn]
  exact packCoins_zero c

private theorem coinOutPerm_pack {k : ℕ} (c : GateCoins k) :
    coinOutPerm (List.ofFn (packCoins k c)) = c.2.1 := by
  have hlen : 1 < (List.ofFn (packCoins k c)).length := by
    rw [List.length_ofFn]; simp [baseGateCoinLen]; omega
  rw [coinOutPerm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_ofFn]
  exact packCoins_one c

private theorem coinInKey_pack {k : ℕ} (c : GateCoins k) (col : Bool) :
    coinInKey k (List.ofFn (packCoins k c)) col =
      List.ofFn (if col then c.2.2.2.1 else c.2.2.1) := by
  apply List.ext_getElem (by simp [coinInKey])
  intro i hi1 hi2
  have hi : i < k + 1 := by simpa [coinInKey] using hi1
  have hlen : 2 + (if col then 1 else 0) * (k + 1) + i <
      (List.ofFn (packCoins k c)).length := by
    rw [List.length_ofFn]; simp only [baseGateCoinLen]; cases col <;> (simp; omega)
  have hget : (coinInKey k (List.ofFn (packCoins k c)) col)[i]'hi1 =
      (coinInKey k (List.ofFn (packCoins k c)) col).getD i false := by
    simp [List.getD_eq_getElem?_getD, hi1]
  rw [hget, coinInKey, BitString.getD_listRow hi, List.getD_eq_getElem?_getD, List.getElem?_drop,
    ← Nat.add_assoc, List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn,
    List.getElem_ofFn]
  cases col
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
    exact packCoins_in0 c ⟨i, hi⟩ (by simp [baseGateCoinLen]; omega)
  · simp only [↓reduceIte, Nat.one_mul]
    exact packCoins_in1 c ⟨i, hi⟩ (by simp [baseGateCoinLen]; omega)

private theorem coinOutKey_pack {k : ℕ} (c : GateCoins k) (col : Bool) :
    coinOutKey k (List.ofFn (packCoins k c)) col =
      List.ofFn (if col then c.2.2.2.2.2 else c.2.2.2.2.1) := by
  apply List.ext_getElem (by simp [coinOutKey])
  intro i hi1 hi2
  have hi : i < k + 1 := by simpa [coinOutKey] using hi1
  have hlen : 2 + (if col then 3 else 2) * (k + 1) + i <
      (List.ofFn (packCoins k c)).length := by
    rw [List.length_ofFn]; simp only [baseGateCoinLen]; cases col <;> (simp; omega)
  have hget : (coinOutKey k (List.ofFn (packCoins k c)) col)[i]'hi1 =
      (coinOutKey k (List.ofFn (packCoins k c)) col).getD i false := by
    simp [List.getD_eq_getElem?_getD, hi1]
  rw [hget, coinOutKey, BitString.getD_listRow hi, List.getD_eq_getElem?_getD, List.getElem?_drop,
    ← Nat.add_assoc, List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn,
    List.getElem_ofFn]
  cases col
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact packCoins_out0 c ⟨i, hi⟩ (by simp [baseGateCoinLen]; omega)
  · simp only [↓reduceIte]
    exact packCoins_out1 c ⟨i, hi⟩ (by simp [baseGateCoinLen]; omega)

/-- One-time-pad involution masking the inactive input key `K_{!(x ^^ p)}` with the inactive
output key `T_{!(x ^^ b) ^^ q}` so that `(F, X)` is completely independent of
`T_{!(x ^^ b) ^^ q}`. -/
private def otpMaskInactiveEquiv (k : ℕ) (b x : Bool) : GateCoins k ≃ GateCoins k where
  toFun c :=
    let p := c.1; let q := c.2.1; let K0 := c.2.2.1; let K1 := c.2.2.2.1
    let T0 := c.2.2.2.2.1; let T1 := c.2.2.2.2.2
    let colIn := x ^^ p
    let colOut := (x ^^ b) ^^ q
    let T_inact := if !colOut then T1 else T0
    if colIn then (p, q, K0 + T_inact, K1, T0, T1)
    else (p, q, K0, K1 + T_inact, T0, T1)
  invFun c :=
    let p := c.1; let q := c.2.1; let K0 := c.2.2.1; let K1 := c.2.2.2.1
    let T0 := c.2.2.2.2.1; let T1 := c.2.2.2.2.2
    let colIn := x ^^ p
    let colOut := (x ^^ b) ^^ q
    let T_inact := if !colOut then T1 else T0
    if colIn then (p, q, K0 + T_inact, K1, T0, T1)
    else (p, q, K0, K1 + T_inact, T0, T1)
  left_inv c := by
    rcases c with ⟨p, q, K0, K1, T0, T1⟩
    dsimp only
    by_cases h : x ^^ p <;> simp [h, add_assoc]
  right_inv c := by
    rcases c with ⟨p, q, K0, K1, T0, T1⟩
    dsimp only
    by_cases h : x ^^ p <;> simp [h, add_assoc]

private def gateSplitOut {k : ℕ} (b x0 p q_out : Bool)
    (K0 K1 T_act T_inact : BitString (k + 1)) : GateCoins k :=
  (p, q_out, K0, K1,
    if (x0 ^^ b) ^^ q_out then T_inact else T_act,
    if (x0 ^^ b) ^^ q_out then T_act else T_inact)

private def gateSplitEquiv (k : ℕ) (b x0 : Bool) :
    (Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1)) ×
      BitString (k + 1) ≃ GateCoins k where
  toFun x := gateSplitOut b x0 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2
  invFun c := ((c.1, c.2.1, c.2.2.1, c.2.2.2.1,
    if (x0 ^^ b) ^^ c.2.1 then c.2.2.2.2.2 else c.2.2.2.2.1),
    if (x0 ^^ b) ^^ c.2.1 then c.2.2.2.2.1 else c.2.2.2.2.2)
  left_inv x := by
    rcases x with ⟨⟨p, q_out, K0, K1, Ta⟩, Ti⟩
    dsimp only; by_cases h : ((x0 ^^ b) ^^ q_out) = true <;> simp [gateSplitOut, h]
  right_inv c := by
    rcases c with ⟨p, q_out, K0, K1, T0, T1⟩
    dsimp only; by_cases h : ((x0 ^^ b) ^^ q_out) = true <;> simp [gateSplitOut, h]

private theorem obvView_otpMask_split_indep (k : ℕ) (b x0 p q_out : Bool)
    (K0 K1 T_act T_inact T_inact' : BitString (k + 1)) (input : List Bool)
    (hx0 : input.headD false = x0) :
    let equiv := otpMaskInactiveEquiv k b x0
    let c1 : GateCoins k := gateSplitOut b x0 p q_out K0 K1 T_act T_inact
    let c2 : GateCoins k := gateSplitOut b x0 p q_out K0 K1 T_act T_inact'
    let g1 := tokenGateScheme.gb k b (List.ofFn (packCoins k (equiv c1)))
    let g2 := tokenGateScheme.gb k b (List.ofFn (packCoins k (equiv c2)))
    ObvView.mk g1.fn (tokenGateScheme.encode g1.encInfo input) =
      ObvView.mk g2.fn (tokenGateScheme.encode g2.encInfo input) := by
  intro equiv c1 c2 g1 g2
  let mkCoins (Ti : BitString (k + 1)) : List Bool :=
    List.ofFn (packCoins k (equiv (gateSplitOut b x0 p q_out K0 K1 T_act Ti)))
  have hperm : ∀ Ti, coinInPerm (mkCoins Ti) = p ∧ coinOutPerm (mkCoins Ti) = q_out := by
    intro Ti
    have hp : (equiv (gateSplitOut b x0 p q_out K0 K1 T_act Ti)).1 = p ∧
        (equiv (gateSplitOut b x0 p q_out K0 K1 T_act Ti)).2.1 = q_out := by
      dsimp [equiv, otpMaskInactiveEquiv, gateSplitOut]; split_ifs <;> exact ⟨rfl, rfl⟩
    exact ⟨(coinInPerm_pack _).trans hp.1, (coinOutPerm_pack _).trans hp.2⟩
  have hrow_val : ∀ (Ti : BitString (k + 1)) (colIn : Bool),
      List.zipWith xor (inLabel k (mkCoins Ti) colIn)
        (outLabel k (mkCoins Ti) ((if colIn then !p else p) ^^ b ^^ q_out)) =
      List.ofFn ((if colIn then K1 else K0) +
          if colIn = (x0 ^^ p) then T_act else 0) ++
        [colIn ^^ ((if colIn then !p else p) ^^ b ^^ q_out)] := by
    intro Ti colIn
    simp only [mkCoins, inLabel, outLabel, coinInKey_pack, coinOutKey_pack]
    rw [List.zipWith_append (by simp), ← BitString.ofFn_add]
    congr 1
    congr 1
    funext i
    by_cases hact : colIn = (x0 ^^ p)
    · subst hact
      cases x0 <;> cases p <;> cases b <;> cases q_out <;>
        simp [equiv, otpMaskInactiveEquiv, gateSplitOut]
    · have hcol : colIn = !(x0 ^^ p) := by cases colIn <;> cases h : x0 ^^ p <;> simp_all
      subst hcol
      cases x0 <;> cases p <;> cases b <;> cases q_out <;>
        (simp only [equiv, otpMaskInactiveEquiv, gateSplitOut, Equiv.coe_fn_mk, Bool.xor_false,
          Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, Pi.add_apply, Pi.zero_apply];
         first | cases K0 i <;> cases Ti i <;> rfl | cases K1 i <;> cases Ti i <;> rfl)
  have hfn_eq : baseGateFn k b (mkCoins T_inact) = baseGateFn k b (mkCoins T_inact') := by
    simp only [baseGateFn, (hperm T_inact).1, (hperm T_inact).2,
      (hperm T_inact').1, (hperm T_inact').2]
    congr 1
    · exact (hrow_val T_inact false).trans (hrow_val T_inact' false).symm
    · exact (hrow_val T_inact true).trans (hrow_val T_inact' true).symm
  have henc_val : ∀ Ti : BitString (k + 1),
      baseGateEncode (baseGateEncInfo k (mkCoins Ti)) input =
        List.ofFn (if x0 ^^ p then K1 else K0) ++ [x0 ^^ p] := by
    intro Ti
    have hlen : (baseGateEncInfo k (mkCoins Ti)).length / 2 = k + 2 := by
      simp [baseGateEncInfo, length_inLabel]; omega
    rw [baseGateEncode, hlen, baseGateEncInfo, (hperm Ti).1, hx0]
    cases x0 <;> cases p <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [List.take_left' (by simp [length_inLabel])]
      simp [mkCoins, inLabel, coinInKey_pack, equiv, otpMaskInactiveEquiv, gateSplitOut]
    · rw [List.take_left' (by simp [length_inLabel])]
      simp [mkCoins, inLabel, coinInKey_pack, equiv, otpMaskInactiveEquiv, gateSplitOut]
    · rw [List.drop_left' (by simp [length_inLabel])]
      simp [mkCoins, inLabel, coinInKey_pack, equiv, otpMaskInactiveEquiv, gateSplitOut]
    · rw [List.drop_left' (by simp [length_inLabel])]
      simp [mkCoins, inLabel, coinInKey_pack, equiv, otpMaskInactiveEquiv, gateSplitOut]
  dsimp only [g1, g2, tokenGateScheme, Scheme.withTokenDecoding, baseGateScheme]
  exact congrArg₂ ObvView.mk hfn_eq ((henc_val T_inact).trans (henc_val T_inact').symm)

/-- Unconditional **authenticity** of `tokenGateScheme`: for every security parameter `k > 0` and
every adversary `A`, `Experiment.succProbability (autExperiment tokenGateScheme k A) ≤ 2^(-(k+1))`.
-/
theorem tokenGateScheme_autAdvantage_le {k : ℕ} (hk : 0 < k) {σ : Type} (A : AutAdversary Bool σ) :
    Experiment.succProbability (autExperiment tokenGateScheme k A) ≤ ((2 : ℝ≥0) ^ (k + 1))⁻¹ := by
  rw [autExperiment]
  refine Experiment.succProbability_bind_le_of_support _ _ fun ⟨q, st⟩ _ => ?_
  by_cases hlen : q.input.length = tokenGateScheme.inLen q.fn
  · simp only [hlen, ↓reduceIte]
    have hx1 : q.input.length = 1 := hlen
    let x0 := q.input.headD false
    let b := q.fn
    let equiv := (otpMaskInactiveEquiv k b x0)
    have hgarb : ProbComp.eval (tokenGateScheme.garble k b) =
        (PMF.uniformOfFintype (GateCoins k)).map
          (fun c => tokenGateScheme.gb k b (List.ofFn (packCoins k (equiv c)))) := by
      rw [Scheme.eval_garble, BitString.uniformList]
      change (PMF.map List.ofFn (PMF.uniformOfFintype (BitString (baseGateCoinLen k)))).map
        (tokenGateScheme.gb k b) = _
      conv_lhs =>
        rw [← PMF.uniformOfFintype_map_equiv (gateCoinsEquiv k),
          ← PMF.uniformOfFintype_map_equiv equiv, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      rfl
    rw [Experiment.succProbability]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rw [hgarb, PMF.bind_map]
    let viewOf (c : GateCoins k) : ObvView :=
      let g := tokenGateScheme.gb k b (List.ofFn (packCoins k (equiv c)))
      ⟨g.fn, tokenGateScheme.encode g.encInfo q.input⟩
    have hview_indep : ∀ (p q_out : Bool) (K0 K1 T_act T_inact T_inact' : BitString (k + 1)),
        viewOf (gateSplitOut b x0 p q_out K0 K1 T_act T_inact) =
          viewOf (gateSplitOut b x0 p q_out K0 K1 T_act T_inact') :=
      fun p q_out K0 K1 T_act T_inact T_inact' =>
        obvView_otpMask_split_indep k b x0 p q_out K0 K1 T_act T_inact T_inact' q.input rfl
    let splitOut := @gateSplitOut k b x0
    let splitEquiv := gateSplitEquiv k b x0
    rw [← PMF.uniformOfFintype_map_equiv splitEquiv, ← PMF.uniformOfFintype_prod,
      PMF.bind_map, PMF.bind_bind]
    rw [← Game.advantage_pure_false]
    conv_lhs =>
      arg 2
      rw [← PMF.bind_const
        (PMF.uniformOfFintype
          (Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1)))
        (PMF.pure false)]
    refine Game.advantage_bind_le_of_support _ _ _ fun pre _ => ?_
    rw [Game.advantage_pure_false]
    simp only [PMF.bind_map, Function.comp_def]
    rcases pre with ⟨p, q_out, K0, K1, T_act⟩
    let v := viewOf (splitOut p q_out K0 K1 T_act 0)
    have hv_eq : ∀ T_inact : BitString (k + 1), viewOf (splitOut p q_out K0 K1 T_act T_inact) = v :=
      fun T_inact => hview_indep p q_out K0 K1 T_act T_inact 0
    have hswap : ((PMF.uniformOfFintype (BitString (k + 1))).bind fun T_inact =>
        (ProbComp.eval (A.guess st (viewOf (splitOut p q_out K0 K1 T_act T_inact)))).bind
          fun forged => PMF.pure ((forged != tokenGateScheme.evalGarbled
            (viewOf (splitOut p q_out K0 K1 T_act T_inact)).fn
            (viewOf (splitOut p q_out K0 K1 T_act T_inact)).input) &&
            (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
              (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome)) =
        (ProbComp.eval (A.guess st v)).bind fun forged =>
          (PMF.uniformOfFintype (BitString (k + 1))).bind fun T_inact =>
            PMF.pure ((forged != tokenGateScheme.evalGarbled v.fn v.input) &&
              (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
                (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome) := by
      simp_rw [hv_eq]
      exact PMF.bind_comm _ _ _
    change Game.succProbability ((PMF.uniformOfFintype (BitString (k + 1))).bind fun T_inact =>
        (ProbComp.eval (A.guess st (viewOf (splitOut p q_out K0 K1 T_act T_inact)))).bind
          fun forged => PMF.pure ((forged != tokenGateScheme.evalGarbled
            (viewOf (splitOut p q_out K0 K1 T_act T_inact)).fn
            (viewOf (splitOut p q_out K0 K1 T_act T_inact)).input) &&
            (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
              (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome)) ≤ _
    rw [hswap]
    rw [← Game.advantage_pure_false]
    conv_lhs => arg 2; rw [← PMF.bind_const (ProbComp.eval (A.guess st v)) (PMF.pure false)]
    refine Game.advantage_bind_le_of_support _ _ _ fun forged _ => ?_
    rw [Game.advantage_pure_false]
    let target : BitString (k + 1) := BitString.ofList (k + 1) forged
    have hhit : ∀ T_inact : BitString (k + 1), T_inact ≠ target →
        ((forged != tokenGateScheme.evalGarbled v.fn v.input) &&
          (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
            (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome) = false := by
      intro T_inact hne_T
      by_cases hev_ne : forged = tokenGateScheme.evalGarbled v.fn v.input
      · simp [hev_ne]
      · have hbne : (forged != tokenGateScheme.evalGarbled v.fn v.input) = true :=
          bne_iff_ne.mpr hev_ne
        rw [hbne, Bool.true_and]
        by_contra hsome
        have hsome' : (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
            (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome =
            true := by
          cases hdec : (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
              (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome <;>
            simp_all
        obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hsome'
        let coins' := List.ofFn (packCoins k (equiv (splitOut p q_out K0 K1 T_act T_inact)))
        have hc' : coins'.length = baseGateScheme.coinLen k 1 1 1 := by
          dsimp only [coins']
          rw [List.length_ofFn]
          rfl
        have hev_ne' : forged ≠ baseGateScheme.evalGarbled (baseGateScheme.gb k b coins').fn
            (baseGateScheme.encode (baseGateScheme.gb k b coins').encInfo q.input) := by
          rw [← hv_eq T_inact] at hev_ne
          simpa [coins', viewOf, tokenGateScheme, Scheme.withTokenDecoding] using hev_ne
        have hwit := decode_withTokenDecoding_forgery_witness baseGateScheme_wellTyped
          tokenGateSpec_sound hk hc' hx1 hev_ne' hy'
        obtain ⟨o, ho_ne, ho_tag⟩ := hwit
        dsimp only [baseGateScheme, tokenGateSpec] at o ho_ne ho_tag
        have ho0 : o = 0 := Fin.eq_zero o
        subst ho0
        have hrow_eq : BitString.listRow (k + 2) 0 forged = forged := by
          obtain ⟨_, _, hpos⟩ := (decode_withTokenDecoding_eq_some_iff tokenGateSpec_sound hk hc'
            forged y').mp hy'
          obtain ⟨hf_len, _⟩ := hpos (by simp [baseGateScheme])
          simp [BitString.listRow, baseGateScheme, tokenGateSpec, hf_len]
        simp only [List.getD_eq_getElem?_getD, Fin.val_zero,
          List.getElem?_cons_zero, Option.getD_some, id_eq] at ho_ne ho_tag
        rw [hrow_eq] at ho_ne ho_tag
        have hx0_def : q.input.headD false = x0 := rfl
        rw [hx0_def] at ho_ne
        have hq_eq : coinOutPerm coins' = q_out := by
          rw [coinOutPerm_pack]
          dsimp [equiv, otpMaskInactiveEquiv, splitOut, gateSplitOut]
          split_ifs <;> rfl
        rw [hq_eq] at ho_ne ho_tag
        have hforged_inact : forged = outLabel k coins' (!((x0 ^^ b) ^^ q_out)) := by
          cases hxb : x0 ^^ b
          · simp only [hxb, Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at ho_ne ⊢
            rcases ho_tag with h0 | h1
            · exact absurd h0 ho_ne
            · exact h1
          · simp only [hxb, ↓reduceIte, Bool.true_xor, Bool.not_not] at ho_ne ⊢
            rcases ho_tag with h0 | h1
            · exact h0
            · exact absurd h1 ho_ne
        have hkey_take : BitString.ofList (k + 1) forged =
            BitString.ofList (k + 1) (coinOutKey k coins' (!((x0 ^^ b) ^^ q_out))) := by
          rw [hforged_inact]
          simp only [outLabel]
          have hle : k + 1 ≤ (coinOutKey k coins' (!((x0 ^^ b) ^^ q_out))).length := by
            simp [coinOutKey]
          exact BitString.ofList_append_of_le hle _
        have hkey_T : BitString.ofList (k + 1) (coinOutKey k coins' (!((x0 ^^ b) ^^ q_out))) =
            T_inact := by
          rw [coinOutKey_pack]
          have hT_eq : (if !((x0 ^^ b) ^^ q_out) then
              (equiv (splitOut p q_out K0 K1 T_act T_inact)).2.2.2.2.2
              else (equiv (splitOut p q_out K0 K1 T_act T_inact)).2.2.2.2.1) = T_inact := by
            dsimp only [equiv, splitOut]
            generalize x0 = x0'
            generalize b = b'
            cases x0' <;> cases b' <;> cases p <;> cases q_out <;>
              simp [otpMaskInactiveEquiv, gateSplitOut]
          rw [hT_eq, BitString.ofList_ofFn]
        exact hne_T (hkey_T.symm.trans hkey_take.symm)
    have hle_single : Game.succProbability ((PMF.uniformOfFintype (BitString (k + 1))).bind
        fun T_inact => PMF.pure ((forged != tokenGateScheme.evalGarbled v.fn v.input) &&
          (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
            (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome)) ≤
        (Fintype.card (BitString (k + 1)) : ℝ≥0)⁻¹ := by
      have hadv := Game.advantage_bind_uniformOfFintype_of_ne_le target
        (fun T_inact => PMF.pure ((forged != tokenGateScheme.evalGarbled v.fn v.input) &&
          (tokenGateScheme.decode (tokenGateScheme.gb k b (List.ofFn (packCoins k
            (equiv (splitOut p q_out K0 K1 T_act T_inact))))).decInfo forged).isSome))
        (PMF.pure false) (fun T hne => by simp [hhit T hne])
      rwa [Game.advantage_pure_false] at hadv
    simpa [Experiment.succProbability, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      hle_single
  · simp only [hlen, ↓reduceIte]
    simp [Experiment.succProbability, Game.succProbability]

/-- Asymptotic authenticity (`Scheme.AutSecure`) of `tokenGateScheme`. -/
theorem tokenGateScheme_autSecure : tokenGateScheme.AutSecure encBool := by
  intro σ encσ A _
  refine negligible_of_eventually_le (negligible_inv_two_pow_of_le (fun k => Nat.le_succ k)) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  simpa [one_div] using tokenGateScheme_autAdvantage_le hk (A k)

/-- Uniform strict PPT obliviousness simulator for `baseGateScheme` / `tokenGateScheme`:
samples uniform `(c0, c1)` and three uniform `(k + 1)`-bit strings for `X`, `row₀`, `row₁`. -/
noncomputable def tokenGateObvSim (k : ℕ) (_ : Unit) : ProbComp ObvView := do
  let c0 ← ProbComp.uniform Bool
  let c1 ← ProbComp.uniform Bool
  let kX ← BitString.sampleList (k + 1)
  let kR0 ← BitString.sampleList (k + 1)
  let kR1 ← BitString.sampleList (k + 1)
  pure ⟨(kR0 ++ [c1]) ++ (kR1 ++ [c1]), kX ++ [c0]⟩

private theorem tokenGateObvSim_isPPT :
    IsPPTOn (encProd encUnary encUnit) encObvView
      (fun (k, φ) => tokenGateObvSim k φ) := by
  unfold tokenGateObvSim
  have hbool : IsPPTOn (encProd encUnary encUnit) encBool (fun _ => ProbComp.uniform Bool) :=
    Probability.isPPTOn_uniform_bool _
  have hkeys : IsPPTOn (encProd encUnary encUnit) encBits
      (fun (k, _) => BitString.sampleList (k + 1)) := by
    refine Probability.isPPTOn_sampleList.preprocess ?_
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _) (.const 1)
  refine hbool.bind_with ?_
  refine (Probability.isPPTOn_uniform_bool _).bind_with ?_
  refine (hkeys.preprocess (ComputableInPolyTime.fst _ _ |>.comp
    (ComputableInPolyTime.fst _ _))).bind_with ?_
  refine (hkeys.preprocess (ComputableInPolyTime.fst _ _ |>.comp
    (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _)))).bind_with ?_
  refine (hkeys.preprocess (ComputableInPolyTime.fst _ _ |>.comp
    (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _ |>.comp
      (ComputableInPolyTime.fst _ _))))).bind_with ?_
  refine ComputableInPolyTime.isPPTOn ?_
  let EG := encProd (encProd (encProd (encProd (encProd (encProd encUnary encUnit) encBool)
    encBool) encBits) encBits) encBits
  have hc0 : ComputableInPolyTime (fun p => p.1.1.1.1.2) EG encBool := by fun_prop
  have hc1 : ComputableInPolyTime (fun p => p.1.1.1.2) EG encBool := by fun_prop
  have hkX : ComputableInPolyTime (fun p => p.1.1.2) EG encBits := by fun_prop
  have hkR0 : ComputableInPolyTime (fun p => p.1.2) EG encBits := by fun_prop
  have hkR1 : ComputableInPolyTime (fun p => p.2) EG encBits := by fun_prop
  have hF := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend hkR0 (ComputableInPolyTime.bitsCons hc1 (.const [])))
    (ComputableInPolyTime.bitsAppend hkR1 (ComputableInPolyTime.bitsCons hc1 (.const [])))
  have hX := ComputableInPolyTime.bitsAppend hkX (ComputableInPolyTime.bitsCons hc0 (.const []))
  exact (hF.prod hX).of_enc_eq fun _ => rfl

/-- Exact distributional equivalence of `tokenGateScheme.obvView k q` and `tokenGateObvSim k ()`
on every valid query `q.input.length = 1`. -/
theorem eval_obvView_tokenGateScheme (k : ℕ) (q : Query Bool) (hx : q.input.length = 1) :
    ProbComp.eval (tokenGateScheme.obvView k q) = ProbComp.eval (tokenGateObvSim k ()) := by
  have _ := hx
  let x0 := q.input.headD false
  let b := q.fn
  have hadd_cancel : ∀ a b : Bool, a + (b + a) = b := fun a b => by cases a <;> cases b <;> rfl
  let viewEquiv : GateCoins k ≃
      (Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1)) ×
        BitString (k + 1) :=
    { toFun c :=
        let p := c.1; let q_out := c.2.1; let K0 := c.2.2.1; let K1 := c.2.2.2.1
        let T0 := c.2.2.2.2.1; let T1 := c.2.2.2.2.2
        let c0 := x0 ^^ p
        let c1 := p ^^ b ^^ q_out
        let kX := if c0 then K1 else K0
        let kR0 := K0 + (if c1 then T1 else T0)
        let kR1 := K1 + (if !c1 then T1 else T0)
        let free := if c0 then K0 else K1
        ((c0, c1, kX, kR0, kR1), free)
      invFun s :=
        let c0 := s.1.1; let c1 := s.1.2.1
        let kX := s.1.2.2.1; let kR0 := s.1.2.2.2.1; let kR1 := s.1.2.2.2.2
        let free := s.2
        let p := c0 ^^ x0
        let q_out := c1 ^^ p ^^ b
        let K0 := if c0 then free else kX
        let K1 := if c0 then kX else free
        let Tc1 := kR0 + K0
        let Tnc1 := kR1 + K1
        let T0 := if c1 then Tnc1 else Tc1
        let T1 := if c1 then Tc1 else Tnc1
        (p, q_out, K0, K1, T0, T1)
      left_inv c := by
        rcases c with ⟨p, q_out, K0, K1, T0, T1⟩
        dsimp only
        have hx0p : ((x0 ^^ p) ^^ x0) = p := by cases x0 <;> cases p <;> rfl
        have hq' : ((p ^^ b ^^ q_out) ^^ ((x0 ^^ p) ^^ x0) ^^ b) = q_out := by
          cases x0 <;> cases p <;> cases b <;> cases q_out <;> rfl
        refine Prod.ext hx0p (Prod.ext hq' (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · funext i; cases x0 <;> cases p <;> simp
        · funext i; cases x0 <;> cases p <;> simp
        · funext i
          cases hq : p ^^ b ^^ q_out <;> cases hp : x0 ^^ p <;>
            (simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Pi.add_apply];
              first | cases K0 i <;> cases T0 i <;> rfl | cases K1 i <;> cases T0 i <;> rfl)
        · funext i
          cases hq : p ^^ b ^^ q_out <;> cases hp : x0 ^^ p <;>
            (simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Pi.add_apply];
              first | cases K0 i <;> cases T1 i <;> rfl | cases K1 i <;> cases T1 i <;> rfl)
      right_inv s := by
        rcases s with ⟨⟨c0, c1, kX, kR0, kR1⟩, free⟩
        dsimp only
        have hc0' : (x0 ^^ (c0 ^^ x0)) = c0 := by cases x0 <;> cases c0 <;> rfl
        have hc1' : ((c0 ^^ x0) ^^ b ^^ (c1 ^^ (c0 ^^ x0) ^^ b)) = c1 := by
          cases x0 <;> cases c0 <;> cases b <;> cases c1 <;> rfl
        refine Prod.ext (Prod.ext hc0' (Prod.ext hc1'
          (Prod.ext ?_ (Prod.ext ?_ ?_)))) ?_
        · funext i; cases c0 <;> simp
        · funext i
          rw [hc1']
          cases c1 <;> cases c0 <;>
            simp only [↓reduceIte, Bool.false_eq_true, Pi.add_apply, hadd_cancel]
        · funext i
          rw [hc1']
          cases c1 <;> cases c0 <;>
            simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
              Pi.add_apply, hadd_cancel]
        · funext i; cases c0 <;> simp }
  have hreal : ProbComp.eval (tokenGateScheme.obvView k q) =
      (PMF.uniformOfFintype
        (Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1))).map
        fun (c0, c1, kX, kR0, kR1) =>
          ⟨(List.ofFn kR0 ++ [c1]) ++ (List.ofFn kR1 ++ [c1]), List.ofFn kX ++ [c0]⟩ := by
    have hcoins : tokenGateScheme.coins k q.fn = baseGateCoinLen k := rfl
    rw [Scheme.obvView, ProbComp.eval_bind, Scheme.eval_garble, hcoins, BitString.uniformList]
    simp only [tokenGateScheme, Scheme.withTokenDecoding, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def]
    rw [← PMF.uniformOfFintype_map_equiv (gateCoinsEquiv k),
      ← PMF.uniformOfFintype_map_equiv viewEquiv.symm, PMF.map_comp, PMF.bind_map,
      ← PMF.uniformOfFintype_prod]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    have hconst : ∀ s : Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1),
        ∀ free : BitString (k + 1),
          (let g := baseGateScheme.gb k b (List.ofFn (packCoins k (viewEquiv.symm (s, free))))
           ObvView.mk g.fn (baseGateScheme.encode g.encInfo q.input)) =
          ⟨(List.ofFn s.2.2.2.1 ++ [s.2.1]) ++ (List.ofFn s.2.2.2.2 ++ [s.2.1]),
            List.ofFn s.2.2.1 ++ [s.1]⟩ := by
      intro ⟨c0, c1, kX, kR0, kR1⟩ free
      let c := viewEquiv.symm ((c0, c1, kX, kR0, kR1), free)
      have hpin : (coinInPerm (List.ofFn (packCoins k c))) = (c0 ^^ x0) := coinInPerm_pack c
      have hpout : (coinOutPerm (List.ofFn (packCoins k c))) = (c1 ^^ (c0 ^^ x0) ^^ b) :=
        coinOutPerm_pack c
      have hrow0 : List.zipWith xor (inLabel k (List.ofFn (packCoins k c)) false)
          (outLabel k (List.ofFn (packCoins k c)) (coinInPerm (List.ofFn (packCoins k c)) ^^ b ^^
            coinOutPerm (List.ofFn (packCoins k c)))) =
          List.ofFn kR0 ++ [c1] := by
        simp only [inLabel, outLabel, coinInKey_pack, coinOutKey_pack, hpin, hpout]
        rw [List.zipWith_append (by simp)]
        have hcol1 : ((c0 ^^ x0) ^^ b ^^ (c1 ^^ (c0 ^^ x0) ^^ b)) = c1 := by
          cases c0 <;> cases x0 <;> cases b <;> cases c1 <;> rfl
        rw [hcol1, ← BitString.ofFn_add]
        refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) ?_
        · cases c1 <;> cases c0 <;>
            (simp only [c, viewEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true,
              Pi.add_apply, hadd_cancel])
        · cases c1 <;> rfl
      have hrow1 : List.zipWith xor (inLabel k (List.ofFn (packCoins k c)) true)
          (outLabel k (List.ofFn (packCoins k c)) (!(coinInPerm (List.ofFn (packCoins k c))) ^^ b ^^
            coinOutPerm (List.ofFn (packCoins k c)))) =
          List.ofFn kR1 ++ [c1] := by
        simp only [inLabel, outLabel, coinInKey_pack, coinOutKey_pack, hpin, hpout]
        rw [List.zipWith_append (by simp)]
        have hcol1 : (!(c0 ^^ x0) ^^ b ^^ (c1 ^^ (c0 ^^ x0) ^^ b)) = !c1 := by
          cases c0 <;> cases x0 <;> cases b <;> cases c1 <;> rfl
        rw [hcol1, ← BitString.ofFn_add]
        refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) ?_
        · cases c1 <;> cases c0 <;>
            (simp only [c, viewEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true,
              Bool.not_true, Bool.not_false, Pi.add_apply, hadd_cancel])
        · cases c1 <;> rfl
      have henc : baseGateEncode (baseGateEncInfo k (List.ofFn (packCoins k c))) q.input =
          List.ofFn kX ++ [c0] := by
        have hlen : (baseGateEncInfo k (List.ofFn (packCoins k c))).length / 2 = k + 2 := by
          simp [baseGateEncInfo, length_inLabel]; omega
        rw [baseGateEncode, hlen, baseGateEncInfo]
        have hx0_eq : q.input.headD false = x0 := rfl
        rw [hx0_eq, hpin]
        cases hc0 : c0 <;> cases hx0 : x0 <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [List.take_left' (by simp [length_inLabel])]
          simp [inLabel, coinInKey_pack, c, viewEquiv, hc0]
        · rw [List.drop_left' (by simp [length_inLabel])]
          simp [inLabel, coinInKey_pack, c, viewEquiv, hc0]
        · rw [List.take_left' (by simp [length_inLabel])]
          simp [inLabel, coinInKey_pack, c, viewEquiv, hc0]
        · rw [List.drop_left' (by simp [length_inLabel])]
          simp [inLabel, coinInKey_pack, c, viewEquiv, hc0]
      simp only [baseGateScheme, baseGateFn]
      rw [hrow0, hrow1, henc]
    have hproj : ∀ s : Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1),
        (PMF.uniformOfFintype (BitString (k + 1))).bind
          (fun free => PMF.pure (ObvView.mk
            (baseGateScheme.gb k b (List.ofFn (packCoins k (viewEquiv.symm (s, free))))).fn
            (baseGateScheme.encode
              (baseGateScheme.gb k b
                (List.ofFn (packCoins k (viewEquiv.symm (s, free))))).encInfo
              q.input))) =
        PMF.pure ⟨(List.ofFn s.2.2.2.1 ++ [s.2.1]) ++ (List.ofFn s.2.2.2.2 ++ [s.2.1]),
          List.ofFn s.2.2.1 ++ [s.1]⟩ := by
      intro s
      refine (PMF.bind_const (PMF.uniformOfFintype (BitString (k + 1))) _).symm.trans ?_ |>.symm
      exact PMF.bind_congr_on_support _ _ _ fun free _ => (congrArg PMF.pure (hconst s free)).symm
    have hb_eq : q.fn = b := rfl
    rw [hb_eq]
    dsimp only [gateCoinsEquiv]
    exact (PMF.bind_congr_on_support _ _ _ fun s _ => hproj s).trans rfl
  have hsim : ProbComp.eval (tokenGateObvSim k ()) =
      (PMF.uniformOfFintype
        (Bool × Bool × BitString (k + 1) × BitString (k + 1) × BitString (k + 1))).map
        fun (c0, c1, kX, kR0, kR1) =>
          ⟨(List.ofFn kR0 ++ [c1]) ++ (List.ofFn kR1 ++ [c1]), List.ofFn kX ++ [c0]⟩ := by
    simp only [tokenGateObvSim, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind, ← PMF.uniformOfFintype_prod]
  exact hreal.trans hsim.symm

theorem obvSimAdvantage_tokenGateScheme_eq_zero (k : ℕ) {σ : Type} (B : ObvSimAdversary Bool σ) :
    Experiment.advantage
      (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) B false)
      (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) B true) = 0 := by
  have hexp : ProbComp.eval (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) B
      true) =
      ProbComp.eval (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) B
        false) := by
    simp only [obvSimExperiment, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨q, st⟩ _ => ?_
    by_cases hlen : q.input.length = tokenGateScheme.inLen q.fn
    · simp only [hlen, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind]
      rw [eval_obvView_tokenGateScheme k q hlen]
    · simp [hlen]
  rw [Experiment.advantage, hexp, Game.advantage_self]

theorem tokenGateScheme_obvSimSecureUniversal :
    tokenGateScheme.ObvSimSecureUniversal unitSideInfo encBool encUnit :=
  ⟨tokenGateObvSim, tokenGateObvSim_isPPT, fun _ _ B _ => by
    simp only [obvSimAdvantage_tokenGateScheme_eq_zero]
    exact negligible_zero⟩

theorem baseGateScheme_obvSimSecureUniversal :
    baseGateScheme.ObvSimSecureUniversal unitSideInfo encBool encUnit :=
  ⟨tokenGateObvSim, tokenGateObvSim_isPPT, fun _ _ B _ => by
    have h0 : ∀ k,
        Experiment.advantage
          (obvSimExperiment baseGateScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
          (obvSimExperiment baseGateScheme unitSideInfo k (tokenGateObvSim k) (B k) true) = 0 :=
      fun k => by
        have heq :
            Experiment.advantage
              (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
              (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) (B k) true) =
            Experiment.advantage
              (obvSimExperiment baseGateScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
              (obvSimExperiment baseGateScheme unitSideInfo k (tokenGateObvSim k) (B k) true) := by
          simp only [tokenGateScheme, obvSimExperiment, obvView_withTokenDecoding]
          rfl
        exact heq.symm.trans (obvSimAdvantage_tokenGateScheme_eq_zero k (B k))
    simp only [h0]
    exact negligible_zero⟩

/-! ## Boundary separations for `Scheme.OutputSimulatable` and non-identity `tag` -/

private theorem advantage_pure_true_uniform_bool_beq {α : Type} (d : PMF α) (f : α → Bool) :
    Game.advantage ((PMF.uniformOfFintype Bool).bind fun a =>
      d.bind fun v => PMF.pure (f v == a)) (PMF.pure true) = 1 / 2 := by
  have hfalse : ((PMF.uniformOfFintype Bool).bind fun a =>
      d.bind fun v => PMF.pure (f v == a)) = PMF.uniformOfFintype Bool := by
    have hlhs : ((PMF.uniformOfFintype Bool).bind fun a =>
        d.bind fun v => PMF.pure (f v == a)) =
        ((PMF.uniformOfFintype Bool).bind fun a => (d.map f).map (· == a)) := by
      congr 1 with a : 1
      simp [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    exact hlhs.trans (Game.uniform_bool_bind_map_beq_const _)
  rw [hfalse, Game.advantage_comm, Game.advantage_pure_true_left, Game.failProbability,
    PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_ofNat]
  norm_num

/-- A trivial 1-bit identity scheme whose garbled input `X` is `x` itself: it is unconditionally
output-simulatable (`reverse _ y := y`), yet fails `ObvSimSecure`. -/
def transparentScheme : Scheme Bool where
  inLen _ := 1
  outLen _ := 1
  size _ := 1
  ev _ x := x
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ x := x
  evalGarbled _ X := X
  decode _ Y := some Y

theorem transparentScheme_outputSimulatable : transparentScheme.OutputSimulatable :=
  ⟨fun _ y => y, ComputableInPolyTime.snd encBits encBits, fun _ _ _ _ _ _ _ => rfl⟩

theorem transparentScheme_not_obvSimSecure :
    ¬ transparentScheme.ObvSimSecure unitSideInfo encBool encUnit := by
  intro hobv
  let B : ℕ → ObvSimAdversary Bool Bool := fun _ =>
    { choose _ := do
        let b ← ProbComp.uniform Bool
        pure (⟨false, [b]⟩, b)
      guess b mview :=
        pure (match mview with
        | none => false
        | some view => view.input.headD false == b) }
  have hBPPT : TwoStage.IsPPT encUnit (encQuery Bool encBool) (encSilentOption encObvView) encBool
      encBool B := by
    refine ⟨?_, ?_⟩
    · refine (Probability.isPPTOn_uniform_bool _).bind_with ?_
      refine ComputableInPolyTime.isPPTOn ?_
      have hb : ComputableInPolyTime (fun p : (ℕ × Unit) × Bool => p.2)
          (encProd (encProd encUnary encUnit) encBool) encBool :=
        ComputableInPolyTime.snd _ _
      have hq : ComputableInPolyTime
          (fun p : (ℕ × Unit) × Bool => (⟨false, [p.2]⟩ : Query Bool))
          (encProd (encProd encUnary encUnit) encBool) (encQuery Bool encBool) :=
        ((ComputableInPolyTime.const false).prod
          (ComputableInPolyTime.bitsCons hb (.const []))).of_enc_eq fun _ => rfl
      exact hq.prod hb
    · refine ComputableInPolyTime.isPPTOn ?_
      let EI := encProd encUnary (encProd encBool (encSilentOption encObvView))
      have hb : ComputableInPolyTime (fun p : ℕ × Bool × Option ObvView => p.2.1) EI encBool := by
        fun_prop
      have hmv : ComputableInPolyTime (fun p : ℕ × Bool × Option ObvView => p.2.2) EI
          (encSilentOption encObvView) := by fun_prop
      have hsome : ComputableInPolyTime
          (fun p : (ℕ × Bool × Option ObvView) × ObvView => p.2.input.headD false == p.1.2.1)
          (encProd EI encObvView) encBool :=
        ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
          (encObvView_input_polyTime (ComputableInPolyTime.snd EI encObvView))).beq
          (hb.comp (ComputableInPolyTime.fst EI encObvView))
      convert ComputableInPolyTime.optionElimWithInput
        (body := fun p (v : ObvView) => v.input.headD false == p.2.1) hmv (.const false) hsome
        using 1
      funext ⟨_, (_, mv)⟩
      cases mv <;> rfl
  obtain ⟨S, _, hneg⟩ := hobv Bool encBool B hBPPT
  have hadv : ∀ k,
      Experiment.advantage
        (obvSimExperiment transparentScheme unitSideInfo k (S k) (B k) false)
        (obvSimExperiment transparentScheme unitSideInfo k (S k) (B k) true) = 1 / 2 := by
    intro k
    have htrue :
        ProbComp.eval (obvSimExperiment transparentScheme unitSideInfo k (S k) (B k) true) =
        PMF.pure true := by
      simp only [obvSimExperiment, B, Scheme.obvView, Scheme.garble, transparentScheme,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      rw [← PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure true)]
      refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      have hlen1 : ([b] : List Bool).length = 1 := rfl
      simp only [hlen1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
      rw [← PMF.bind_const (BitString.uniformList 0) (PMF.pure true)]
      exact PMF.bind_congr_on_support _ _ _ fun _ _ => by simp
    have hfalse :
        ProbComp.eval (obvSimExperiment transparentScheme unitSideInfo k (S k) (B k) false) =
        ((PMF.uniformOfFintype Bool).bind fun a =>
          (ProbComp.eval (S k ())).bind fun view => PMF.pure (view.input.headD false == a)) := by
      simp only [obvSimExperiment, B, transparentScheme, unitSideInfo, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      have hlen1 : ∀ a : Bool, ([a] : List Bool).length = 1 := fun _ => rfl
      simp only [hlen1, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [Experiment.advantage, htrue, hfalse]
    exact advantage_pure_true_uniform_bool_beq (ProbComp.eval (S k ()))
      (fun v => v.input.headD false)
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) (by simpa [hadv] using hneg)

/-- Non-identity `OutputTokenSpec` on `baseGateScheme` whose `tag` retains only the output colour
bit `[tok.getD (k + 1) false]`: still sound, valid, well typed, efficient, and oblivious, yet not
output-simulatable because `decInfo` discards the `(k + 1)`-bit wire keys. -/
def colorTagGateSpec : OutputTokenSpec Bool baseGateScheme where
  tokenLen k _ := k + 2
  tokens k _ coins :=
    [(outLabel k coins (coinOutPerm coins), outLabel k coins (!(coinOutPerm coins)))]
  tag k tok := [tok.getD (k + 1) false]

theorem colorTagGateSpec_sound : colorTagGateSpec.Sound where
  length_tokens _ _ _ _ _ := rfl
  tokenLen_pos _ _ _ _ := by simp [colorTagGateSpec]
  token_lengths k _ _ coins _ p hp := by
    simp only [colorTagGateSpec, List.mem_singleton] at hp
    subst hp
    exact ⟨length_outLabel _ _ _, length_outLabel _ _ _⟩
  tag_distinct k _ _ coins _ p hp := by
    simp only [colorTagGateSpec, List.mem_singleton] at hp
    subst hp
    have hget : ∀ c : Bool, (outLabel k coins c).getD (k + 1) false = c := fun c => by
      have hlen : (coinOutKey k coins c).length = k + 1 := by simp [coinOutKey]
      rw [outLabel, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    simp only [colorTagGateSpec, hget]
    cases coinOutPerm coins <;> decide
  eval_eq_activeTokens k _ f coins _ x hx := by
    have hev := eval_baseGate_eq k f coins x hx
    simp only [baseGateScheme, colorTagGateSpec] at hev ⊢
    rw [hev]
    cases hbit : x.headD false ^^ f <;> simp
  tag_lengths_eq _ _ _ _ _ _ _ _ _ := by
    simp [colorTagGateSpec]
  nonDegenerate _ _ _ _ _ _ _ := ⟨rfl, rfl⟩

/-- `baseGateScheme.withTokenDecoding colorTagGateSpec`, exercising a non-identity `tag`. -/
def colorTagGateScheme : Scheme Bool := baseGateScheme.withTokenDecoding colorTagGateSpec

theorem colorTagGateScheme_isValid : colorTagGateScheme.IsValid :=
  baseGateScheme_isValid.withTokenDecoding baseGateScheme_wellTyped colorTagGateSpec_sound

theorem colorTagGateScheme_wellTyped : colorTagGateScheme.WellTyped :=
  baseGateScheme_wellTyped.withTokenDecoding colorTagGateSpec_sound

theorem colorTagGateScheme_isEfficient : colorTagGateScheme.IsEfficient encBool := by
  refine baseGate_polyTime.withTokenDecoding
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _) (.const 2))
    tokenGateSpec_tokens_polyTime ?_
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encUnary := by fun_prop
  have htok : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) (encProd encUnary encBits)
      encBits := by fun_prop
  exact ComputableInPolyTime.bitsCons
    (ComputableInPolyTime.bitsGetDWithInput htok
      (ComputableInPolyTime.unary_add' hk (.const 1)) false)
    (.const [])

theorem colorTagGateScheme_obvSimSecureUniversal :
    colorTagGateScheme.ObvSimSecureUniversal unitSideInfo encBool encUnit :=
  ⟨tokenGateObvSim, tokenGateObvSim_isPPT, fun _ _ B _ => by
    have h0 : ∀ k,
        Experiment.advantage
          (obvSimExperiment colorTagGateScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
          (obvSimExperiment colorTagGateScheme unitSideInfo k (tokenGateObvSim k) (B k) true) =
        0 := fun k => by
      have heq :
          Experiment.advantage
            (obvSimExperiment colorTagGateScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
            (obvSimExperiment colorTagGateScheme unitSideInfo k (tokenGateObvSim k) (B k) true) =
          Experiment.advantage
            (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
            (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) (B k) true) := by
        simp only [colorTagGateScheme, tokenGateScheme, obvSimExperiment,
          obvView_withTokenDecoding]
        rfl
      exact heq.trans (obvSimAdvantage_tokenGateScheme_eq_zero k (B k))
    simp only [h0]
    exact negligible_zero⟩

theorem colorTagGateScheme_not_outputSimulatable : ¬ colorTagGateScheme.OutputSimulatable := by
  rintro ⟨reverse, -, hrev⟩
  let c₀ : List Bool := List.replicate 10 false
  let c₁ : List Bool := List.replicate 2 false ++ List.replicate 8 true
  have hc₀ : c₀.length = colorTagGateScheme.coinLen 1 1 1 1 := rfl
  have hc₁ : c₁.length = colorTagGateScheme.coinLen 1 1 1 1 := rfl
  have h0 := hrev 1 Nat.zero_lt_one false [false] rfl (colorTagGateScheme.gb 1 false c₀)
    (colorTagGateScheme.mem_support_eval_garble_iff.mpr ⟨c₀, hc₀, rfl⟩)
  have h1 := hrev 1 Nat.zero_lt_one false [false] rfl (colorTagGateScheme.gb 1 false c₁)
    (colorTagGateScheme.mem_support_eval_garble_iff.mpr ⟨c₁, hc₁, rfl⟩)
  have hdec : (colorTagGateScheme.gb 1 false c₀).decInfo =
      (colorTagGateScheme.gb 1 false c₁).decInfo := by
    have hget : ∀ (coins : List Bool) (col : Bool),
        (outLabel 1 coins col).getD 2 false = col := fun coins col => by
      have hlen : (coinOutKey 1 coins col).length = 2 := by simp [coinOutKey]
      rw [outLabel, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    simp only [colorTagGateScheme, Scheme.withTokenDecoding, colorTagGateSpec, List.map_cons,
      List.map_nil, hget]
    rfl
  have heq := h0.trans (hdec ▸ h1.symm)
  simp only [colorTagGateScheme, Scheme.withTokenDecoding, baseGateScheme] at heq
  rw [eval_baseGate_eq 1 false c₀ [false] rfl, eval_baseGate_eq 1 false c₁ [false] rfl] at heq
  have hbit := congrArg (fun l => l.getD 0 false) heq
  simp [outLabel, coinOutKey, coinOutPerm, BitString.listRow, c₀, c₁] at hbit

/-- Variant of `tokenGateScheme` that prepends the secret gate bit `b : Bool` to `decInfo` and
ignores that leading bit during `decode`: satisfies `OutputSimulatable`, `ObvSimSecureUniversal`,
and `AutSecure`, yet fails `PrvSimSecure`. -/
def leakyDecTokenScheme : Scheme Bool where
  inLen := tokenGateScheme.inLen
  outLen := tokenGateScheme.outLen
  size := tokenGateScheme.size
  ev := tokenGateScheme.ev
  coinLen := tokenGateScheme.coinLen
  gb k b coins :=
    let g := tokenGateScheme.gb k b coins
    ⟨g.fn, g.encInfo, b :: g.decInfo⟩
  encode := tokenGateScheme.encode
  evalGarbled := tokenGateScheme.evalGarbled
  decode d Y := tokenGateScheme.decode d.tail Y

theorem leakyDecTokenScheme_outputSimulatable : leakyDecTokenScheme.OutputSimulatable := by
  obtain ⟨reverse, hpt, hrev⟩ := tokenGateScheme_outputSimulatable
  refine ⟨fun d y => reverse d.tail y, ?_, fun k hk f x hx g hg => ?_⟩
  · exact hpt.comp ((ComputableInPolyTime.bitsTail.comp
      (ComputableInPolyTime.fst encBits encBits)).prod (ComputableInPolyTime.snd encBits encBits))
  · obtain ⟨coins, hc, rfl⟩ := leakyDecTokenScheme.mem_support_eval_garble_iff.mp hg
    exact hrev k hk f x hx (tokenGateScheme.gb k f coins)
      (tokenGateScheme.mem_support_eval_garble_iff.mpr ⟨coins, hc, rfl⟩)

theorem leakyDecTokenScheme_obvSimSecureUniversal :
    leakyDecTokenScheme.ObvSimSecureUniversal unitSideInfo encBool encUnit :=
  ⟨tokenGateObvSim, tokenGateObvSim_isPPT, fun _ _ B _ => by
    have heq : ∀ k,
        Experiment.advantage
          (obvSimExperiment leakyDecTokenScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
          (obvSimExperiment leakyDecTokenScheme unitSideInfo k (tokenGateObvSim k) (B k) true) =
        Experiment.advantage
          (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) (B k) false)
          (obvSimExperiment tokenGateScheme unitSideInfo k (tokenGateObvSim k) (B k) true) :=
      fun k => by
        have hv : ∀ q, leakyDecTokenScheme.obvView k q = tokenGateScheme.obvView k q := fun q => by
          simp [Scheme.obvView, Scheme.garble, leakyDecTokenScheme, Scheme.coins]
        simp only [obvSimExperiment, hv]
        rfl
    simp only [heq, obvSimAdvantage_tokenGateScheme_eq_zero]
    exact negligible_zero⟩

theorem leakyDecTokenScheme_autSecure : leakyDecTokenScheme.AutSecure encBool := by
  intro σ encσ A hA
  have heq : ∀ k,
      Experiment.succProbability (autExperiment leakyDecTokenScheme k (A k)) =
        Experiment.succProbability (autExperiment tokenGateScheme k (A k)) := fun k => by
    have htrue :
        ProbComp.eval (autExperiment leakyDecTokenScheme k (A k)) =
        ProbComp.eval (autExperiment tokenGateScheme k (A k)) := by
      simp only [autExperiment, ProbComp.eval_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨q, st⟩ _ => ?_
      by_cases hlen : q.input.length = tokenGateScheme.inLen q.fn
      · simp only [leakyDecTokenScheme, hlen, ↓reduceIte, Scheme.garble, Scheme.coins,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        rfl
      · simp [leakyDecTokenScheme, hlen]
    rw [Experiment.succProbability, Experiment.succProbability, htrue]
  simpa only [heq] using tokenGateScheme_autSecure σ encσ A hA

/-- `leakyDecTokenScheme` is NOT `PrvSimSecure`: choosing a uniform gate `b ← Bool` and input
`[b]` fixes `ev b [b] = [false]` in both worlds while `decInfo.headD false = b` reveals `b`
with certainty in the real world vs `1/2` for any simulator. -/
theorem leakyDecTokenScheme_not_prvSimSecure :
    ¬ leakyDecTokenScheme.PrvSimSecure unitSideInfo encBool encUnit := by
  intro hprv
  let B : ℕ → PrvSimAdversary Bool Bool := fun _ =>
    { choose _ := do
        let b ← ProbComp.uniform Bool
        pure (⟨b, [b]⟩, b)
      guess b mview :=
        pure (match mview with
        | none => false
        | some view => view.decInfo.headD false == b) }
  have hBPPT : TwoStage.IsPPT encUnit (encQuery Bool encBool) (encSilentOption encPrvView) encBool
      encBool B := by
    refine ⟨?_, ?_⟩
    · refine (Probability.isPPTOn_uniform_bool _).bind_with ?_
      refine ComputableInPolyTime.isPPTOn ?_
      have hb : ComputableInPolyTime (fun p : (ℕ × Unit) × Bool => p.2)
          (encProd (encProd encUnary encUnit) encBool) encBool :=
        ComputableInPolyTime.snd _ _
      have hq : ComputableInPolyTime (fun p : (ℕ × Unit) × Bool => (⟨p.2, [p.2]⟩ : Query Bool))
          (encProd (encProd encUnary encUnit) encBool) (encQuery Bool encBool) :=
        (hb.prod (ComputableInPolyTime.bitsCons hb (.const []))).of_enc_eq fun _ => rfl
      exact hq.prod hb
    · refine ComputableInPolyTime.isPPTOn ?_
      let EI := encProd encUnary (encProd encBool (encSilentOption encPrvView))
      have hb : ComputableInPolyTime (fun p : ℕ × Bool × Option PrvView => p.2.1) EI encBool := by
        fun_prop
      have hmv : ComputableInPolyTime (fun p : ℕ × Bool × Option PrvView => p.2.2) EI
          (encSilentOption encPrvView) := by fun_prop
      have hsome : ComputableInPolyTime
          (fun p : (ℕ × Bool × Option PrvView) × PrvView => p.2.decInfo.headD false == p.1.2.1)
          (encProd EI encPrvView) encBool :=
        ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
          (encPrvView_decInfo_polyTime (ComputableInPolyTime.snd EI encPrvView))).beq
          (hb.comp (ComputableInPolyTime.fst EI encPrvView))
      convert ComputableInPolyTime.optionElimWithInput
        (body := fun p (v : PrvView) => v.decInfo.headD false == p.2.1) hmv (.const false) hsome
        using 1
      funext ⟨_, (_, mv)⟩
      cases mv <;> rfl
  obtain ⟨S, _, hneg⟩ := hprv Bool encBool B hBPPT
  have hadv : ∀ k,
      Experiment.advantage
        (prvSimExperiment leakyDecTokenScheme unitSideInfo k (S k) (B k) false)
        (prvSimExperiment leakyDecTokenScheme unitSideInfo k (S k) (B k) true) = 1 / 2 := by
    intro k
    have htrue :
        ProbComp.eval (prvSimExperiment leakyDecTokenScheme unitSideInfo k (S k) (B k) true) =
        PMF.pure true := by
      simp only [prvSimExperiment, B, Scheme.prvView, Scheme.garble, leakyDecTokenScheme,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      rw [← PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure true)]
      refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      have hlen1 : ([b] : List Bool).length = tokenGateScheme.inLen b := rfl
      simp only [hlen1, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
      rw [← PMF.bind_const (BitString.uniformList _) (PMF.pure true)]
      exact PMF.bind_congr_on_support _ _ _ fun _ _ => by simp
    have hfalse :
        ProbComp.eval (prvSimExperiment leakyDecTokenScheme unitSideInfo k (S k) (B k) false) =
        ((PMF.uniformOfFintype Bool).bind fun a =>
          (ProbComp.eval (S k [false] ())).bind fun view =>
            PMF.pure (view.decInfo.headD false == a)) := by
      simp only [prvSimExperiment, B, leakyDecTokenScheme, unitSideInfo, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      have hlen1 : ∀ a : Bool, ([a] : List Bool).length = tokenGateScheme.inLen a := fun _ => rfl
      have hev_const : ∀ b : Bool, tokenGateScheme.ev b [b] = [false] := fun b => by
        cases b <;> rfl
      simp only [hlen1, ↓reduceIte, Bool.false_eq_true, hev_const, ProbComp.eval_bind,
        ProbComp.eval_pure]
    rw [Experiment.advantage, htrue, hfalse]
    exact advantage_pure_true_uniform_bool_beq (ProbComp.eval (S k [false] ()))
      (fun v => v.decInfo.headD false)
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) (by simpa [hadv] using hneg)

end CslibFrontierTests.Crypto.GarblingOutputSim
