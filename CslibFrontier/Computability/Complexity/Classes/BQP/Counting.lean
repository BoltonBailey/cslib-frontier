/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Counting.Space
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# `BQP ⊆ AWPP ⊆ PP`

The acceptance probability of a uniform family of Hadamard–Toffoli circuits is a gap function
divided by a power of two, `acceptGap / 2^h` (`Cslib.Quantum.acceptProb_eq_acceptGap`). Here both
are computed classically. The path simulation `Cslib.Quantum.pathStep` runs in polynomial time
(`Cslib.Quantum.computableInPolyTime_pathStep`), so the acceptance gap is a sum, over pairs of
polynomially long paths, of a polynomial-time integer, which is a `GapP` function; the number `h`
of Hadamard gates is computed in unary. Fenner's characterization of AWPP
(`Cslib.Complexity.AWPP`) then gives `BQP ⊆ AWPP` (`Cslib.Complexity.BQP_subset_AWPP`), and
`AWPP ⊆ PP` gives `BQP ⊆ PP` (`Cslib.Complexity.BQP_subset_PP`). With `PP ⊆ PSPACE`
(`Cslib.Complexity.PP_subset_PSPACE`) this gives `BQP ⊆ PSPACE`
(`Cslib.Complexity.BQP_subset_PSPACE`).

`BQP ⊆ PP` is due to Adleman, DeMarrais and Huang
[Adleman, DeMarrais, Huang][AdlemanDeMarraisHuang1997]. `BQP ⊆ AWPP` is Theorem 3.1 of
[Fortnow, Rogers][FortnowRogers1999], proved there through Lemma 3.2: the acceptance probability of
a quantum Turing machine running for `t` steps, with amplitudes in `{0, ±3/5, ±4/5, ±1}`, is a GapP
function divided by `5^{2t}`. For circuits over the Hadamard and Toffoli gates the denominator is
`2^h` instead. Fortnow and Rogers work with quantum Turing machines; this file works with the
uniform circuit families of `Cslib.Complexity.BQP`.

## Main results

* `Cslib.Quantum.computableInPolyTime_pathStep`,
  `Cslib.Quantum.computableInPolyTime_foldl_pathStep`: the path simulation runs in polynomial
  time.
* `Cslib.Complexity.pathGap_mem_GapP`: single-amplitude path gaps of polynomial-time gate codes
  and basis registers are `GapP`.
* `Cslib.Complexity.onesPairGap_mem_GapP`: acceptance overlaps of polynomial-time gate codes
  and registers are `GapP`.
* `Cslib.Complexity.acceptGap_mem_GapP`: the acceptance gap of a uniform family is `GapP`.
* `Cslib.Complexity.BQP_subset_AWPP`, `Cslib.Complexity.BQP_subset_PP`,
  `Cslib.Complexity.BQP_subset_PSPACE`.

## References

* [L. Adleman, J. DeMarrais, M.-D. Huang, *Quantum computability*][AdlemanDeMarraisHuang1997]
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [S. Fenner, *PP-Lowness and a Simple Definition of AWPP*][Fenner2003]
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM

/-- **The path simulation step runs in polynomial time**, with the register and the unread path
as raw bit strings. -/
theorem computableInPolyTime_pathStep :
    ComputableInPolyTime (fun p : (List Bool × List Bool × Bool) × GateCode => pathStep p.1 p.2)
      (encProd (encProd encBits (encProd encBits encBool)) encGateCode)
      (encProd encBits (encProd encBits encBool)) := by
  let encIn := encProd (encProd encBits (encProd encBits encBool)) encGateCode
  let hst : ComputableInPolyTime (fun p : (List Bool × List Bool × Bool) × GateCode => p.1)
      encIn (encProd encBits (encProd encBits encBool)) := .fst _ _
  let hgate : ComputableInPolyTime (fun p : (List Bool × List Bool × Bool) × GateCode => p.2)
      encIn encGateCode := .snd _ _
  let hreg := hst.fst'
  let hpath := hst.snd'.fst'
  let hphase := hst.snd'.snd'
  let hisH := encGateCode_isHadamard_polyTime hgate
  let htgt := encGateCode_target_polyTime hgate
  let hctrls := encGateCode_controls_polyTime hgate
  let hlt := ComputableInPolyTime.unary_lt' htgt (ComputableInPolyTime.length_bits_comp hreg)
  let htake := ComputableInPolyTime.bitsTakeWithInput hreg htgt
  let hdrop := ComputableInPolyTime.bitsDropWithInput hreg
    (ComputableInPolyTime.unary_add' htgt (.const 1))
  let hhead : ComputableInPolyTime
      (fun p : (List Bool × List Bool × Bool) × GateCode => p.1.2.1.headD false) encIn encBool :=
    (ComputableInPolyTime.bitsGetDWithInput hpath (.const 0) false).of_enc_eq fun p => by
      cases p.1.2.1 <;> rfl
  let htail : ComputableInPolyTime
      (fun p : (List Bool × List Bool × Bool) × GateCode => p.1.2.1.tail) encIn encBits :=
    (ComputableInPolyTime.bitsDropWithInput hpath (.const 1)).of_enc_eq fun p => by
      cases p.1.2.1 <;> rfl
  let hregTgt := ComputableInPolyTime.bitsGetDWithInput hreg htgt false
  let hxor : ComputableInPolyTime (fun q : Bool × Bool => q.1 ^^ q.2)
      (encProd encBool encBool) encBool := .of_finite _
  let hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := .of_finite _
  let hregH := ComputableInPolyTime.ite_decide hlt
    (ComputableInPolyTime.bitsAppend htake (ComputableInPolyTime.bitsCons hhead hdrop)) hreg
  let hphaseH := hxor.comp (hphase.prod (hand.comp (hregTgt.prod hhead)))
  let hallCtrls := ComputableInPolyTime.allWith
    (ComputableInPolyTime.bitsGetDWithInput (.fst _ _) (.snd _ _) false) hreg hctrls
  let hregT := ComputableInPolyTime.ite_decide hlt
    (ComputableInPolyTime.bitsAppend htake
      (ComputableInPolyTime.bitsCons (hxor.comp (hregTgt.prod hallCtrls)) hdrop)) hreg
  refine (ComputableInPolyTime.ite hisH (hregH.prod (htail.prod hphaseH))
    (hregT.prod (hpath.prod hphase))).of_enc_eq fun p => ?_
  rcases p with ⟨⟨s, π, σ⟩, ⟨_ | _, t, cs⟩⟩ <;>
    simp only [pathStep, List.set_eq_take_append_cons_drop] <;> rfl

/-- A simulation step never lengthens the encoded state. -/
private theorem length_encProd_pathStep (st : List Bool × List Bool × Bool) (g : GateCode) :
    (encProd encBits (encProd encBits encBool) (pathStep st g)).length ≤
      (encProd encBits (encProd encBits encBool) st).length + 0 := by
  obtain ⟨s, π, σ⟩ := st
  obtain ⟨_ | _, t, cs⟩ := g <;> simp [pathStep]

/-- **The path simulation runs in polynomial time** on computed gate codes and initial states. -/
theorem computableInPolyTime_foldl_pathStep {γ : Type} {encIn : γ ↪ List Bool}
    {gs : γ → List GateCode} {init : γ → List Bool × List Bool × Bool}
    (hgs : ComputableInPolyTime gs encIn (encList encGateCode))
    (hinit : ComputableInPolyTime init encIn (encProd encBits (encProd encBits encBool))) :
    ComputableInPolyTime (fun c => (gs c).foldl pathStep (init c)) encIn
      (encProd encBits (encProd encBits encBool)) :=
  ComputableInPolyTime.foldl_of_bounded_growth hgs hinit computableInPolyTime_pathStep
    length_encProd_pathStep

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **Single-amplitude path gaps are `GapP` functions**: for gate codes and input and output basis
registers computed in polynomial time from the instance, `pathGap` is a `GapP` function of the
instance. -/
theorem pathGap_mem_GapP {gs : α → List GateCode} {X Y : α → List Bool}
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hX : ComputableInPolyTime X enc encBits) (hY : ComputableInPolyTime Y enc encBits) :
    (fun a => pathGap (gs a) (X a) (Y a)) ∈ GapP enc := by
  let h : α → ℕ := fun a => hadamardCount (gs a)
  have hh : ComputableInPolyTime h enc encUnary := by
    simp only [h, hadamardCount_eq_countP]
    exact ComputableInPolyTime.countPWithInput hgs (encGateCode_isHadamard_polyTime (.snd _ _))
  let encPair := encProd enc encBits
  let run : α × List Bool → List Bool × List Bool × Bool := fun p =>
    (gs p.1).foldl pathStep (X p.1, p.2, false)
  have hrun : ComputableInPolyTime run encPair (encProd encBits (encProd encBits encBool)) :=
    computableInPolyTime_foldl_pathStep (by fun_prop) (by fun_prop)
  have hcond : ComputableInPolyTime (fun p => decide ((run p).1 = Y p.1)) encPair encBool :=
    .decide_eq' (by fun_prop) (by fun_prop)
  have hsign : ComputableInPolyTime
      (fun p => if (run p).2.2 then (-1 : ℤ) else 1) encPair encIntBin :=
    (ComputableInPolyTime.of_finite fun b : Bool => if b then (-1 : ℤ) else 1).comp (by fun_prop)
  have hT : (fun p : α × List Bool =>
      if (run p).1 = Y p.1 then (if (run p).2.2 then (-1 : ℤ) else 1) else 0) ∈ GapP encPair :=
    mem_GapP_of_polyTime (.ite_decide hcond hsign (.const 0))
  convert GapP.sum_bits_mem hT hh using 2 with a
  rw [pathGap]
  rfl

/-- **Acceptance overlaps are `GapP` functions**: for gate codes and two registers computed in
polynomial time from the instance, the projected pair gap on the measured wires `S` is a `GapP`
function of the instance. -/
theorem onesPairGap_mem_GapP (S : List ℕ) {gs : α → List GateCode} {X X' : α → List Bool}
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hX : ComputableInPolyTime X enc encBits) (hX' : ComputableInPolyTime X' enc encBits) :
    (fun a => onesPairGap S (gs a) (X a) (X' a)) ∈ GapP enc := by
  let h : α → ℕ := fun a => hadamardCount (gs a)
  have hh : ComputableInPolyTime h enc encUnary := by
    simp only [h, hadamardCount_eq_countP]
    exact ComputableInPolyTime.countPWithInput hgs (encGateCode_isHadamard_polyTime (.snd _ _))
  -- the simulations along the two paths of a pair
  let encPair := encProd (encProd enc encBits) encBits
  let hp1 : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => p.1.1) encPair enc :=
    .fst' (.fst _ _)
  let hgs' := hgs.comp hp1
  let run₁ : (α × List Bool) × List Bool → List Bool × List Bool × Bool := fun p =>
    (gs p.1.1).foldl pathStep (X p.1.1, p.1.2, false)
  let run₂ : (α × List Bool) × List Bool → List Bool × List Bool × Bool := fun p =>
    (gs p.1.1).foldl pathStep (X' p.1.1, p.2, false)
  have hrun₁ : ComputableInPolyTime run₁ encPair (encProd encBits (encProd encBits encBool)) :=
    computableInPolyTime_foldl_pathStep hgs'
      ((hX.comp hp1).prod ((ComputableInPolyTime.snd' (.fst _ _)).prod (.const false)))
  have hrun₂ : ComputableInPolyTime run₂ encPair (encProd encBits (encProd encBits encBool)) :=
    computableInPolyTime_foldl_pathStep hgs'
      ((hX'.comp hp1).prod ((ComputableInPolyTime.snd _ _).prod (.const false)))
  let T : (α × List Bool) × List Bool → ℤ := fun p =>
    if (run₁ p).1 = (run₂ p).1 ∧ (S.all fun i => (run₁ p).1.getD i false) = true then
      (if (run₁ p).2.2 ^^ (run₂ p).2.2 then -1 else 1) else 0
  have hcond : ComputableInPolyTime
      (fun p => decide ((run₁ p).1 = (run₂ p).1 ∧ (S.all fun i => (run₁ p).1.getD i false) = true))
      encPair encBool := by
    have heq := ComputableInPolyTime.decide_eq' hrun₁.fst' hrun₂.fst'
    have hall : ComputableInPolyTime (fun p => S.all fun i => (run₁ p).1.getD i false)
        encPair encBool :=
      .allConst S fun i _ => .bitsGetDWithInput hrun₁.fst' (.const i) false
    have hboth : ComputableInPolyTime
        (fun p => decide ((run₁ p).1 = (run₂ p).1) && S.all fun i => (run₁ p).1.getD i false)
        encPair encBool :=
      (ComputableInPolyTime.of_finite fun q : Bool × Bool => q.1 && q.2).comp (heq.prod hall)
    exact hboth.of_enc_eq fun p => congrArg encBool <| by
      by_cases h1 : (run₁ p).1 = (run₂ p).1 <;>
        cases h2 : S.all (fun i => (run₁ p).1.getD i false) <;> simp [h1]
  have hsign : ComputableInPolyTime
      (fun p => if (run₁ p).2.2 ^^ (run₂ p).2.2 then (-1 : ℤ) else 1) encPair encIntBin :=
    (ComputableInPolyTime.of_finite fun q : Bool × Bool => if q.1 ^^ q.2 then (-1 : ℤ) else 1).comp
      (hrun₁.snd'.snd'.prod hrun₂.snd'.snd')
  have hT : T ∈ GapP encPair :=
    mem_GapP_of_polyTime (.ite_decide hcond hsign (.const 0))
  convert GapP.sum_bits_mem (GapP.sum_bits_mem hT (r := fun p : α × List Bool => h p.1)
    (hh.comp (.fst _ _))) hh using 2 with a
  rw [onesPairGap]
  rfl

/-- **The projected gap of a uniform family is a `GapP` function** of the instance. -/
theorem onesGap_mem_GapP (F : UniformCircuitFamily) (S : List ℕ) :
    (fun a => onesGap S (F.gates (enc a).length)
      (List.ofFn (inputState (F.width (enc a).length) (enc a)))) ∈ GapP enc := by
  have hlen : ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
    .encoding_length enc
  let X : α → List Bool := fun a =>
    enc a ++ List.replicate (F.width (enc a).length - (enc a).length) false
  have hX : ComputableInPolyTime X enc encBits :=
    .bitsAppend (.of_eq fun _ => rfl)
      ((ComputableInPolyTime.bitsReplicate false).comp
        (.unary_sub' (F.computableInPolyTime_width.comp hlen) hlen))
  convert onesPairGap_mem_GapP S (gs := fun a => F.gates (enc a).length)
    (F.computableInPolyTime_gates.comp hlen) hX hX using 2 with a
  rw [ofFn_inputState (F.le_width _), onesGap_eq_onesPairGap]

/-- **The acceptance gap of a uniform family is a `GapP` function** of the instance. -/
theorem acceptGap_mem_GapP (F : UniformCircuitFamily) :
    (fun a => acceptGap (F.gates (enc a).length)
      (List.ofFn (inputState (F.width (enc a).length) (enc a)))) ∈ GapP enc :=
  onesGap_mem_GapP F [0]

/-- **`BQP ⊆ AWPP`** [Fortnow, Rogers][FortnowRogers1999]: the acceptance probability of a uniform
family is a `GapP` function divided by `2^h`, with `h` computed in polynomial time. -/
theorem BQP_subset_AWPP : BQP enc ⊆ AWPP enc := by
  rintro A ⟨F, hF⟩
  refine mem_AWPP_of_polyTime_exponent (acceptGap_mem_GapP F)
    (r := fun a => hadamardCount (F.gates (enc a).length))
    (by
      simp only [hadamardCount_eq_countP]
      exact ComputableInPolyTime.countPWithInput
        (F.computableInPolyTime_gates.comp (.encoding_length enc))
        (encGateCode_isHadamard_polyTime (.snd _ _)))
    fun a => ?_
  have hp : F.acceptProb (enc a) = _ :=
    acceptProb_eq_acceptGap _ (F.wellFormed (enc a).length) (enc a)
  set g := acceptGap (F.gates (enc a).length)
    (List.ofFn (inputState (F.width (enc a).length) (enc a)))
  set r := hadamardCount (F.gates (enc a).length)
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  have h0 := (le_div_iff₀ hpos).mp (hp ▸ F.acceptProb_nonneg (enc a))
  have h1 := (div_le_iff₀ hpos).mp (hp ▸ F.acceptProb_le_one (enc a))
  refine ⟨⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ g),
      by exact_mod_cast (by linarith : (g : ℝ) ≤ 2 ^ r)⟩, fun ha => ?_, fun ha => ?_⟩
  · have := (le_div_iff₀ hpos).mp (hp ▸ (hF a).1 ha)
    exact_mod_cast (by linarith : (2 : ℝ) * 2 ^ r ≤ 3 * g)
  · have := (div_le_iff₀ hpos).mp (hp ▸ (hF a).2 ha)
    exact_mod_cast (by linarith : (3 : ℝ) * g ≤ 2 ^ r)

/-- **`BQP ⊆ PP`** [Adleman, DeMarrais, Huang][AdlemanDeMarraisHuang1997]. -/
theorem BQP_subset_PP : BQP enc ⊆ PP enc :=
  fun _ hA => AWPP_subset_PP (BQP_subset_AWPP hA)

/-- **`BQP ⊆ PSPACE`** [Bernstein, Vazirani][BernsteinVazirani1997], through `BQP ⊆ PP ⊆ PSPACE`.
[Arora and Barak, Theorem 20.25][AroraBarak07]. This is the library's `BQP`, over the fixed gate
set of `Cslib.Complexity.BQP`; the draft allows arbitrary elementary gates, whose equivalence with
this gate set is not formalized. -/
theorem BQP_subset_PSPACE : BQP enc ⊆ PSPACE enc :=
  fun _ hA => PP_subset_PSPACE (BQP_subset_PP hA)

end Cslib.Complexity
