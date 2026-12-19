/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.RealUnified
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Word Ports, Lazy-Table Helpers, and Absorbing-Win Coupling for UC OPRF Reductions

Shared internal and public infrastructure for the honest-server security reductions of Karn Seth's
`2HashDH` UC OPRF (`GapCDHReduction.lean`, `GapCDHPPT.lean`, `OneMoreGapDHReduction.lean`,
`OneMoreGapDHPPT.lean`, and `HonestServerReduction.lean`):

* Word-port definitions (`oprfInputPort`, `oprfPartyPort`, `oprfROPort`, `oprfOwnNetPort`,
  `oprfRealNetPort`, `oprfExecWire`), wire-adapter polynomial-time lemmas, payload-length bounds
  (`oprfExecPayloadLen`), and uniform reply-length cap `oprfReplyCap`.
* Dynamic off-group element-length bound `OPRFElemBoundedAt` and lowered-execution equivalences
  (`runWith_lowerWith_eq_of_elemBounded`, `runWith_run_interpret_lowerWith_eq_of_elemBounded`).
* Association-list lazy table (`stepTableList`) and off-group `H₁(d', x)` (`stepH1OtherList`)
  samplers with exact/statistical coupling and `encList` length-growth bounds.
* Generic absorbing-win stateful coupling `runWith_bad_le_win_of_closeTo` with per-query TV drift.
* Shared word-handler and reduction PPT combinators (`oprfExecWordHandler`,
  `isOraclePPTOn_of_oprfROQuery_snd`, `isOraclePPTOn_of_oprfInput_snd`,
  `isOraclePPTOn_of_oprfNetQ_snd`, `isOraclePPTOn_oprfExecWordHandler`,
  `isOraclePPTOn_oprfGuardedDrawRun`) certifying typed `OPRFExecSpec F` transitions directly.

Library infrastructure in this library's local pull-based UC word-port model (no cited theorem).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### Group-inversion, `dyadicSample`, and encoding-length helpers -/

/-- Fermat inversion via `powMod` recovers `(a * b) • g` from `b • ((r * a) • g)` when
`1 ≤ r < F.order d`. -/
theorem smul_powMod_inv_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < F.order d) (a b : ZMod (F.order d)) :
    F.smul (d, powMod (F.order d) r (F.order d - 2),
      F.encode d ((b * ((r : ZMod (F.order d)) * a)) • F.generator d)) =
      F.encode d ((a * b) • F.generator d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hrne : (r : ZMod (F.order d)) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r (F.order d)).mp h0)) (by omega)
  have hval : (r : ZMod (F.order d)).val = r := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrlt]
  have hinv : ((powMod (F.order d) r (F.order d - 2) : ℕ) : ZMod (F.order d)) =
      (r : ZMod (F.order d))⁻¹ := by
    simpa only [hval] using powMod_sub_two_zmod (q := F.order d) (r : ZMod (F.order d)) hrne
  rw [F.smul_encode, hinv, smul_smul]
  congr 2
  calc (r : ZMod (F.order d))⁻¹ * (b * ((r : ZMod (F.order d)) * a))
      = ((r : ZMod (F.order d))⁻¹ * (r : ZMod (F.order d))) * (a * b) := by ring
    _ = a * b := by rw [inv_mul_cancel₀ hrne, one_mul]

/-- Word-level scalar multiplication of any valid group element word stays within
`F.elemLenBound d`. -/
theorem length_smul_le_elemLenBound_of_isElem (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    {a : ℕ} {w : List Bool} (hw : F.isElem (d, w) = true) :
    (F.smul (d, a, w)).length ≤ F.elemLenBound d := by
  obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hw
  exact F.length_smul_encode_le_elemLenBound d a x

/-- Encoding the identity group element `0` is computable in polynomial time. -/
theorem computableInPolyTime_encode_zero (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => F.encode (d a) 0) enc encBits := by
  refine (F.computableInPolyTime_smul_comp hd (ComputableInPolyTime.const 0)
    (F.computableInPolyTime_encode_generator hd)).of_enc_eq fun a => congrArg encBits ?_
  rw [F.smul_encode, Nat.cast_zero, zero_smul]

/-- `dyadicSample` coincides in law with `ProbComp.sampleBinaryNat`. -/
theorem eval_dyadicSample_eq_sampleBinaryNat (outBits : ℕ → ℕ) (κ : ℕ) :
    (dyadicSample outBits κ).eval = (ProbComp.sampleBinaryNat (outBits κ)).eval := by
  ext y
  rw [eval_dyadicSample_apply, ProbComp.eval_sampleBinaryNat]
  split_ifs with hy
  · rw [PMF.map_apply_eq_of_unique _ (a₀ := ⟨y, hy⟩) rfl fun _ _ h => Fin.ext h,
      PMF.uniformOfFintype_apply]
    simp
  · exact (PMF.map_apply_eq_zero_of_forall_ne _ fun x _ h => by omega).symm

/-- `dyadicSample` is uniform strict PPT whenever `outBits` is polynomial-time computable. -/
@[fun_prop] theorem isPPTOn_dyadicSample {α : Type} {enc : α ↪ List Bool}
    {outBits : ℕ → ℕ} {f : α → ℕ}
    (hb : ComputableInPolyTime outBits encUnary encUnary)
    (hf : ComputableInPolyTime f enc encUnary) :
    IsPPTOn enc encNat (fun a => dyadicSample outBits (f a)) :=
  (ComputableInPolyTime.sampleBinaryNat (hb.comp hf)).congr fun a =>
    (eval_dyadicSample_eq_sampleBinaryNat outBits (f a)).symm

/-- Any value strictly below `2 ^ n` has binary `encNat` length at most `n`. -/
theorem length_encNat_lt_pow_two {y n : ℕ} (hy : y < 2 ^ n) : (encNat y).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hy

/-- Every output on the support of `dyadicSample outBits κ` has binary length at most
`outBits κ`. -/
theorem mem_support_dyadicSample_length (outBits : ℕ → ℕ) (κ : ℕ) {y : ℕ}
    (hy : y ∈ (dyadicSample outBits κ).eval.support) : (encNat y).length ≤ outBits κ := by
  rw [PMF.mem_support_iff, eval_dyadicSample_apply] at hy
  exact length_encNat_lt_pow_two (by by_contra h; simp [h] at hy)

/-- Incrementing a binary natural increases `(encNat n).length` by at most `1`. -/
theorem length_encNat_succ_le (n : ℕ) : (encNat (n + 1)).length ≤ (encNat n).length + 1 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  by_cases h0 : n = 0
  · subst h0; decide
  · have h1 := Nat.lt_size_self n; have h2 : 1 ≤ 2 ^ Nat.size n := Nat.one_le_two_pow
    exact Nat.size_le.mpr (by rw [pow_succ, mul_two]; omega)

/-- Monotonicity of binary `encNat` bit length. -/
theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

/-- Binary `encNat` length never exceeds the represented natural number. -/
theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- Adding a constant `c` to a PMF expectation pulls inside the weighted `tsum`. -/
theorem tsum_pmf_mul_add {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑' x, μ x * f x) + c = ∑' x, μ x * (f x + c) := by
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Membership in an association list from `List.lookup`. -/
theorem mem_of_lookup_eq_some {K V : Type} [BEq K] [LawfulBEq K] {l : List (K × V)}
    {k : K} {v : V} (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

/-- Prepending `(k, v)` to an association list corresponds to `Function.update` on `List.lookup`. -/
theorem lookup_cons_eq_update {K V : Type} [DecidableEq K] [BEq K] [LawfulBEq K]
    (l : List (K × V)) (k : K) (v : V) :
    (fun x => ((k, v) :: l).lookup x) = Function.update (fun x => l.lookup x) k (some v) := by
  funext x; by_cases hx : x = k
  · subst hx; simp [List.lookup]
  · simp [List.lookup, hx, beq_false_of_ne hx]

/-! ### Association-list lazy table and off-group `H₁` samplers -/

/-- Association-list lazy table step for `(none, x)` entries in `foprf`. -/
@[expose] noncomputable def stepTableList (outBits : ℕ → ℕ) (κ : ℕ) (x : List Bool)
    (tab : List (List Bool × ℕ)) : ProbComp (ℕ × List (List Bool × ℕ)) :=
  match tab.lookup x with
  | some y => pure (y, tab)
  | none => do let y ← dyadicSample outBits κ; return (y, (x, y) :: tab)

/-- Association-list lazy off-group `H₁(d', x)` step using `sampleNonzeroExp`. -/
@[expose] noncomputable def stepH1OtherList (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d' : F.Desc) (x : List Bool) (h1o : List ((List Bool × List Bool) × List Bool)) :
    ProbComp (List Bool × List ((List Bool × List Bool) × List Bool)) :=
  let key := (F.encDesc d', x)
  match h1o.lookup key with
  | some w => pure (w, h1o)
  | none => do
    let r ← F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d'
    let w := F.smul (d', r, F.encode d' (F.generator d'))
    return (w, (key, w) :: h1o)

/-- View a flat `(x, y)` association list as a total `(none, x)` `foprf` function table. -/
@[expose] def lookupTab (tab : List (List Bool × ℕ)) : Option (List Bool) × List Bool → Option ℕ
  | (none, x) => tab.lookup x
  | (some _, _) => none

/-- View a flat `((encDesc d', x), w)` association list as an `OPRFROQuery F` function table. -/
@[expose] def lookupH1Other (F : DecodablePrimeOrderGroupFamily)
    (h1o : List ((List Bool × List Bool) × List Bool)) : OPRFROQuery F → Option (List Bool)
  | .hashGroup d' x => h1o.lookup (F.encDesc d', x)
  | .hashOut _ _ => none

/-- Prepending `(x, y)` updates `lookupTab` at `(none, x)`. -/
theorem lookupTab_cons (tab : List (List Bool × ℕ)) (x : List Bool) (y : ℕ) :
    lookupTab ((x, y) :: tab) = Function.update (lookupTab tab) (none, x) (some y) := by
  funext ⟨tag, x'⟩; cases tag with
  | some _ => simp [lookupTab]
  | none =>
    by_cases hx : x' = x
    · subst hx; simp [lookupTab, List.lookup]
    · simp [lookupTab, List.lookup, hx, beq_false_of_ne hx]

open Classical in
/-- Prepending `((F.encDesc d', x), w)` updates `lookupH1Other` at `.hashGroup d' x`. -/
theorem lookupH1Other_cons (F : DecodablePrimeOrderGroupFamily)
    (h1o : List ((List Bool × List Bool) × List Bool)) (d' : F.Desc) (x w : List Bool) :
    lookupH1Other F (((F.encDesc d', x), w) :: h1o) =
      Function.update (lookupH1Other F h1o) (.hashGroup d' x) (some w) := by
  funext q; cases q with
  | hashOut _ _ => simp [lookupH1Other]
  | hashGroup d'' x' =>
    by_cases h : (OPRFROQuery.hashGroup d'' x' : OPRFROQuery F) = .hashGroup d' x
    · cases h; simp [lookupH1Other, List.lookup]
    · have hne : (F.encDesc d'', x') ≠ (F.encDesc d', x) := fun heq => h (by
        rcases Prod.mk.inj heq with ⟨hd, hx⟩; rw [F.encDesc.injective hd, hx])
      simp [lookupH1Other, List.lookup, h, beq_false_of_ne hne]

/-- `stepTableList` maps identically onto `stepTableFn` via `lookupTab`. -/
theorem eval_stepTableList_map (outBits : ℕ → ℕ) (κ : ℕ) (x : List Bool)
    (tab : List (List Bool × ℕ)) :
    (stepTableList outBits κ x tab).eval.map (Prod.map id lookupTab) =
      stepTableFn outBits κ (none, x) (lookupTab tab) := by
  classical
  simp only [stepTableList, stepTableFn]
  cases hlu : tab.lookup x with
  | some y =>
    have hlu' : lookupTab tab (none, x) = some y := hlu
    rw [RandomOracle.answer_of_some _ (lookupTab tab) (none, x) y hlu']
    simp [PMF.pure_map]
  | none =>
    have hlu' : lookupTab tab (none, x) = none := hlu
    rw [RandomOracle.answer_of_none _ (lookupTab tab) (none, x) hlu']
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      Prod.map, id_eq, lookupTab_cons]; rfl

/-- `stepH1OtherList` is within statistical distance `1 / 2 ^ κ` of `stepH1OtherFn` via
`lookupH1Other`. -/
theorem closeTo_stepH1OtherList (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d' : F.Desc) (x : List Bool) (h1o : List ((List Bool × List Bool) × List Bool)) :
    CloseTo (stepH1OtherFn F d' x (lookupH1Other F h1o))
      ((stepH1OtherList F κ d' x h1o).eval.map (Prod.map id (lookupH1Other F)))
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  classical
  simp only [stepH1OtherFn, stepH1OtherList]
  cases hlu : h1o.lookup (F.encDesc d', x) with
  | some w =>
    have hlu' : lookupH1Other F h1o (.hashGroup d' x) = some w := hlu
    rw [RandomOracle.answer_of_some _ (lookupH1Other F h1o) (.hashGroup d' x) w hlu']
    simpa [PMF.pure_map] using (CloseTo.refl _).mono zero_le
  | none =>
    have hlu' : lookupH1Other F h1o (.hashGroup d' x) = none := hlu
    rw [RandomOracle.answer_of_none _ (lookupH1Other F h1o) (.hashGroup d' x) hlu']
    let f : ZMod (F.order d') → List Bool × (OPRFROQuery F → Option (List Bool)) := fun z =>
      (F.encode d' (z • F.generator d'),
        Function.update (lookupH1Other F h1o) (.hashGroup d' x)
          (some (F.encode d' (z • F.generator d'))))
    have hL : ((sampleUnitElem F d').eval.map Prod.snd).map
        (fun w => (w, Function.update (lookupH1Other F h1o) (.hashGroup d' x) (some w))) =
        ((PMF.uniformOfFintype (ZMod (F.order d'))ˣ).map Units.val).map f := by
      simp only [sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def, f, Units.smul_def]
    have hR : ((F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d' >>= fun r =>
        pure (F.smul (d', r, F.encode d' (F.generator d')),
          ((F.encDesc d', x), F.smul (d', r, F.encode d' (F.generator d'))) :: h1o)).eval.map
        (Prod.map id (lookupH1Other F))) =
        ((F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d').eval.map
          (Nat.cast : ℕ → ZMod (F.order d'))).map f := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def, Prod.map, id_eq, F.smul_encode, lookupH1Other_cons, f]
    rw [hL, hR]
    exact ((F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units κ d').symm).map f

/-- `stepTableList` is uniform strict PPT whenever `outBits` is polynomial-time computable. -/
@[fun_prop] theorem isPPTOn_stepTableList {α : Type} {enc : α ↪ List Bool} {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary)
    {κ : α → ℕ} {x : α → List Bool} {tab : α → List (List Bool × ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary) (hx : ComputableInPolyTime x enc encBits)
    (htab : ComputableInPolyTime tab enc (encList (encProd encBits encNat))) :
    IsPPTOn enc (encProd encNat (encList (encProd encBits encNat)))
      (fun a => stepTableList outBits (κ a) (x a) (tab a)) := by
  unfold stepTableList; realize_ppt

/-- `stepH1OtherList` is uniform strict PPT. -/
@[fun_prop] theorem isPPTOn_stepH1OtherList (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {d' : α → F.Desc} {x : α → List Bool}
    {h1o : α → List ((List Bool × List Bool) × List Bool)}
    (hκ : ComputableInPolyTime κ enc encUnary) (hd' : ComputableInPolyTime d' enc F.encDesc)
    (hx : ComputableInPolyTime x enc encBits)
    (hh1o : ComputableInPolyTime h1o enc (encList (encProd (encProd encBits encBits) encBits))) :
    IsPPTOn enc (encProd encBits (encList (encProd (encProd encBits encBits) encBits)))
      (fun a => stepH1OtherList F (κ a) (d' a) (x a) (h1o a)) := by
  unfold stepH1OtherList
  have _ : IsPPTOn enc encNat (fun a => F.toPrimeOrderGroupFamily.sampleNonzeroExp (κ a) (d' a)) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hκ hd'
  realize_ppt

/-! ### Word-port interface and reply-length cap for `OPRFExecSpec F` -/

/-- Bijective encoding layout for `OPRFInput`. -/
@[expose] port_equiv oprfInputEquiv :
    OPRFInput ≃ Unit ⊕ (List Bool ⊕ (Unit ⊕ (List Bool ⊕ Unit))) where
  | .params <=> .inl ()
  | .serverEval x <=> .inr (.inl x)
  | .allow <=> .inr (.inr (.inl ()))
  | .eval x <=> .inr (.inr (.inr (.inl x)))
  | .poll <=> .inr (.inr (.inr (.inr ())))

/-- Bijective encoding layout for `OPRFOutput Desc`. -/
@[expose] def oprfOutputEquiv (Desc : Type) : OPRFOutput Desc ≃ Desc ⊕ ℕ where
  toFun | .params d => .inl d | .value y => .inr y
  invFun | .inl d => .params d | .inr y => .value y
  left_inv | .params _ => rfl | .value _ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl

/-- Bijective encoding layout for `OPRFNetQ`. -/
@[expose] port_equiv oprfNetQEquiv :
    OPRFNetQ ≃ Unit ⊕ (Unit ⊕ (List Bool ⊕ (Unit ⊕ List Bool))) where
  | .readParams <=> .inl ()
  | .readBlinded <=> .inr (.inl ())
  | .deliverToServer a <=> .inr (.inr (.inl a))
  | .readResponse <=> .inr (.inr (.inr (.inl ())))
  | .deliverToClient b <=> .inr (.inr (.inr (.inr b)))

/-- Bijective encoding layout for `OPRFNetR Desc`. -/
@[expose] def oprfNetREquiv (Desc : Type) :
    OPRFNetR Desc ≃ Desc ⊕ (Option (List Bool) ⊕ Unit) where
  toFun | .params d => .inl d | .msg w => .inr (.inl w) | .ack => .inr (.inr ())
  invFun | .inl d => .params d | .inr (.inl w) => .msg w | .inr (.inr ()) => .ack
  left_inv | .params _ => rfl | .msg _ => rfl | .ack => rfl
  right_inv | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr ()) => rfl

/-- Bijective encoding layout for `OPRFROQuery F`. -/
@[expose] def oprfROQueryEquiv (F : DecodablePrimeOrderGroupFamily) :
    OPRFROQuery F ≃ (F.Desc × List Bool) ⊕ (List Bool × List Bool) where
  toFun | .hashGroup d x => .inl (d, x) | .hashOut x u => .inr (x, u)
  invFun | .inl (d, x) => .hashGroup d x | .inr (x, u) => .hashOut x u
  left_inv | .hashGroup _ _ => rfl | .hashOut _ _ => rfl
  right_inv | .inl _ => rfl | .inr _ => rfl

/-- Bijective encoding layout for `OPRFROValue`. -/
@[expose] port_equiv oprfROValueEquiv : OPRFROValue ≃ List Bool ⊕ ℕ where
  | .groupElem w <=> .inl w
  | .digest y <=> .inr y

/-- Single-party input/output word port for `foprf` and `oprfReal`. -/
@[expose] def oprfInputPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort OPRFInput (OPRFOutput F.Desc) :=
  WordPort.ofEquiv oprfInputEquiv
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits
      (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits Decoder.unit))))
    (oprfOutputEquiv F.Desc) (Decoder.sum descDecoder Decoder.nat)

/-- Party-indexed word port `(Fin 2 × OPRFInput) → Option (OPRFOutput F.Desc)` for `UCOPRF`. -/
@[expose] def oprfPartyPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort (Fin 2 × OPRFInput) (Option (OPRFOutput F.Desc)) :=
  WordPort.party (oprfInputPort F descDecoder)

/-- Local random-oracle word port for `OPRFROQuery F` / `OPRFROValue`. -/
@[expose] def oprfROPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort (OPRFROQuery F) OPRFROValue :=
  WordPort.ofEquiv (oprfROQueryEquiv F)
    (Decoder.sum (Decoder.pair descDecoder Decoder.bits) (Decoder.pair Decoder.bits Decoder.bits))
    oprfROValueEquiv (Decoder.sum Decoder.bits Decoder.nat)

/-- Unrouted `oprfHybrid` network word port. -/
@[expose] def oprfOwnNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort OPRFNetQ (OPRFNetR F.Desc) :=
  WordPort.ofEquiv oprfNetQEquiv
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.unit
      (Decoder.sum Decoder.bits (Decoder.sum Decoder.unit Decoder.bits))))
    (oprfNetREquiv F.Desc)
    (Decoder.sum descDecoder (Decoder.sum (Decoder.option Decoder.bits) Decoder.unit))

/-- Routed real network word port for `oprfReal` (party routing + `OPRFNetQ` + routed `oprfRO`). -/
@[expose] def oprfRealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    WordPort (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) :=
  WordPort.sum (oprfPartyPort F descDecoder)
    (WordPort.sum (oprfOwnNetPort F descDecoder)
      (WordPort.sum (WordPort.party (oprfROPort F descDecoder)) (oprfROPort F descDecoder)))

/-- Combined execution word interface for absorbed `oprfReal` environments (`OPRFExecSpec F`). -/
abbrev oprfExecWire (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordInterface (OPRFExecSpec F) :=
  WordInterface.exec (oprfPartyPort F descDecoder) (oprfRealNetPort F descDecoder)

/-- `F.encDesc` as a bit-string view is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encDesc_bits (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => F.encDesc (d a)) enc encBits :=
  hd.encoding_comp

/-- `oprfInputEquiv` is polynomial-time computable on `(oprfInputPort F descDecoder).query`. -/
@[fun_prop] theorem computableInPolyTime_oprfInputEquiv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → OPRFInput}
    (hf : ComputableInPolyTime f enc (oprfInputPort F descDecoder).query) :
    ComputableInPolyTime (fun a => oprfInputEquiv (f a)) enc
      (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits encUnit)))) :=
  hf.of_enc_eq fun _ => rfl

/-- `(oprfOutputEquiv F.Desc).symm` is polynomial-time computable into
`(oprfInputPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfOutputEquiv_symm (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → F.Desc ⊕ ℕ}
    (hf : ComputableInPolyTime f enc (encSum F.encDesc encNat)) :
    ComputableInPolyTime (fun a => (oprfOutputEquiv F.Desc).symm (f a)) enc
      (oprfInputPort F descDecoder).reply :=
  hf.of_enc_eq fun _ => by simp [oprfInputPort, WordPort.ofEquiv, WordPort.ofDecoder]

/-- `oprfNetQEquiv` is polynomial-time computable on `(oprfOwnNetPort F descDecoder).query`. -/
@[fun_prop] theorem computableInPolyTime_oprfNetQEquiv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → OPRFNetQ}
    (hf : ComputableInPolyTime f enc (oprfOwnNetPort F descDecoder).query) :
    ComputableInPolyTime (fun a => oprfNetQEquiv (f a)) enc
      (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit encBits)))) :=
  hf.of_enc_eq fun _ => rfl

/-- `(oprfNetREquiv F.Desc).symm` is polynomial-time computable into
`(oprfOwnNetPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfNetREquiv_symm (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {f : α → F.Desc ⊕ (Option (List Bool) ⊕ Unit)}
    (hf : ComputableInPolyTime f enc (encSum F.encDesc (encSum (encOption encBits) encUnit))) :
    ComputableInPolyTime (fun a => (oprfNetREquiv F.Desc).symm (f a)) enc
      (oprfOwnNetPort F descDecoder).reply :=
  hf.of_enc_eq fun _ => by simp [oprfOwnNetPort, WordPort.ofEquiv, WordPort.ofDecoder]

/-- `oprfROQueryEquiv F` is polynomial-time computable on `(oprfROPort F descDecoder).query`. -/
@[fun_prop] theorem computableInPolyTime_oprfROQueryEquiv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → OPRFROQuery F}
    (hf : ComputableInPolyTime f enc (oprfROPort F descDecoder).query) :
    ComputableInPolyTime (fun a => oprfROQueryEquiv F (f a)) enc
      (encSum (encProd F.encDesc encBits) (encProd encBits encBits)) :=
  hf.of_enc_eq fun _ => rfl

/-- `oprfROValueEquiv.symm` is polynomial-time computable into
`(oprfROPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfROValueEquiv_symm (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → List Bool ⊕ ℕ}
    (hf : ComputableInPolyTime f enc (encSum encBits encNat)) :
    ComputableInPolyTime (fun a => oprfROValueEquiv.symm (f a)) enc
      (oprfROPort F descDecoder).reply :=
  hf.of_enc_eq fun _ => by simp [oprfROPort, WordPort.ofEquiv, WordPort.ofDecoder]

/-- `OPRFOutput.params` is polynomial-time computable into `(oprfInputPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfOutput_params (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → F.Desc}
    (hf : ComputableInPolyTime f enc F.encDesc) :
    ComputableInPolyTime (fun a => OPRFOutput.params (f a)) enc
      (oprfInputPort F descDecoder).reply :=
  computableInPolyTime_oprfOutputEquiv_symm F descDecoder
    ((ComputableInPolyTime.sumInl F.encDesc encNat).comp hf)

/-- `OPRFOutput.value` is polynomial-time computable into `(oprfInputPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfOutput_value (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => (OPRFOutput.value (f a) : OPRFOutput F.Desc)) enc
      (oprfInputPort F descDecoder).reply :=
  computableInPolyTime_oprfOutputEquiv_symm F descDecoder
    ((ComputableInPolyTime.sumInr F.encDesc encNat).comp hf)

/-- `OPRFNetR.params` is polynomial-time computable into `(oprfOwnNetPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfNetR_params (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → F.Desc}
    (hf : ComputableInPolyTime f enc F.encDesc) :
    ComputableInPolyTime (fun a => OPRFNetR.params (f a)) enc
      (oprfOwnNetPort F descDecoder).reply :=
  computableInPolyTime_oprfNetREquiv_symm F descDecoder
    ((ComputableInPolyTime.sumInl F.encDesc (encSum (encOption encBits) encUnit)).comp hf)

/-- `OPRFNetR.msg` is polynomial-time computable into `(oprfOwnNetPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfNetR_msg (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → Option (List Bool)}
    (hf : ComputableInPolyTime f enc (encOption encBits)) :
    ComputableInPolyTime (fun a => (OPRFNetR.msg (f a) : OPRFNetR F.Desc)) enc
      (oprfOwnNetPort F descDecoder).reply :=
  computableInPolyTime_oprfNetREquiv_symm F descDecoder
    ((ComputableInPolyTime.sumInr F.encDesc (encSum (encOption encBits) encUnit)).comp
      ((ComputableInPolyTime.sumInl (encOption encBits) encUnit).comp hf))

/-- `OPRFROValue.groupElem` is polynomial-time computable into
`(oprfROPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfROValue_groupElem (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => OPRFROValue.groupElem (f a)) enc
      (oprfROPort F descDecoder).reply :=
  computableInPolyTime_oprfROValueEquiv_symm F descDecoder
    ((ComputableInPolyTime.sumInl encBits encNat).comp hf)

/-- `OPRFROValue.digest` is polynomial-time computable into `(oprfROPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_oprfROValue_digest (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => OPRFROValue.digest (f a)) enc
      (oprfROPort F descDecoder).reply :=
  computableInPolyTime_oprfROValueEquiv_symm F descDecoder
    ((ComputableInPolyTime.sumInr encBits encNat).comp hf)

/-- Uniform reply-length cap for lowering `OPRFExecSpec F` when off-group `H₁(d', x)` queries
satisfy `F.elemLenBound d' ≤ elemCap κ d`. -/
@[expose] def oprfReplyCap (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) (κ : ℕ) (d : F.Desc) : ℕ :=
  (F.encDesc d).length + elemCap κ d + outBits κ + 12

/-- Dummy reply for post-win freezing on `OPRFExecSpec F`. -/
@[expose] def oprfDummyReply (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) → OPRFExecSpec F q
  | .inl _ => none
  | .inr (.inl _) => .inl none
  | .inr (.inr (.inl .readParams)) => .inr (.inl (.params d))
  | .inr (.inr (.inl .readBlinded)) => .inr (.inl (.msg none))
  | .inr (.inr (.inl .readResponse)) => .inr (.inl (.msg none))
  | .inr (.inr (.inl (.deliverToServer _))) => .inr (.inl .ack)
  | .inr (.inr (.inl (.deliverToClient _))) => .inr (.inl .ack)
  | .inr (.inr (.inr (.inl _))) => .inr (.inr (.inl none))
  | .inr (.inr (.inr (.inr (.hashGroup _ _)))) => .inr (.inr (.inr (.groupElem [])))
  | .inr (.inr (.inr (.inr (.hashOut _ _)))) => .inr (.inr (.inr (.digest 0)))

/-- Reply-validity predicate on `OPRFExecSpec F` for session group `d`, element-length cap `B`,
and digest length `m`. -/
@[expose] def OPRFReplyFits (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (B m : ℕ) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) → OPRFExecSpec F q → Prop
  | .inl _, none => True
  | .inl _, some (.params d') => d' = d
  | .inl _, some (.value y) => (encNat y).length ≤ m
  | .inr _, .inl none => True
  | .inr _, .inl (some (.params d')) => d' = d
  | .inr _, .inl (some (.value y)) => (encNat y).length ≤ m
  | .inr _, .inr (.inl (.params d')) => d' = d
  | .inr _, .inr (.inl (.msg none)) => True
  | .inr _, .inr (.inl (.msg (some w))) => w.length ≤ B
  | .inr _, .inr (.inl .ack) => True
  | .inr _, .inr (.inr (.inl none)) => True
  | .inr _, .inr (.inr (.inl (some (.groupElem w)))) => w.length ≤ B
  | .inr _, .inr (.inr (.inl (some (.digest y)))) => (encNat y).length ≤ m
  | .inr _, .inr (.inr (.inr (.groupElem w))) => w.length ≤ B
  | .inr _, .inr (.inr (.inr (.digest y))) => (encNat y).length ≤ m

/-- Off-group element-length bound on a single `OPRFExecSpec F` query: every `hashGroup d' x`
query satisfies `F.elemLenBound d' ≤ B`. -/
@[expose] def OPRFQueryElemBound (F : DecodablePrimeOrderGroupFamily) (B : ℕ) :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → Prop
  | .inr (.inr (.inr (.inl (_, .hashGroup d' _)))) => F.elemLenBound d' ≤ B
  | .inr (.inr (.inr (.inr (.hashGroup d' _)))) => F.elemLenBound d' ≤ B
  | _ => True

/-- Dynamic off-group element-length bound on `ProbOracleComp (OPRFExecSpec F) α`: along every
continuation whose replies satisfy `OPRFReplyFits F d B m`, every `hashGroup d' x` query satisfies
`F.elemLenBound d' ≤ B`. -/
inductive OPRFElemBoundedAt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (B m : ℕ) :
    ∀ {α : Type}, ProbOracleComp (OPRFExecSpec F) α → Prop
  | pure {α : Type} (a : α) : OPRFElemBoundedAt F d B m (pure a)
  | coin {α : Type} (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (OPRFExecSpec F) α)
      (h : ∀ r, OPRFElemBoundedAt F d B m (cont r)) :
      OPRFElemBoundedAt F d B m (PFunctor.FreeM.liftBind (Sum.inl k) cont)
  | query {α : Type} (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (cont : OPRFExecSpec F q → ProbOracleComp (OPRFExecSpec F) α)
      (hq : OPRFQueryElemBound F B q)
      (hcont : ∀ r, OPRFReplyFits F d B m q r → OPRFElemBoundedAt F d B m (cont r)) :
      OPRFElemBoundedAt F d B m (PFunctor.FreeM.liftBind (Sum.inr q) cont)

/-- Static `QueriesSatisfy` implies dynamic `OPRFElemBoundedAt`. -/
theorem OPRFElemBoundedAt.of_queriesSatisfy {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {B m : ℕ} {α : Type} {P : ProbOracleComp (OPRFExecSpec F) α}
    (h : P.QueriesSatisfy (OPRFQueryElemBound F B)) :
    OPRFElemBoundedAt F d B m P := by
  classical
  have hgen : ∀ {Q : ProbOracleComp (OPRFExecSpec F) α} {n}, OracleComp.IsCostBounded
      (fun q => if Sum.elim (fun _ => True) (OPRFQueryElemBound F B) q then 0 else 1) Q n →
      n = 0 → OPRFElemBoundedAt F d B m Q := by
    intro Q n hcb
    induction hcb with
    | pure a _ => intro _; exact .pure a
    | liftBind q cont k _ ih =>
      intro h0
      rcases q with m' | q
      · exact .coin m' cont fun r => ih r (by simpa using h0)
      · by_cases hq : OPRFQueryElemBound F B q
        · exact .query q cont hq fun r _ => ih r (by simpa [hq] using h0)
        · simp [hq] at h0
  exact hgen h rfl

/-- Any reply satisfying `OPRFReplyFits` encodes within `oprfReplyCap` bits. -/
theorem length_reply_le_of_fits (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (r : OPRFExecSpec F q) (hfit : OPRFReplyFits F d (elemCap κ d) (outBits κ) q r) :
    ((oprfExecWire F descDecoder).reply q r).length ≤ oprfReplyCap F outBits elemCap κ d := by
  rcases q with _ | _
  · rcases r with _ | (_ | _) <;> simp only [OPRFReplyFits] at hfit <;> try subst hfit
    all_goals
      change (encSilentOption ((oprfOutputEquiv F.Desc).toEmbedding.trans
        (encSum F.encDesc encNat)) _).length ≤ _
      enc_len [oprfOutputEquiv, oprfReplyCap, Equiv.toEmbedding, Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk, Equiv.coe_fn_mk]
  · rcases r with (_ | (_ | _)) | ((_ | (_ | _) | _) | ((_ | (_ | _)) | (_ | _))) <;>
      simp only [OPRFReplyFits] at hfit <;> try subst hfit
    all_goals
      change (encSum (encSilentOption ((oprfOutputEquiv F.Desc).toEmbedding.trans
          (encSum F.encDesc encNat)))
        (encSum ((oprfNetREquiv F.Desc).toEmbedding.trans
            (encSum F.encDesc (encSum (encOption encBits) encUnit)))
          (encSum (encSilentOption (oprfROValueEquiv.toEmbedding.trans (encSum encBits encNat)))
            (oprfROValueEquiv.toEmbedding.trans (encSum encBits encNat)))) _).length ≤ _
      enc_len [oprfOutputEquiv, oprfNetREquiv, oprfROValueEquiv, oprfReplyCap, encUnit_apply,
        Equiv.toEmbedding, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
        Equiv.coe_fn_mk]

/-- `oprfDummyReply` always satisfies `OPRFReplyFits`. -/
theorem oprfReplyFits_dummy (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (B m : ℕ) (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) :
    OPRFReplyFits F d B m q (oprfDummyReply F d q) := by
  rcases q with _ | (_ | (_ | (_ | _))) <;> try trivial
  · rename_i nq; cases nq <;> simp [oprfDummyReply, OPRFReplyFits]
  · rename_i roQ; cases roQ <;> simp [oprfDummyReply, OPRFReplyFits, encNat]

/-- Lowering an `OPRFElemBoundedAt` program through `oprfExecWire` preserves its joint law against
any stateful oracle whose supported replies preserve `inv` and satisfy `OPRFReplyFits`. -/
theorem runWith_lowerWith_eq_of_elemBounded {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc) {α σ : Type}
    (oracle : (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT σ PMF (OPRFExecSpec F q))
    (inv : σ → Prop)
    (hstep : ∀ q s, inv s → OPRFQueryElemBound F (elemCap κ d) q →
      ∀ x ∈ (oracle q s).support, OPRFReplyFits F d (elemCap κ d) (outBits κ) q x.1 ∧ inv x.2)
    {P : ProbOracleComp (OPRFExecSpec F) α}
    (hP : OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) P) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith ((oprfExecWire F descDecoder).encodeOracle oracle)
        (P.lowerWith (oprfExecWire F descDecoder) (oprfReplyCap F outBits elemCap κ d)) s =
      ProbOracleComp.runWith oracle P s := by
  let I := oprfExecWire F descDecoder
  let lim := oprfReplyCap F outBits elemCap κ d
  induction hP generalizing s with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | coin k cont _ ih =>
    have hq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ _) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    simp only [hq, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun r => ih r s hs)
  | query q cont hq _ ih =>
    have hq' : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ _) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    rw [hq', ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    have hlow : ProbOracleComp.runWith (I.encodeOracle oracle) (I.lowerQuery lim q) s =
        oracle q s := by
      rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, WordInterface.encodeOracle_apply]
      generalize hq'' : I.decodeQuery (I.channel q) (I.request q) = q'
      rw [I.decodeQuery_request] at hq''; subst hq''
      simp only [PMF.map_comp, Function.comp_def]
      refine (PMF.map_congr_on_support (oracle q s) _ id fun x hx => ?_).trans (PMF.map_id _)
      dsimp only [Prod.map, id_eq]
      rw [List.take_of_length_le (length_reply_le_of_fits F descDecoder outBits elemCap κ d q x.1
        (hstep q s hs hq x hx).1), I.decodeReply_reply]
    change (ProbOracleComp.runWith (I.encodeOracle oracle) (I.lowerQuery lim q) s).bind _ = _
    rw [hlow]
    refine PMF.bind_congr_on_support _ _ _ fun x hx =>
      ih x.1 (hstep q s hs hq x hx).1 x.2 (hstep q s hs hq x hx).2

/-- Lowered-interpretation equivalence for stateful `OPRFExecSpec F` reduction handlers: if
`wordStep` matches `step` after decoding requests and encoding replies through `oprfExecWire`, and
every supported `step` reply fits within `OPRFReplyFits` while preserving `inv`, then interpreting
the lowered `OPRFElemBoundedAt` program `P` with `wordStep` has the same law as interpreting `P`
directly with `step`. -/
theorem runWith_run_interpret_lowerWith_eq_of_elemBounded {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc) {α σ Op ExtState : Type}
    (oracle : Op × List Bool → StateT ExtState PMF (List Bool))
    (step : (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT σ (FunctionOracleComp Op) (OPRFExecSpec F q))
    (wordStep : (oprfExecWire F descDecoder).Channel × List Bool →
      StateT σ (FunctionOracleComp Op) (List Bool))
    (hword : ∀ ch w st ext,
      ProbOracleComp.runWith oracle (wordStep (ch, w) st) ext =
        ProbOracleComp.runWith oracle
          ((fun p => ((oprfExecWire F descDecoder).reply
            ((oprfExecWire F descDecoder).decodeQuery ch w) p.1, p.2)) <$>
            step ((oprfExecWire F descDecoder).decodeQuery ch w) st) ext)
    (inv : σ → Prop)
    (hstep : ∀ q st, inv st → OPRFQueryElemBound F (elemCap κ d) q →
      ∀ ext rep st' ext',
        ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle (step q st) ext).support →
        OPRFReplyFits F d (elemCap κ d) (outBits κ) q rep ∧ inv st')
    {P : ProbOracleComp (OPRFExecSpec F) α}
    (hP : OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) P)
    (s₀ : σ) (hs₀ : inv s₀) (ext : ExtState) :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            wordStep)
          (P.lowerWith (oprfExecWire F descDecoder)
            (oprfReplyCap F outBits elemCap κ d))).run s₀) ext =
      ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            step)
          P).run s₀) ext := by
  let I := oprfExecWire F descDecoder
  let stepO : (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (σ × ExtState) PMF (OPRFExecSpec F q) :=
    fun q state =>
      (ProbOracleComp.runWith oracle (step q state.1) state.2).map
        fun ⟨⟨r, st'⟩, ext'⟩ => (r, (st', ext'))
  have hL : ProbOracleComp.runWith oracle
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          wordStep)
        (P.lowerWith I (oprfReplyCap F outBits elemCap κ d))).run s₀) ext =
      (ProbOracleComp.runWith (I.encodeOracle stepO)
        (P.lowerWith I (oprfReplyCap F outBits elemCap κ d)) (s₀, ext)).map
        fun ⟨a, b, c⟩ => ((a, b), c) := by
    rw [ProbOracleComp.runWith_run_interpret]
    refine congrArg (PMF.map _) (congrArg (fun h => ProbOracleComp.runWith h _ _) ?_)
    funext ⟨ch, w⟩ ⟨st, e⟩
    rw [WordInterface.encodeOracle_apply]
    dsimp only [StateT.run, stepO]
    rw [hword ch w st e, ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
    rfl
  rw [hL, ProbOracleComp.runWith_run_interpret]
  refine congrArg (PMF.map _) (runWith_lowerWith_eq_of_elemBounded descDecoder outBits elemCap κ d
    stepO (fun state => inv state.1) (fun q state hst hq x hx => ?_) hP (s₀, ext) hs₀)
  simp only [stepO, PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨⟨rep, st'⟩, ext'⟩, hy, rfl⟩
  exact hstep q state.1 hst hq state.2 rep st' ext' hy

/-- Decoded payload length bound on a single party-channel word request. -/
@[expose] def oprfPartyReqPayloadLen (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) : ℕ :=
  match (oprfPartyPort F descDecoder).queryDecoder.decode req with
  | (_, .serverEval m) => m.length
  | (_, .eval m) => m.length
  | _ => 0

/-- Decoded payload length bound on a single network-channel word request (returning `0` on
non-RO network requests). -/
@[expose] noncomputable def oprfNetReqPayloadLen (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) : ℕ :=
  match (oprfRealNetPort F descDecoder).queryDecoder.decode req with
  | .inr (.inr (.inl (_, .hashGroup d' x))) => (F.encDesc d').length + x.length + F.elemLenBound d'
  | .inr (.inr (.inr (.hashGroup d' x))) => (F.encDesc d').length + x.length + F.elemLenBound d'
  | .inr (.inr (.inl (_, .hashOut x u))) => x.length + u.length
  | .inr (.inr (.inr (.hashOut x u))) => x.length + u.length
  | _ => 0

/-- Payload length measure on a decoded `OPRFExecSpec F` query (zero on queries without
variable-size payloads). -/
@[expose] noncomputable def oprfExecPayloadLen (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → ℕ
  | .inl (_, .serverEval m) => m.length
  | .inl (_, .eval m) => m.length
  | .inr (.inr (.inr (.inl (_, .hashGroup d' x)))) =>
      (F.encDesc d').length + x.length + F.elemLenBound d'
  | .inr (.inr (.inr (.inr (.hashGroup d' x)))) =>
      (F.encDesc d').length + x.length + F.elemLenBound d'
  | .inr (.inr (.inr (.inl (_, .hashOut x u)))) => x.length + u.length
  | .inr (.inr (.inr (.inr (.hashOut x u)))) => x.length + u.length
  | _ => 0

/-- `oprfPartyReqPayloadLen` is computable in polynomial time (unary output). -/
@[fun_prop] theorem computableInPolyTime_oprfPartyReqPayloadLen (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime (oprfPartyReqPayloadLen F descDecoder) encBits encUnary := by
  have h : ComputableInPolyTime
      (fun req =>
        match oprfInputEquiv ((oprfPartyPort F descDecoder).queryDecoder.decode req).2 with
        | .inr (.inl m) => m.length
        | .inr (.inr (.inr (.inl m))) => m.length
        | _ => 0) encBits encUnary := by
    realize_ppt [oprfPartyPort, WordPort.party, oprfInputPort]
  exact h.of_enc_eq fun req => by
    dsimp only [oprfPartyReqPayloadLen]
    cases (oprfPartyPort F descDecoder).queryDecoder.decode req; rename_i i inp
    cases inp <;> rfl

/-- `oprfNetReqPayloadLen` is computable in polynomial time (unary output). -/
@[fun_prop] theorem computableInPolyTime_oprfNetReqPayloadLen (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime (oprfNetReqPayloadLen F descDecoder) encBits encUnary := by
  have h : ComputableInPolyTime
      (fun req => match (oprfRealNetPort F descDecoder).queryDecoder.decode req with
        | .inr (.inr (.inl (_, roQ))) => match oprfROQueryEquiv F roQ with
            | .inl (d', x) => (F.encDesc d').length + x.length + F.elemLenBound d'
            | .inr (x, u) => x.length + u.length
        | .inr (.inr (.inr roQ)) => match oprfROQueryEquiv F roQ with
            | .inl (d', x) => (F.encDesc d').length + x.length + F.elemLenBound d'
            | .inr (x, u) => x.length + u.length
        | _ => 0) encBits encUnary := by
    realize_ppt [oprfRealNetPort, WordPort.sum, WordPort.party, oprfROPort]
  exact h.of_enc_eq fun req => by
    dsimp only [oprfNetReqPayloadLen]
    rcases (oprfRealNetPort F descDecoder).queryDecoder.decode req with
      _ | (_ | (⟨_, roQ⟩ | roQ)) <;> try rfl
    · cases roQ <;> rfl
    · cases roQ <;> rfl

/-- The combined party/network request payload length is polynomially bounded in request bit
length. -/
theorem polyBounded_oprfReqPayloadLen (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    PolyBounded (fun w : List Bool => w.length)
      (fun w => oprfPartyReqPayloadLen F descDecoder w + oprfNetReqPayloadLen F descDecoder w) := by
  have hc : ComputableInPolyTime
      (fun w : List Bool =>
        oprfPartyReqPayloadLen F descDecoder w + oprfNetReqPayloadLen F descDecoder w)
      encBits encUnary := by
    have _ := computableInPolyTime_oprfPartyReqPayloadLen F descDecoder
    have _ := computableInPolyTime_oprfNetReqPayloadLen F descDecoder
    fun_prop
  simpa only [encBits_apply, encUnary_apply, List.length_replicate] using hc.polyBounded_length

/-! ### Generic absorbing-win coupling with per-query TV drift -/

/-- Running `ProbOracleComp.runWith` against a stateless `Unit` oracle matches
`ProbOracleComp.run`. -/
theorem runWith_unit_map_fst {Query α : Type} {spec : Query → Type}
    (f : (q : Query) → spec q) (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (fun q () => PMF.pure (f q, ())) prog ()).map Prod.fst =
      (prog.run fun q => pure (f q)).eval := by
  induction prog with
  | pure a =>
    change (ProbOracleComp.runWith (fun q () => PMF.pure (f q, ())) (pure a) ()).map Prod.fst =
      ((pure a : ProbOracleComp spec α).run fun q => pure (f q)).eval
    simp [ProbOracleComp.runWith_pure, ProbOracleComp.run_pure]
  | liftBind q cont ih =>
    rcases q with m | q
    · have hq : PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ Query) cont =
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) := rfl
      rw [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
      simp only [Function.comp_def, ih]
    · have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ Query) cont =
          (ProbOracleComp.query q >>= cont) := rfl
      rw [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_bind, PMF.pure_bind, ih]

/-- Once an absorbing invariant-guarded `win` flag is `true`, `runWith` finishes with `win = true`
with probability `1`. -/
theorem runWith_win_eq_one {ι : Type} {Spec : ι → Type} {α S : Type}
    (h : (q : ι) → StateT S PMF (Spec q)) (Inv : S → Prop) (win : S → Bool)
    (hstay : ∀ q s, Inv s → win s = true → ∀ x ∈ (h q s).support, Inv x.2 ∧ win x.2 = true)
    (P : ProbOracleComp Spec α) {s : S} (hs : Inv s) (hw : win s = true) :
    ((ProbOracleComp.runWith h P s).map fun x => win x.2) true = 1 := by
  induction P generalizing s with
  | pure a =>
    change ((ProbOracleComp.runWith h (pure a) s).map fun x => win x.2) true = 1
    simp [ProbOracleComp.runWith_pure, hw]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      have hq : PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ι) cont =
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) := rfl
      rw [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
        PMF.bind_map, PMF.bind_apply]
      simp only [Function.comp_def, ih _ hs hw, mul_one, PMF.tsum_coe]
    | inr q =>
      have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ι) cont =
          (ProbOracleComp.query q >>= cont) := rfl
      rw [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
        PMF.bind_apply]
      have hcongr : ∀ x : Spec q × S,
          h q s x * ((ProbOracleComp.runWith h (cont x.1) x.2).map fun y => win y.2) true =
            h q s x := fun x => by
        by_cases hx : x ∈ (h q s).support
        · obtain ⟨hi', hw'⟩ := hstay q s hs hw x hx; rw [ih x.1 hi' hw', mul_one]
        · rw [PMF.mem_support_iff, not_not] at hx; rw [hx, zero_mul]
      simp_rw [hcongr]; exact PMF.tsum_coe _

/-- Generic absorbing-win coupling with per-query TV drift `ε`: if `h₂` simulates `h₁` through
`proj` within TV distance `ε` while `bad (proj s₂) = false` and freezes at `win = true` once
`bad (proj s₂) = true`, then for every `n`-query-bounded program `P`,
`Pr[bad] ≤ Pr[win] + n * ε`. -/
theorem runWith_bad_le_win_of_closeTo {ι : Type} {Spec : ι → Type} {α S₁ S₂ : Type}
    (h₁ : (q : ι) → StateT S₁ PMF (Spec q)) (h₂ : (q : ι) → StateT S₂ PMF (Spec q))
    (proj : S₂ → S₁) (Inv : S₂ → Prop) (bad : S₁ → Bool) (win : S₂ → Bool) (ε : ℝ≥0∞)
    (hwin_of_bad : ∀ s₂, Inv s₂ → bad (proj s₂) = true → win s₂ = true)
    (hwin_stay : ∀ q s₂, Inv s₂ → win s₂ = true → ∀ x ∈ (h₂ q s₂).support, win x.2 = true)
    (hstep_inv : ∀ q s₂, Inv s₂ → ∀ x ∈ (h₂ q s₂).support, Inv x.2)
    (hstep_close : ∀ q s₂, Inv s₂ → bad (proj s₂) = false →
      CloseTo (h₁ q (proj s₂)) ((h₂ q s₂).map (Prod.map id proj)) ε)
    {P : ProbOracleComp Spec α} {n : ℕ} (hP : P.IsQueryBounded n)
    {s₂ : S₂} (hs₂ : Inv s₂) :
    ((ProbOracleComp.runWith h₁ P (proj s₂)).map fun x => bad x.2) true ≤
      ((ProbOracleComp.runWith h₂ P s₂).map fun x => win x.2) true + n * ε := by
  induction hP generalizing s₂ with
  | pure a n =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply]
    cases hb : bad (proj s₂)
    · simp
    · simp [hwin_of_bad s₂ hs₂ hb]
  | liftBind q cont m _ ih =>
    rcases q with k | q
    · change ((ProbOracleComp.runWith h₁ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
          (proj s₂)).map fun x => bad x.2) true ≤
        ((ProbOracleComp.runWith h₂ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
          s₂).map fun x => win x.2) true + ((m + 0 : ℕ) : ℝ≥0∞) * ε
      simp only [Nat.add_zero, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        PMF.map_bind, PMF.bind_map, PMF.bind_apply, Function.comp_def, tsum_pmf_mul_add]
      exact tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (ih r hs₂) zero_le
    · change ((ProbOracleComp.runWith h₁ (ProbOracleComp.query q >>= cont)
          (proj s₂)).map fun x => bad x.2) true ≤
        ((ProbOracleComp.runWith h₂ (ProbOracleComp.query q >>= cont)
          s₂).map fun x => win x.2) true + ((m + 1 : ℕ) : ℝ≥0∞) * ε
      cases hb : bad (proj s₂)
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind, PMF.map_bind]
        let k : Spec q × S₁ → PMF Bool := fun x =>
          (ProbOracleComp.runWith h₁ (cont x.1) x.2).map fun y => bad y.2
        have h1 : ((h₁ q (proj s₂)).bind k) true ≤
            (((h₂ q s₂).map (Prod.map id proj)).bind k) true + ε := by
          simpa only [PMF.toOuterMeasure_apply_singleton] using
            ((hstep_close q s₂ hs₂ hb).bind_left k) {true}
        have h2 : (((h₂ q s₂).map (Prod.map id proj)).bind k) true ≤
            ((h₂ q s₂).bind fun x =>
              (ProbOracleComp.runWith h₂ (cont x.1) x.2).map fun y => win y.2) true +
              (m : ℝ≥0∞) * ε := by
          rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply, tsum_pmf_mul_add]
          refine tsum_le_tsum fun x => ?_
          by_cases hx : x ∈ (h₂ q s₂).support
          · exact mul_le_mul_of_nonneg_left (ih x.1 (hstep_inv q s₂ hs₂ x hx)) zero_le
          · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
        calc ((h₁ q (proj s₂)).bind k) true
            ≤ (((h₂ q s₂).map (Prod.map id proj)).bind k) true + ε := h1
          _ ≤ (((h₂ q s₂).bind fun x =>
                (ProbOracleComp.runWith h₂ (cont x.1) x.2).map fun y => win y.2) true +
                (m : ℝ≥0∞) * ε) + ε := add_le_add h2 le_rfl
          _ = _ := by rw [add_assoc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      · rw [runWith_win_eq_one h₂ Inv win
          (fun r s hi hw x hx => ⟨hstep_inv r s hi x hx, hwin_stay r s hi hw x hx⟩)
          _ hs₂ (hwin_of_bad s₂ hs₂ hb)]
        exact (PMF.coe_le_one _ _).trans le_self_add

/-- Lowered-program version of `runWith_bad_le_win_of_closeTo`: if the lowered execution of `P`
under `oprfExecWire` is `n`-query-bounded and `P` satisfies `OPRFElemBoundedAt`, while both `h₁`
and `h₂` preserve `OPRFReplyFits` along supported queries, then `Pr[bad] ≤ Pr[win] + n * ε` on the
untruncated runs. -/
theorem runWith_bad_le_win_of_lowered_closeTo {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc) {α S₁ S₂ : Type}
    (h₁ : (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT S₁ PMF (OPRFExecSpec F q))
    (h₂ : (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT S₂ PMF (OPRFExecSpec F q))
    (proj : S₂ → S₁) (Inv₁ : S₁ → Prop) (Inv₂Fit Inv₂ : S₂ → Prop)
    (bad : S₁ → Bool) (win : S₂ → Bool) (ε : ℝ≥0∞)
    (hfits₁ : ∀ q s₁, Inv₁ s₁ → OPRFQueryElemBound F (elemCap κ d) q →
      ∀ x ∈ (h₁ q s₁).support, OPRFReplyFits F d (elemCap κ d) (outBits κ) q x.1 ∧ Inv₁ x.2)
    (hfits₂ : ∀ q s₂, Inv₂Fit s₂ → OPRFQueryElemBound F (elemCap κ d) q →
      ∀ x ∈ (h₂ q s₂).support, OPRFReplyFits F d (elemCap κ d) (outBits κ) q x.1 ∧ Inv₂Fit x.2)
    (hwin_of_bad : ∀ s₂, Inv₂ s₂ → bad (proj s₂) = true → win s₂ = true)
    (hwin_stay : ∀ q s₂, Inv₂ s₂ → win s₂ = true → ∀ x ∈ (h₂ q s₂).support, win x.2 = true)
    (hstep_inv : ∀ q s₂, Inv₂ s₂ → ∀ x ∈ (h₂ q s₂).support, Inv₂ x.2)
    (hstep_close : ∀ q s₂, Inv₂ s₂ → bad (proj s₂) = false →
      CloseTo (h₁ q (proj s₂)) ((h₂ q s₂).map (Prod.map id proj)) ε)
    {P : ProbOracleComp (OPRFExecSpec F) α} {n : ℕ}
    (hP : OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) P)
    (hQ : (P.lowerWith (oprfExecWire F descDecoder)
      (oprfReplyCap F outBits elemCap κ d)).IsQueryBounded n)
    {s₂ : S₂} (hs₁ : Inv₁ (proj s₂)) (hs₂Fit : Inv₂Fit s₂) (hs₂ : Inv₂ s₂) :
    ((ProbOracleComp.runWith h₁ P (proj s₂)).map fun x => bad x.2) true ≤
      ((ProbOracleComp.runWith h₂ P s₂).map fun x => win x.2) true + n * ε := by
  let I := oprfExecWire F descDecoder
  let lim := oprfReplyCap F outBits elemCap κ d
  rw [← runWith_lowerWith_eq_of_elemBounded descDecoder outBits elemCap κ d h₁ Inv₁ hfits₁ hP
      (proj s₂) hs₁,
    ← runWith_lowerWith_eq_of_elemBounded descDecoder outBits elemCap κ d h₂ Inv₂Fit hfits₂ hP
      s₂ hs₂Fit]
  refine runWith_bad_le_win_of_closeTo (I.encodeOracle h₁) (I.encodeOracle h₂) proj Inv₂ bad win ε
    hwin_of_bad ?_ ?_ ?_ hQ hs₂
  · intro ⟨ch, w⟩ s hinv hw x hx
    simp only [WordInterface.encodeOracle_apply, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hwin_stay (I.decodeQuery ch w) s hinv hw y hy
  · intro ⟨ch, w⟩ s hinv x hx
    simp only [WordInterface.encodeOracle_apply, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hstep_inv (I.decodeQuery ch w) s hinv y hy
  · intro ⟨ch, w⟩ s hinv hb
    let q := I.decodeQuery ch w
    have hL : I.encodeOracle h₁ (ch, w) (proj s) =
        (h₁ q (proj s)).map (Prod.map (I.reply q) id) :=
      WordInterface.encodeOracle_apply I h₁ ch w (proj s)
    have hR : (I.encodeOracle h₂ (ch, w) s).map (Prod.map id proj) =
        ((h₂ q s).map (Prod.map id proj)).map (Prod.map (I.reply q) id) := by
      rw [WordInterface.encodeOracle_apply]
      simp only [q, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
    rw [hL, hR]
    exact (hstep_close q s hinv hb).map (Prod.map (I.reply q) id)

/-- `oprfReplyCap` is computable in polynomial time (unary output). -/
@[fun_prop] theorem computableInPolyTime_oprfReplyCap (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary) :
    ComputableInPolyTime (fun p : ℕ × F.Desc => oprfReplyCap F outBits elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary := by
  have h1 : ComputableInPolyTime (fun p : ℕ × F.Desc => (F.encDesc p.2).length)
      (encProd encUnary F.encDesc) encUnary :=
    (ComputableInPolyTime.encoding_length F.encDesc).comp (.snd' .id')
  have h2 : ComputableInPolyTime (fun p : ℕ × F.Desc => outBits p.1)
      (encProd encUnary F.encDesc) encUnary := houtBits.comp (.fst' .id')
  dsimp only [oprfReplyCap]
  fun_prop

/-- Uniform polynomial query-count bound on lowered executions
`(absorbAdversary C A Z κ z).lowerWith` across all supported `(d, z)` from strict-PPT `gen`,
`draw`, and absorbed environment `hZ'`. -/
theorem exists_poly_queryBound_lowerWith (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (C : Finset (Fin 2))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder)) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
      ∀ κ d z, d ∈ (gen κ).eval.support → z ∈ (draw κ).eval.support →
        ((absorbAdversary C A Z κ z).lowerWith (oprfExecWire F descDecoder)
          (oprfReplyCap F outBits elemCap κ d)).IsQueryBounded (Q κ) := by
  obtain ⟨cg, dg, hglen⟩ := hgen.length_le
  obtain ⟨cz, dz, hzlen⟩ := hdraw.length_le
  obtain ⟨cr, dr, hrlen⟩ :=
    (computableInPolyTime_oprfReplyCap F outBits elemCap houtBits
      helemCap).polyBounded_length.exists_le
  obtain ⟨cq, dq, hqb⟩ := hZ'.query_bounds
  let Ldesc (κ : ℕ) : ℕ := cg * (κ + 1) ^ dg
  let Laux (κ : ℕ) : ℕ := cz * (κ + 1) ^ dz
  let Lcap (κ : ℕ) : ℕ := cr * (2 * κ + Ldesc κ + 2) ^ dr
  let Q (κ : ℕ) : ℕ := cq * (2 * κ + 4 * Lcap κ + Laux κ + 6) ^ dq
  refine ⟨Q, by dsimp only [Q, Lcap, Ldesc, Laux]; fun_prop, fun κ d z hd hz => ?_⟩
  have hdl : (F.encDesc d).length ≤ Ldesc κ := by
    simpa only [encUnary_apply, List.length_replicate] using hglen κ d hd
  have hzl : z.length ≤ Laux κ := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hzlen κ z hz
  have hcap : oprfReplyCap F outBits elemCap κ d ≤ Lcap κ := by
    have h1 := hrlen (κ, d)
    simp only [encUnary_apply, List.length_replicate] at h1
    refine h1.trans (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left ?_ dr))
    enc_len
  have hlen : (encEnvParam ⟨κ, oprfReplyCap F outBits elemCap κ d, z⟩).length + 1 ≤
      2 * κ + 4 * Lcap κ + Laux κ + 6 := by
    enc_len [encEnvParam_apply]
  exact (hqb ⟨κ, oprfReplyCap F outBits elemCap κ d, z⟩).1.mono
    (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left hlen dq))

/-- Support-averaged distinguishing advantage bound with an additive error term `δ`. -/
theorem advantage_bind_le_succProbability_bind_add {α : Type*} (μ : PMF α)
    (game1 game2 err : α → Game) (δ : ℝ≥0)
    (h : ∀ x ∈ μ.support, Game.advantage (game1 x) (game2 x) ≤ Game.succProbability (err x) + δ) :
    Game.advantage (μ.bind game1) (μ.bind game2) ≤ Game.succProbability (μ.bind err) + δ := by
  have hpt : ∀ x ∈ μ.support,
      game1 x true ≤ game2 x true + (err x true + (δ : ℝ≥0∞)) ∧
      game2 x true ≤ game1 x true + (err x true + (δ : ℝ≥0∞)) := by
    intro x hx
    have hreal := NNReal.coe_le_coe.mpr (h x hx)
    simp only [Game.coe_advantage, NNReal.coe_add, Game.coe_succProbability, abs_le] at hreal
    have h1 : (game1 x true).toReal ≤ (game2 x true).toReal + ((err x true).toReal + (δ : ℝ)) := by
      linarith
    have h2 : (game2 x true).toReal ≤ (game1 x true).toReal + ((err x true).toReal + (δ : ℝ)) := by
      linarith
    have hne : err x true + (δ : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩
    refine ⟨?_, ?_⟩
    · refine (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hne⟩)).mp ?_
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal]
      exact h1
    · refine (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hne⟩)).mp ?_
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal]
      exact h2
  have hsum : ∀ (f g : α → Game),
      (∀ x ∈ μ.support, f x true ≤ g x true + (err x true + (δ : ℝ≥0∞))) →
      (μ.bind f) true ≤ (μ.bind g) true + ((μ.bind err) true + (δ : ℝ≥0∞)) := by
    intro f g hfg
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply]
    have hpull : (∑' x, μ x * g x true) + ((∑' x, μ x * err x true) + (δ : ℝ≥0∞)) =
        ∑' x, μ x * (g x true + (err x true + (δ : ℝ≥0∞))) := by
      have h1 : (∑' x, μ x * err x true) + (δ : ℝ≥0∞) = ∑' x, μ x * (err x true + (δ : ℝ≥0∞)) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [h1, ← tsum_add]
      exact tsum_congr fun x => (mul_add _ _ _).symm
    rw [hpull]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hfg x hx) zero_le
    · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
  have hne : (μ.bind err) true + (δ : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩
  have hadv := Game.advantage_le_of_apply_le hne
    (hsum game1 game2 fun x hx => (hpt x hx).1)
    (hsum game2 game1 fun x hx => (hpt x hx).2)
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal] at hadv
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_add, Game.coe_succProbability] using hadv)

/-- Length invariant on `UnifiedState F d` ensuring every reply of `unifiedStep` fits within
`OPRFReplyFits`. -/
structure UnifiedFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (B : ℕ) (s : UnifiedState F d) : Prop where
  /-- Any stored outgoing server response fits in `B` bits. -/
  resp : ∀ w, s.resp = some w → w.length ≤ B
  /-- Any ready client digest has binary length at most `outBits κ`. -/
  ready : ∀ y, s.ready = some y → (encNat y).length ≤ outBits κ
  /-- Any cached off-group `H₁(d', x)` image fits in `F.elemLenBound d'`. -/
  h1Other : ∀ d' x w, s.h1Other (.hashGroup d' x) = some w → w.length ≤ F.elemLenBound d'
  /-- Any cached `H₂(x, u)` digest has binary length at most `outBits κ`. -/
  h2 : ∀ p y, s.h2 p = some y → (encNat y).length ≤ outBits κ
  /-- Any cached `foprf` table entry has binary length at most `outBits κ`. -/
  table : ∀ p y, s.table p = some y → (encNat y).length ≤ outBits κ

/-- The empty `UnifiedState` satisfies `UnifiedFits`. -/
theorem unifiedFits_empty (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (B : ℕ) : UnifiedFits F outBits κ d B {} :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h,
   fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

private theorem stepTableFn_fits {outBits : ℕ → ℕ} {κ : ℕ}
    {key : Option (List Bool) × List Bool} {tab : Option (List Bool) × List Bool → Option ℕ}
    (htab : ∀ p y, tab p = some y → (encNat y).length ≤ outBits κ)
    {x : ℕ × (Option (List Bool) × List Bool → Option ℕ)}
    (hx : x ∈ (stepTableFn outBits κ key tab).support) :
    (encNat x.1).length ≤ outBits κ ∧ ∀ p y, x.2 p = some y → (encNat y).length ≤ outBits κ := by
  classical
  simp only [stepTableFn] at hx
  cases hlu : tab key with
  | some y₀ =>
    rw [RandomOracle.answer_of_some _ tab key y₀ hlu, PMF.mem_support_pure_iff] at hx
    subst hx; exact ⟨htab key y₀ hlu, htab⟩
  | none =>
    rw [RandomOracle.answer_of_none _ tab key hlu, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨y₀, hy₀, rfl⟩
    have hyl := mem_support_dyadicSample_length outBits κ hy₀
    refine ⟨hyl, fun p y hp => ?_⟩
    dsimp only at hp
    by_cases hpk : p = key
    · subst hpk; simp only [Function.update_self, Option.some.injEq] at hp; exact hp ▸ hyl
    · rw [Function.update_of_ne hpk] at hp; exact htab p y hp

private theorem stepH1OtherFn_fits {F : DecodablePrimeOrderGroupFamily} {d' : F.Desc}
    {x : List Bool} {ho : OPRFROQuery F → Option (List Bool)}
    (hho : ∀ d'' x'' w, ho (.hashGroup d'' x'') = some w → w.length ≤ F.elemLenBound d'')
    {res : List Bool × (OPRFROQuery F → Option (List Bool))}
    (hres : res ∈ (stepH1OtherFn F d' x ho).support) :
    res.1.length ≤ F.elemLenBound d' ∧
      ∀ d'' x'' w, res.2 (.hashGroup d'' x'') = some w → w.length ≤ F.elemLenBound d'' := by
  classical
  simp only [stepH1OtherFn] at hres
  cases hlu : ho (.hashGroup d' x) with
  | some w₀ =>
    rw [RandomOracle.answer_of_some _ ho (.hashGroup d' x) w₀ hlu, PMF.mem_support_pure_iff] at hres
    subst hres; exact ⟨hho d' x w₀ hlu, hho⟩
  | none =>
    rw [RandomOracle.answer_of_none _ ho (.hashGroup d' x) hlu, PMF.mem_support_map_iff] at hres
    rcases hres with ⟨w₀, hw₀, rfl⟩
    rw [PMF.mem_support_map_iff] at hw₀
    rcases hw₀ with ⟨⟨u, w₁⟩, huw, rfl⟩
    simp only [sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at huw
    rcases huw with ⟨_, -, rfl, rfl⟩
    have hwl := F.length_encode_le_elemLenBound d' (u • F.generator d')
    refine ⟨hwl, fun d'' x'' w hw => ?_⟩
    dsimp only at hw
    by_cases hq : OPRFROQuery.hashGroup d'' x'' = OPRFROQuery.hashGroup d' x
    · cases hq; simp only [Function.update_self, Option.some.injEq] at hw; exact hw ▸ hwl
    · rw [Function.update_of_ne hq] at hw; exact hho d'' x'' w hw

private def OPRFROElemBound (F : DecodablePrimeOrderGroupFamily) (B : ℕ) :
    OPRFROQuery F → Prop
  | .hashGroup d' _ => F.elemLenBound d' ≤ B
  | .hashOut _ _ => True

private theorem unifiedROStep_replyFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool) (B : ℕ)
    (hB : F.elemLenBound d ≤ B) (roQ : OPRFROQuery F) (s : UnifiedState F d)
    (hs : UnifiedFits F outBits κ d B s) (hq : OPRFROElemBound F B roQ)
    {x : OPRFROValue × (UnifiedState F d × Bool)}
    (hx : x ∈ (unifiedROStep F outBits κ C d k isReal roQ s).support) :
    (match x.1 with | .groupElem w => w.length ≤ B | .digest y => (encNat y).length ≤ outBits κ) ∧
      UnifiedFits F outBits κ d B x.2.1 := by
  have hupd : ∀ (msg u : List Bool) (y : ℕ) (hyl : (encNat y).length ≤ outBits κ),
      ∀ p y', Function.update s.h2 (msg, u) (some y) p = some y' →
        (encNat y').length ≤ outBits κ := fun msg u y hyl p y' hp => by
    by_cases hpe : p = (msg, u)
    · subst hpe; simp only [Function.update_self, Option.some.injEq] at hp; exact hp ▸ hyl
    · rw [Function.update_of_ne hpe] at hp; exact hs.h2 p y' hp
  cases roQ with
  | hashGroup d' msg =>
    simp only [unifiedROStep] at hx
    split_ifs at hx
    · supp_cases hx with ⟨⟨t, h1'⟩, -, rfl⟩
      exact ⟨(F.length_encode_le_elemLenBound d _).trans hB,
        ⟨hs.resp, hs.ready, hs.h1Other, hs.h2, hs.table⟩⟩
    · supp_cases hx with ⟨⟨w, ho'⟩, hho', rfl⟩
      obtain ⟨hw, hho''⟩ := stepH1OtherFn_fits hs.h1Other hho'
      exact ⟨hw.trans hq, ⟨hs.resp, hs.ready, hho'', hs.h2, hs.table⟩⟩
  | hashOut msg u =>
    have htab_leaf : ∀ (key : Option (List Bool) × List Bool) (used' : ℕ)
        (h1' : List Bool → Option (ZMod (F.order d))ˣ) (flag : Bool),
        x ∈ ((stepTableFn outBits κ key s.table).map (fun p =>
          (OPRFROValue.digest p.1,
            ({ s with
              used := used', h1 := h1',
              h2 := Function.update s.h2 (msg, u) (some p.1), table := p.2 }, flag)))).support →
        (match x.1 with
          | .groupElem w => w.length ≤ B
          | .digest y => (encNat y).length ≤ outBits κ) ∧
          UnifiedFits F outBits κ d B x.2.1 := fun _ _ _ _ h => by
      supp_cases h with ⟨⟨y, tab'⟩, htab, rfl⟩
      obtain ⟨hy, htab'⟩ := stepTableFn_fits hs.table htab
      exact ⟨hy, ⟨hs.resp, hs.ready, hs.h1Other, hupd msg u y hy, htab'⟩⟩
    have hdy_leaf : ∀ (h1' : List Bool → Option (ZMod (F.order d))ˣ) (flag : Bool),
        x ∈ ((dyadicSample outBits κ).eval.map (fun y =>
          (OPRFROValue.digest y,
            ({ s with h1 := h1', h2 := Function.update s.h2 (msg, u) (some y) },
              flag)))).support →
        (match x.1 with
          | .groupElem w => w.length ≤ B
          | .digest y => (encNat y).length ≤ outBits κ) ∧
          UnifiedFits F outBits κ d B x.2.1 := fun _ _ h => by
      supp_cases h with ⟨y, hy, rfl⟩
      have hyl := mem_support_dyadicSample_length outBits κ hy
      exact ⟨hyl, ⟨hs.resp, hs.ready, hs.h1Other, hupd msg u y hyl, hs.table⟩⟩
    simp only [unifiedROStep] at hx
    cases hlu : s.h2 (msg, u) with
    | some y =>
      supp_cases hx [hlu]; exact ⟨hs.h2 (msg, u) y hlu, hs⟩
    | none =>
      simp only [hlu] at hx
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · rw [ite_eq_left h01] at hx
        split_ifs at hx
        · rw [PMF.mem_support_bind_iff] at hx
          rcases hx with ⟨⟨_, h1'⟩, -, hrest⟩
          exact htab_leaf _ s.used h1' false hrest
        · exact hdy_leaf s.h1 false hx
      · rw [ite_eq_right h01] at hx
        by_cases h0 : (0 : Fin 2) ∉ C
        · rw [ite_eq_left h0, PMF.mem_support_bind_iff] at hx
          rcases hx with ⟨⟨_, h1'⟩, -, hrest⟩
          split_ifs at hrest
          · exact htab_leaf _ (s.used + 1) h1' false hrest
          · exact htab_leaf _ s.used h1' true hrest
          · exact hdy_leaf h1' true hrest
          · exact hdy_leaf h1' false hrest
        · rw [ite_eq_right h0] at hx
          exact hdy_leaf s.h1 false hx

private theorem unifiedStep_replyFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool) (B : ℕ)
    (hB : F.elemLenBound d ≤ B)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (s : UnifiedState F d) (hs : UnifiedFits F outBits κ d B s)
    (hq : OPRFQueryElemBound F B q)
    {x : OPRFExecSpec F q × (UnifiedState F d × Bool)}
    (hx : x ∈ (unifiedStep F outBits κ C d k isReal q s).support) :
    OPRFReplyFits F d B (outBits κ) q x.1 ∧ UnifiedFits F outBits κ d B x.2.1 := by
  have hro_fwd : ∀ (roQ : OPRFROQuery F) (hq' : OPRFROElemBound F B roQ)
      {v : OPRFROValue} {s'' : UnifiedState F d} {b'' : Bool},
      (v, (s'', b'')) ∈ (unifiedROStep F outBits κ C d k isReal roQ s).support →
      (match v with | .groupElem w => w.length ≤ B | .digest y => (encNat y).length ≤ outBits κ) ∧
        UnifiedFits F outBits κ d B s'' := fun roQ hq' _ _ _ hv =>
    unifiedROStep_replyFits F outBits κ C d k isReal B hB roQ s hs hq' hv
  rcases q with ⟨i, inp⟩ | (_ | (nq | (⟨i, roQ⟩ | roQ)))
  · simp only [unifiedStep] at hx
    split_ifs at hx
    · supp_cases hx
      exact ⟨trivial, hs⟩
    · cases inp with
      | serverEval msg =>
        supp_cases hx with ⟨⟨_, h1'⟩, -, ⟨y, tab'⟩, htab, rfl⟩
        obtain ⟨hy, htab'⟩ := stepTableFn_fits hs.table htab
        exact ⟨hy, ⟨hs.resp, hs.ready, hs.h1Other, hs.h2, htab'⟩⟩
      | _ =>
        supp_cases hx
        first | exact ⟨rfl, hs⟩ | exact ⟨trivial, { hs with }⟩
    · cases inp with
      | eval msg =>
        cases hp : s.pending with
        | some _ =>
          supp_cases hx [hp]
          exact ⟨trivial, hs⟩
        | none =>
          supp_cases hx [hp] with ⟨⟨_, h1'⟩, -, rSim, -, rfl⟩
          exact ⟨trivial, ⟨hs.resp, fun _ h => by simp at h, hs.h1Other, hs.h2, hs.table⟩⟩
      | poll =>
        supp_cases hx
        exact ⟨by cases hr : s.ready with
          | none => simp [OPRFReplyFits]
          | some y => exact hs.ready y hr, hs⟩
      | _ =>
        supp_cases hx
        first | exact ⟨rfl, hs⟩ | exact ⟨trivial, { hs with }⟩
  · supp_cases hx [unifiedStep]
    exact ⟨trivial, hs⟩
  · cases nq with
    | readParams =>
      supp_cases hx [unifiedStep]
      exact ⟨rfl, hs⟩
    | readBlinded =>
      supp_cases hx [unifiedStep]
      exact ⟨by cases hp : s.pending with
        | none => simp [OPRFReplyFits]
        | some p => exact (F.length_encode_le_elemLenBound d _).trans hB, hs⟩
    | readResponse =>
      supp_cases hx [unifiedStep]
      exact ⟨by cases hr : s.resp with
        | none => simp [OPRFReplyFits]
        | some w => exact hs.resp w hr, hs⟩
    | deliverToServer a =>
      simp only [unifiedStep] at hx
      split_ifs at hx with hall
      · supp_cases hx
        have hisElem : F.isElem (d, a) = true := by
          simp only [allowDeliverToServer, Bool.and_eq_true] at hall
          exact hall.2
        refine ⟨trivial, ⟨fun w hw => ?_, hs.ready, hs.h1Other, hs.h2, hs.table⟩⟩
        simp only [Option.some.injEq] at hw
        subst hw
        exact (length_smul_le_elemLenBound_of_isElem F hisElem).trans hB
      · supp_cases hx
        exact ⟨trivial, hs⟩
    | deliverToClient b =>
      simp only [unifiedStep] at hx
      cases hp : s.pending with
      | none =>
        supp_cases hx [hp]
        exact ⟨trivial, hs⟩
      | some p =>
        simp only [hp] at hx
        split_ifs at hx
        · supp_cases hx with ⟨⟨y, tab'⟩, htab, rfl⟩
          obtain ⟨hy, htab'⟩ := stepTableFn_fits hs.table htab
          refine ⟨trivial, ⟨hs.resp, fun _ hy' => ?_, hs.h1Other, hs.h2, htab'⟩⟩
          simp only [Option.some.injEq] at hy'
          exact hy' ▸ hy
        · supp_cases hx with ⟨⟨y, tab'⟩, htab, rfl⟩
          obtain ⟨hy, htab'⟩ := stepTableFn_fits hs.table htab
          refine ⟨trivial, ⟨fun _ hw => by simp at hw, fun _ hy' => ?_, hs.h1Other, hs.h2, htab'⟩⟩
          simp only [Option.some.injEq] at hy'
          exact hy' ▸ hy
        · supp_cases hx
          exact ⟨trivial, hs⟩
  · simp only [unifiedStep] at hx
    split_ifs at hx
    · supp_cases hx with ⟨⟨v, s'', b''⟩, hv, rfl⟩
      have hro := hro_fwd roQ (by cases roQ <;> exact hq) hv
      cases v <;> exact hro
    · supp_cases hx
      exact ⟨trivial, hs⟩
  · supp_cases hx [unifiedStep] with ⟨⟨v, s'', b''⟩, hv, rfl⟩
    have hro := hro_fwd roQ (by cases roQ <;> exact hq) hv
    cases v <;> exact hro

/-- Every supported transition of `OracleComp.withBadFlag (unifiedStep ...)` preserves `UnifiedFits`
and produces replies satisfying `OPRFReplyFits`. -/
theorem withBadFlag_unifiedStep_replyFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool) (B : ℕ)
    (hB : F.elemLenBound d ≤ B)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (s : UnifiedState F d × Bool) (hs : UnifiedFits F outBits κ d B s.1)
    (hq : OPRFQueryElemBound F B q)
    {rep : OPRFExecSpec F q} {s' : UnifiedState F d} {b' : Bool}
    (hx : (rep, (s', b')) ∈
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k isReal) q s).support) :
    OPRFReplyFits F d B (outBits κ) q rep ∧ UnifiedFits F outBits κ d B s' := by
  simp only [OracleComp.withBadFlag, PMF.mem_support_map_iff] at hx
  rcases hx with ⟨y, hy, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
  rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
  exact unifiedStep_replyFits F outBits κ C d k isReal B hB q s.1 hs hq hy

/-- Every output and table entry on the support of `stepTableList` has binary length at most
`outBits κ`. -/
theorem mem_support_stepTableList_fits {outBits : ℕ → ℕ} {κ : ℕ} {x : List Bool}
    {tab : List (List Bool × ℕ)} (htab : ∀ x' y', (x', y') ∈ tab → (encNat y').length ≤ outBits κ)
    {p : ℕ × List (List Bool × ℕ)} (hp : p ∈ (stepTableList outBits κ x tab).eval.support) :
    (encNat p.1).length ≤ outBits κ ∧
      ∀ x' y', (x', y') ∈ p.2 → (encNat y').length ≤ outBits κ := by
  simp only [stepTableList] at hp
  cases hlu : tab.lookup x with
  | some y₀ =>
    simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
    subst hp; exact ⟨htab x y₀ (mem_of_lookup_eq_some hlu), htab⟩
  | none =>
    simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hp
    rcases hp with ⟨y₀, hy₀, rfl⟩
    have hyl := mem_support_dyadicSample_length outBits κ hy₀
    exact ⟨hyl, fun x' y' hm => (List.mem_cons.mp hm).elim (by rintro ⟨⟩; exact hyl) (htab x' y')⟩

/-- Every output and cache entry on the support of `stepH1OtherList` fits in `F.elemLenBound`. -/
theorem mem_support_stepH1OtherList_fits {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {d' : F.Desc} {x : List Bool} {ho : List ((List Bool × List Bool) × List Bool)}
    (hho : ∀ d'' x'' w'', ((F.encDesc d'', x''), w'') ∈ ho → w''.length ≤ F.elemLenBound d'')
    {p : List Bool × List ((List Bool × List Bool) × List Bool)}
    (hp : p ∈ (stepH1OtherList F κ d' x ho).eval.support) :
    p.1.length ≤ F.elemLenBound d' ∧
      ∀ d'' x'' w'', ((F.encDesc d'', x''), w'') ∈ p.2 → w''.length ≤ F.elemLenBound d'' := by
  simp only [stepH1OtherList] at hp
  cases hlu : ho.lookup (F.encDesc d', x) with
  | some w₀ =>
    simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
    subst hp; exact ⟨hho d' x w₀ (mem_of_lookup_eq_some hlu), hho⟩
  | none =>
    simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hp
    rcases hp with ⟨r, -, rfl⟩
    have hwl := F.length_smul_encode_le_elemLenBound d' r (F.generator d')
    refine ⟨hwl, fun d'' x'' w'' hm => (List.mem_cons.mp hm).elim ?_ (hho d'' x'' w'')⟩
    intro heq
    have hd : d'' = d' := F.encDesc.injective (congrArg (fun p => p.1.1) heq)
    subst hd
    have hw : w'' = F.smul (d'', r, F.encode d'' (F.generator d'')) := congrArg Prod.snd heq
    exact hw ▸ hwl

/-- Every output and table entry on the support of `stepTableList` has binary length at most
`outBits κ`, and the encoded table grows by at most `4 * x.length + 2 * outBits κ + 8` bits. -/
theorem mem_support_stepTableList_len {outBits : ℕ → ℕ} {κ : ℕ} {x : List Bool}
    {tab : List (List Bool × ℕ)} (htab : ∀ x' y', (x', y') ∈ tab → (encNat y').length ≤ outBits κ)
    {p : ℕ × List (List Bool × ℕ)} (hp : p ∈ (stepTableList outBits κ x tab).eval.support) :
    (encNat p.1).length ≤ outBits κ ∧
      (∀ x' y', (x', y') ∈ p.2 → (encNat y').length ≤ outBits κ) ∧
      (encList (encProd encBits encNat) p.2).length ≤
        (encList (encProd encBits encNat) tab).length + 4 * x.length + 2 * outBits κ + 8 := by
  obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits htab hp
  refine ⟨hy, htab', ?_⟩
  simp only [stepTableList] at hp
  cases hlu : tab.lookup x with
  | some y₀ =>
    supp_cases hp [hlu]; dsimp only; omega
  | none =>
    supp_cases hp [hlu] with ⟨y₀, hy₀, rfl⟩
    have hyl := mem_support_dyadicSample_length outBits κ hy₀
    enc_len

/-- Every step of `stepH1OtherList` grows the encoded off-group `H₁` cache by at most
`8 * (F.encDesc d').length + 4 * x.length + 2 * F.elemLenBound d' + 12` bits. -/
theorem mem_support_stepH1OtherList_len {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {d' : F.Desc} {x : List Bool} {ho : List ((List Bool × List Bool) × List Bool)}
    {p : List Bool × List ((List Bool × List Bool) × List Bool)}
    (hp : p ∈ (stepH1OtherList F κ d' x ho).eval.support) :
    (encList (encProd (encProd encBits encBits) encBits) p.2).length ≤
      (encList (encProd (encProd encBits encBits) encBits) ho).length +
        8 * (F.encDesc d').length + 4 * x.length + 2 * F.elemLenBound d' + 12 := by
  simp only [stepH1OtherList] at hp
  cases hlu : ho.lookup (F.encDesc d', x) with
  | some w₀ =>
    supp_cases hp [hlu]; dsimp only; omega
  | none =>
    supp_cases hp [hlu] with ⟨r₀, -, rfl⟩
    have hwl := F.length_smul_encode_le_elemLenBound d' r₀ (F.generator d')
    enc_len

/-- Party-channel constant of `oprfExecWire`. -/
@[expose] def oprfPartyCh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : (oprfExecWire F descDecoder).Channel :=
  .inl PUnit.unit

/-- Network-channel constant of `oprfExecWire`. -/
@[expose] def oprfNetCh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : (oprfExecWire F descDecoder).Channel :=
  .inr PUnit.unit

/-- Every channel of `oprfExecWire` is either `oprfPartyCh` or `oprfNetCh`. -/
theorem oprfExecWire_channel_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (ch : (oprfExecWire F descDecoder).Channel) :
    ch = oprfPartyCh F descDecoder ∨ ch = oprfNetCh F descDecoder := by
  rcases ch with u | v
  · left; cases u; rfl
  · right; cases v; rfl

/-- `oprfNetCh` and `oprfPartyCh` are distinct channels. -/
theorem oprfNetCh_ne_partyCh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    oprfNetCh F descDecoder ≠ oprfPartyCh F descDecoder :=
  Sum.inr_ne_inl

/-- The decoded query payload length never exceeds the sum of the party and network request payload
bounds on the raw request word. -/
theorem oprfExecPayloadLen_decodeQuery_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (ch : (oprfExecWire F descDecoder).Channel) (w : List Bool) :
    oprfExecPayloadLen F ((oprfExecWire F descDecoder).decodeQuery ch w) ≤
      oprfPartyReqPayloadLen F descDecoder w + oprfNetReqPayloadLen F descDecoder w := by
  rcases oprfExecWire_channel_eq F descDecoder ch with rfl | rfl
  · change oprfExecPayloadLen F (.inl ((oprfPartyPort F descDecoder).queryDecoder.decode w)) ≤ _
    dsimp only [oprfPartyReqPayloadLen]
    cases (oprfPartyPort F descDecoder).queryDecoder.decode w; rename_i _ x
    cases x <;> simp [oprfExecPayloadLen]
  · change oprfExecPayloadLen F (.inr ((oprfRealNetPort F descDecoder).queryDecoder.decode w)) ≤ _
    dsimp only [oprfNetReqPayloadLen]
    rcases (oprfRealNetPort F descDecoder).queryDecoder.decode w with
      _ | (_ | (⟨_, roQ⟩ | roQ))
    · simp [oprfExecPayloadLen]
    · simp [oprfExecPayloadLen]
    · cases roQ <;> simp [oprfExecPayloadLen]
    · cases roQ <;> simp [oprfExecPayloadLen]

/-- Encoding `oprfDummyReply` on any decoded `oprfExecWire` request is computable in polynomial
time. -/
theorem computableInPolyTime_oprfDummyReply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun x : F.Desc × ((oprfExecWire F descDecoder).Channel × List Bool) =>
        let I := oprfExecWire F descDecoder
        let q := I.decodeQuery x.2.1 x.2.2
        I.reply q (oprfDummyReply F x.1 q))
      (encProd F.encDesc (encProd (encFinite (oprfExecWire F descDecoder).Channel) encBits))
      encBits := by
  classical
  have h1 : ComputableInPolyTime
      (fun x : F.Desc × ((oprfExecWire F descDecoder).Channel × List Bool) =>
        if x.2.1 = oprfPartyCh F descDecoder then
          (oprfPartyPort F descDecoder).reply none
        else match (oprfRealNetPort F descDecoder).queryDecoder.decode x.2.2 with
          | .inl _ => (oprfRealNetPort F descDecoder).reply (.inl none)
          | .inr (.inl netQ) => match oprfNetQEquiv netQ with
            | .inl () => (oprfRealNetPort F descDecoder).reply (.inr (.inl (.params x.1)))
            | .inr (.inl ()) | .inr (.inr (.inr (.inl ()))) =>
                (oprfRealNetPort F descDecoder).reply (.inr (.inl (.msg none)))
            | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inr _))) =>
                (oprfRealNetPort F descDecoder).reply (.inr (.inl .ack))
          | .inr (.inr (.inl _)) =>
              (oprfRealNetPort F descDecoder).reply (.inr (.inr (.inl none)))
          | .inr (.inr (.inr roQ)) => match oprfROQueryEquiv F roQ with
            | .inl _ => (oprfRealNetPort F descDecoder).reply (.inr (.inr (.inr (.groupElem []))))
            | .inr _ => (oprfRealNetPort F descDecoder).reply (.inr (.inr (.inr (.digest 0)))))
      (encProd F.encDesc (encProd (encFinite (oprfExecWire F descDecoder).Channel) encBits))
      encBits := by
    realize_ppt [oprfRealNetPort, WordPort.sum, WordPort.party]
  exact h1.of_enc_eq fun ⟨d, ⟨ch, req⟩⟩ => by
    rcases oprfExecWire_channel_eq F descDecoder ch with rfl | rfl
    · dsimp only; rw [ite_eq_left rfl]; rfl
    · dsimp only; rw [ite_eq_right (oprfNetCh_ne_partyCh F descDecoder)]
      change encBits ((oprfRealNetPort F descDecoder).reply
        (oprfDummyReply F d (.inr ((oprfRealNetPort F descDecoder).queryDecoder.decode req)))) = _
      rcases (oprfRealNetPort F descDecoder).queryDecoder.decode req with
        _ | (nq | (_ | roQ))
      · rfl
      · cases nq <;> rfl
      · rfl
      · cases roQ <;> rfl

/-- Composition-form `@[fun_prop]` wrapper for `computableInPolyTime_oprfDummyReply`. -/
@[fun_prop] theorem computableInPolyTime_oprfDummyReply_comp (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {ch : α → (oprfExecWire F descDecoder).Channel} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hch : ComputableInPolyTime ch enc (encFinite (oprfExecWire F descDecoder).Channel))
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a =>
      (oprfExecWire F descDecoder).reply
        ((oprfExecWire F descDecoder).decodeQuery (ch a) (w a))
        (oprfDummyReply F (d a) ((oprfExecWire F descDecoder).decodeQuery (ch a) (w a))))
      enc encBits :=
  (computableInPolyTime_oprfDummyReply F descDecoder).comp (hd.prod (hch.prod hw))

/-! ### Shared word-handler and reduction PPT combinators for `OPRFExecSpec F` -/

/-- Lift a typed `OPRFExecSpec F` transition handler to an `oprfExecWire` word handler,
short-circuiting to `([], st)` whenever `guard a = false`. -/
@[expose] noncomputable def oprfExecWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {Op Caller State : Type}
    (guard : Caller → Bool)
    (step : Caller → (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      State → FunctionOracleComp Op (OPRFExecSpec F q × State))
    (a : Caller) (req : (oprfExecWire F descDecoder).Channel × List Bool) (st : State) :
    FunctionOracleComp Op (List Bool × State) :=
  if guard a then
    let I := oprfExecWire F descDecoder
    let q := I.decodeQuery req.1 req.2
    (fun p => (I.reply q p.1, p.2)) <$> step a q st
  else
    pure ([], st)

/-- Split an `IsOraclePPTOn` goal whose second input is an `OPRFROQuery F` into its `hashGroup`
and `hashOut` branches without restating the body. -/
theorem isOraclePPTOn_of_oprfROQuery_snd {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op α β : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × OPRFROQuery F → FunctionOracleComp Op β}
    (hHG : IsOraclePPTOn (encProd ea (encProd F.encDesc encBits)) eb
      fun p => f (p.1, .hashGroup p.2.1 p.2.2))
    (hHO : IsOraclePPTOn (encProd ea (encProd encBits encBits)) eb
      fun p => f (p.1, .hashOut p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd ea (oprfROPort F descDecoder).query) eb f :=
  IsOraclePPTOn.transport_snd (oprfROQueryEquiv F)
    (computableInPolyTime_oprfROQueryEquiv F descDecoder .id')
    (IsOraclePPTOn.of_sum_snd hHG hHO)

/-- Split an `IsOraclePPTOn` goal whose second input is an `OPRFInput` into its five constructor
branches without restating the body. -/
theorem isOraclePPTOn_of_oprfInput_snd {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op α β : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × OPRFInput → FunctionOracleComp Op β}
    (hParams : IsOraclePPTOn ea eb fun a => f (a, .params))
    (hServerEval : IsOraclePPTOn (encProd ea encBits) eb fun p => f (p.1, .serverEval p.2))
    (hAllow : IsOraclePPTOn ea eb fun a => f (a, .allow))
    (hEval : IsOraclePPTOn (encProd ea encBits) eb fun p => f (p.1, .eval p.2))
    (hPoll : IsOraclePPTOn ea eb fun a => f (a, .poll)) :
    IsOraclePPTOn (encProd ea (oprfInputPort F descDecoder).query) eb f := by
  let drop {g : α → FunctionOracleComp Op β} (h : IsOraclePPTOn ea eb g) :
      IsOraclePPTOn (encProd ea encUnit) eb fun p => g p.1 := h.preprocess (by fun_prop)
  exact IsOraclePPTOn.transport_snd oprfInputEquiv
    (computableInPolyTime_oprfInputEquiv F descDecoder .id')
    (IsOraclePPTOn.of_sum_snd (drop hParams)
      (IsOraclePPTOn.of_sum_snd hServerEval
        (IsOraclePPTOn.of_sum_snd (drop hAllow)
          (IsOraclePPTOn.of_sum_snd hEval (drop hPoll)))))

/-- Split an `IsOraclePPTOn` goal whose second input is an `OPRFNetQ` into its five constructor
branches without restating the body. -/
theorem isOraclePPTOn_of_oprfNetQ_snd {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op α β : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × OPRFNetQ → FunctionOracleComp Op β}
    (hReadParams : IsOraclePPTOn ea eb fun a => f (a, .readParams))
    (hReadBlinded : IsOraclePPTOn ea eb fun a => f (a, .readBlinded))
    (hDeliverToServer : IsOraclePPTOn (encProd ea encBits) eb
      fun p => f (p.1, .deliverToServer p.2))
    (hReadResponse : IsOraclePPTOn ea eb fun a => f (a, .readResponse))
    (hDeliverToClient : IsOraclePPTOn (encProd ea encBits) eb
      fun p => f (p.1, .deliverToClient p.2)) :
    IsOraclePPTOn (encProd ea (oprfOwnNetPort F descDecoder).query) eb f := by
  let drop {g : α → FunctionOracleComp Op β} (h : IsOraclePPTOn ea eb g) :
      IsOraclePPTOn (encProd ea encUnit) eb fun p => g p.1 := h.preprocess (by fun_prop)
  exact IsOraclePPTOn.transport_snd oprfNetQEquiv
    (computableInPolyTime_oprfNetQEquiv F descDecoder .id')
    (IsOraclePPTOn.of_sum_snd (drop hReadParams)
      (IsOraclePPTOn.of_sum_snd (drop hReadBlinded)
        (IsOraclePPTOn.of_sum_snd hDeliverToServer
          (IsOraclePPTOn.of_sum_snd (drop hReadResponse) hDeliverToClient))))

/-- Certify `oprfExecWordHandler` by certifying its party-`0`, party-`1`, routed-party, network,
routed-RO, and direct-RO branches directly on the typed transition function `step`. -/
theorem isOraclePPTOn_oprfExecWordHandler {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op Caller State : Type} [DecidableEq Op]
    {encCaller : Caller ↪ List Bool} {encState : State ↪ List Bool}
    {guard : Caller → Bool}
    {step : Caller → (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      State → FunctionOracleComp Op (OPRFExecSpec F q × State)}
    (hguard : ComputableInPolyTime guard encCaller encBool)
    (hParty0 : IsOraclePPTOn
      (encProd (encProd encCaller encState) (oprfInputPort F descDecoder).query)
      (encProd (encSilentOption (oprfInputPort F descDecoder).reply) encState)
      fun p => step p.1.1 (.inl (0, p.2)) p.1.2)
    (hParty1 : IsOraclePPTOn
      (encProd (encProd encCaller encState) (oprfInputPort F descDecoder).query)
      (encProd (encSilentOption (oprfInputPort F descDecoder).reply) encState)
      fun p => step p.1.1 (.inl (1, p.2)) p.1.2)
    (hNetParty : IsOraclePPTOn
      (encProd (encProd encCaller encState) (oprfPartyPort F descDecoder).query)
      (encProd (oprfRealNetPort F descDecoder).reply encState)
      fun p => step p.1.1 (.inr (.inl p.2)) p.1.2)
    (hNetOwn : IsOraclePPTOn
      (encProd (encProd encCaller encState) (oprfOwnNetPort F descDecoder).query)
      (encProd (oprfRealNetPort F descDecoder).reply encState)
      fun p => step p.1.1 (.inr (.inr (.inl p.2))) p.1.2)
    (hNetRoutedRO : IsOraclePPTOn
      (encProd (encProd encCaller encState) (WordPort.party (oprfROPort F descDecoder)).query)
      (encProd (oprfRealNetPort F descDecoder).reply encState)
      fun p => step p.1.1 (.inr (.inr (.inr (.inl p.2)))) p.1.2)
    (hNetRO : IsOraclePPTOn
      (encProd (encProd encCaller encState) (oprfROPort F descDecoder).query)
      (encProd (oprfRealNetPort F descDecoder).reply encState)
      fun p => step p.1.1 (.inr (.inr (.inr (.inr p.2)))) p.1.2) :
    IsOraclePPTOn
      (encHandlerCall encCaller (encFinite (oprfExecWire F descDecoder).Channel) encState)
      (encProd encBits encState)
      (fun ⟨a, req, st⟩ => oprfExecWordHandler F descDecoder guard step a req st) := by
  let EC := encHandlerCall encCaller (encFinite (oprfExecWire F descDecoder).Channel) encState
  let EP := encProd encCaller encState
  have : Finite Op := hParty0.finite_operations
  let partyStep (p : (Caller × State) × (Fin 2 × OPRFInput)) := step p.1.1 (.inl p.2) p.1.2
  have hParty : IsOraclePPTOn (encProd EP (oprfPartyPort F descDecoder).query)
      (encProd (oprfPartyPort F descDecoder).reply encState) partyStep := by
    have hCond : IsOraclePPTOn (encProd EP (oprfPartyPort F descDecoder).query)
        (encProd (oprfPartyPort F descDecoder).reply encState)
        fun p => if p.2.1 = 0 then step p.1.1 (.inl (0, p.2.2)) p.1.2
          else step p.1.1 (.inl (1, p.2.2)) p.1.2 := by
      realize_ppt [oprfPartyPort, WordPort.party]
    exact hCond.of_eq fun ⟨⟨_, _⟩, ⟨i, _⟩⟩ => by fin_cases i <;> rfl
  let netStep (p : (Caller × State) × RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) :=
    step p.1.1 (.inr p.2) p.1.2
  have hNet : IsOraclePPTOn (encProd EP (oprfRealNetPort F descDecoder).query)
      (encProd (oprfRealNetPort F descDecoder).reply encState) netStep :=
    IsOraclePPTOn.of_sum_snd hNetParty
      (IsOraclePPTOn.of_sum_snd hNetOwn (IsOraclePPTOn.of_sum_snd hNetRoutedRO hNetRO))
  have hPartyIn : ComputableInPolyTime
      (fun x : Caller × ((oprfExecWire F descDecoder).Channel × List Bool) × State =>
        ((x.1, x.2.2), (oprfPartyPort F descDecoder).queryDecoder.decode x.2.1.2))
      EC (encProd EP (oprfPartyPort F descDecoder).query) := by
    fun_prop [encHandlerCall]
  have hNetIn : ComputableInPolyTime
      (fun x : Caller × ((oprfExecWire F descDecoder).Channel × List Bool) × State =>
        ((x.1, x.2.2), (oprfRealNetPort F descDecoder).queryDecoder.decode x.2.1.2))
      EC (encProd EP (oprfRealNetPort F descDecoder).query) := by
    fun_prop [encHandlerCall]
  have hPartyWord := (hParty.preprocess hPartyIn).map
    (f := fun r => ((oprfPartyPort F descDecoder).reply r.1, r.2))
    (output := encProd encBits encState) (by fun_prop)
  have hNetWord := (hNet.preprocess hNetIn).map
    (f := fun r => ((oprfRealNetPort F descDecoder).reply r.1, r.2))
    (output := encProd encBits encState) (by fun_prop)
  have hMain : IsOraclePPTOn EC (encProd encBits encState) fun x =>
      if guard x.1 then
        if x.2.1.1 = oprfPartyCh F descDecoder then
          (fun r => ((oprfPartyPort F descDecoder).reply r.1, r.2)) <$>
            partyStep ((x.1, x.2.2), (oprfPartyPort F descDecoder).queryDecoder.decode x.2.1.2)
        else
          (fun r => ((oprfRealNetPort F descDecoder).reply r.1, r.2)) <$>
            netStep ((x.1, x.2.2), (oprfRealNetPort F descDecoder).queryDecoder.decode x.2.1.2)
      else pure ([], x.2.2) := by
    dsimp only [EC, encHandlerCall]
    realize_ppt
  refine hMain.of_eq fun ⟨a, ⟨ch, _⟩, _⟩ => ?_
  dsimp only [oprfExecWordHandler, partyStep, netStep]
  cases hg : guard a with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    rcases oprfExecWire_channel_eq F descDecoder ch with rfl | rfl
    · simp only [↓reduceIte]
      rfl
    · simp only [oprfNetCh_ne_partyCh, ↓reduceIte]
      rfl

open ProbOracleComp in
/-- Certify a guarded draw-and-interpret `OPRFExecSpec F` reduction directly from its typed step
handler certificate, per-call encoded-state growth bound, and `OPRFReplyFits` invariant. -/
theorem isOraclePPTOn_oprfGuardedDrawRun {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR Op Inp State Out : Type} [DecidableEq Op]
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler) (C : Finset (Fin 2))
    {encInp : Inp ↪ List Bool} {encState : State ↪ List Bool} {encOut : Out ↪ List Bool}
    {secParam : Inp → ℕ} {desc : Inp → F.Desc} {guard : Inp → Bool}
    {step : Inp → (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      State → FunctionOracleComp Op (OPRFExecSpec F q × State)}
    (init : State) {extract : State → Out} (fallback : Out)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (hdraw : IsPPTOn encUnary encBits draw)
    (hκ : ComputableInPolyTime secParam encInp encUnary)
    (hd : ComputableInPolyTime desc encInp F.encDesc)
    (hguard : ComputableInPolyTime guard encInp encBool)
    (hextract : ComputableInPolyTime extract encState encOut)
    (hHandler : IsOraclePPTOn
      (encHandlerCall encInp (encFinite (oprfExecWire F descDecoder).Channel) encState)
      (encProd encBits encState)
      (fun ⟨inp, req, st⟩ => oprfExecWordHandler F descDecoder guard step inp req st))
    (growthInv : Inp → ℕ → State → Prop)
    (hGrowthInit : ∀ inp, guard inp = true → growthInv inp 0 init)
    (coeff : ℕ) (baseGrowth : Inp → ℕ → ℕ)
    (hbaseGrowth : ComputableInPolyTime (fun p : Inp × ℕ => baseGrowth p.1 p.2)
      (encProd encInp encUnary) encUnary)
    (hStepPreserve : ∀ inp k Q q st, guard inp = true → k < Q → growthInv inp k st →
      ∀ {ExtState : Type} (oracle : Op × List Bool → StateT ExtState PMF (List Bool))
        (ext : ExtState) {rep : OPRFExecSpec F q} {st' : State} {ext' : ExtState},
        ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle (step inp q st) ext).support →
        growthInv inp (k + 1) st' ∧
          (encState st').length ≤
            (encState st).length + (coeff * oprfExecPayloadLen F q + baseGrowth inp Q))
    (replyInv : Inp → State → Prop)
    (hReplyInit : ∀ inp, guard inp = true → replyInv inp init)
    (hReplyFits : ∀ inp, guard inp = true →
      ∀ q st, replyInv inp st → OPRFQueryElemBound F (elemCap (secParam inp) (desc inp)) q →
        ∀ {ExtState : Type} (oracle : Op × List Bool → StateT ExtState PMF (List Bool))
          (ext : ExtState) {rep st' ext'},
          ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle (step inp q st) ext).support →
          OPRFReplyFits F (desc inp) (elemCap (secParam inp) (desc inp))
            (outBits (secParam inp)) q rep ∧ replyInv inp st')
    (helem : ∀ inp z, guard inp = true → z ∈ (draw (secParam inp)).eval.support →
      OPRFElemBoundedAt F (desc inp) (elemCap (secParam inp) (desc inp)) (outBits (secParam inp))
        (absorbAdversary C A Z (secParam inp) z)) :
    IsOraclePPTOn encInp encOut fun inp =>
      if guard inp then do
        let z ← ProbOracleComp.sample (draw (secParam inp))
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (step inp))
          (absorbAdversary C A Z (secParam inp) z)).run init
        return extract res.2
      else
        pure fallback := by
  let I := oprfExecWire F descDecoder
  let wh (a : Inp × List Bool) := oprfExecWordHandler F descDecoder guard step a.1
  let prepare (a : Inp × List Bool) : EnvParam :=
    ⟨secParam a.1, oprfReplyCap F outBits elemCap (secParam a.1) (desc a.1), a.2⟩
  have _ := computableInPolyTime_oprfReplyCap F outBits elemCap houtBits helemCap
  have hprepare : ComputableInPolyTime prepare (encProd encInp encBits) encEnvParam := by fun_prop
  obtain ⟨cD, dD, hbounds⟩ := hZ'.query_bounds
  obtain ⟨cP, dP, hcP⟩ := (polyBounded_oprfReqPayloadLen F descDecoder).exists_le
  let budget (a : Inp × List Bool) : ℕ := cD * ((encEnvParam (prepare a)).length + 1) ^ dD
  have _ := (ComputableInPolyTime.encoding_length encEnvParam).comp hprepare
  have hbudget : ComputableInPolyTime budget (encProd encInp encBits) encUnary := by fun_prop
  let growth (a : Inp × List Bool) := coeff * (cP * (budget a + 1) ^ dP) + baseGrowth a.1 (budget a)
  have hgrowth : ComputableInPolyTime growth (encProd encInp encBits) encUnary := by fun_prop
  let runLowered (a : Inp × List Bool) := (OracleComp.interpret (OracleComp.sumHandler
    (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) (wh a))
    ((absorbAdversary C A Z (secParam a.1) a.2).lowerWith I
      (oprfReplyCap F outBits elemCap (secParam a.1) (desc a.1)))).run init
  have hsub : IsOraclePPTOn (encProd encInp encBits) (encProd encBool encState) runLowered :=
    hZ'.run_interpret_preprocess_open_of_budget
      (operationEncoding := encFinite I.Channel) (stateEncoding := encState) hprepare
      (hHandler.preprocess (input := encHandlerCall (encProd encInp encBits) _ encState)
        (prepare := fun ⟨a, rest⟩ => (a.1, rest)) (by fun_prop [encHandlerCall]))
      (.const init) hbudget (fun a => (hbounds (prepare a)).1) (fun a => (hbounds (prepare a)).2)
      (fun a k st => guard a.1 = true → growthInv a.1 k st) (fun a hg => hGrowthInit a.1 hg)
      (by simpa only [encUnary_apply, List.length_replicate] using hgrowth.polyBounded_length)
      (fun a k req st hk hreq hinv result hres => by
        obtain ⟨_, oracle, ext, _, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        cases hg : guard a.1 with
        | false =>
          supp_cases hrun [wh, oprfExecWordHandler, hg, Bool.false_eq_true, ↓reduceIte,
            runWith_norm]
          exact ⟨fun h => absurd (hg ▸ h) Bool.false_ne_true, Nat.le_add_right _ _⟩
        | true =>
          supp_cases hrun [wh, oprfExecWordHandler, hg, ↓reduceIte, ProbOracleComp.runWith_map] with
            ⟨⟨⟨_, st''⟩, _⟩, hstep, heq⟩
          obtain ⟨hinv', hlen'⟩ := hStepPreserve a.1 k (budget a) (I.decodeQuery req.1 req.2)
            st hg hk (hinv hg) oracle ext hstep
          have hplen := (oprfExecPayloadLen_decodeQuery_le F descDecoder req.1 req.2).trans
            (hcP req.2)
          exact congrArg (fun p => p.1.2) heq ▸ ⟨fun _ => hinv', hlen'.trans (Nat.add_le_add_left
            (Nat.add_le_add_right (Nat.mul_le_mul_left coeff (hplen.trans (by gcongr))) _) _)⟩)
  have : Finite Op := hHandler.finite_operations
  have hLowered : IsOraclePPTOn encInp encOut fun inp => if guard inp then do
      let z ← ProbOracleComp.sample (draw (secParam inp))
      let res ← runLowered (inp, z)
      return extract res.2
    else pure fallback := by realize_ppt
  refine hLowered.congr fun inp _ oracle ext => ?_
  cases hg : guard inp with
  | false => rfl
  | true =>
    simp only [↓reduceIte, runLowered, runWith_bind, runWith_sample, runWith_pure, pmf_norm]
    exact PMF.bind_congr_on_support _ _ _ fun z hz => congrArg (PMF.bind · _)
      (runWith_run_interpret_lowerWith_eq_of_elemBounded descDecoder outBits elemCap (secParam inp)
        (desc inp) oracle (step inp) (wh (inp, z))
        (fun ch w st e => by simp only [wh, oprfExecWordHandler, hg, ↓reduceIte]) (replyInv inp)
        (fun q st hst hq e _ _ _ hx => hReplyFits inp hg q st hst hq oracle e hx)
        (helem inp z hg hz) init (hReplyInit inp hg) ext)

end Cslib.Crypto.Protocols.UC.OPRF

end
