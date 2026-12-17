/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Computability.Complexity.Classes.BQP
import CslibFrontier.Computability.Complexity.Classes.QMA.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded-error quantum polynomial time relative to a language oracle

A uniform family of quantum oracle circuits (`Cslib.Quantum.UniformOracleCircuitFamily`) has a
single fixed query width `a` and response width `b` on inputs of a given length, whereas a
language oracle `A : Set (List Bool)` contains bit words of arbitrary length. Following the
standard self-delimiting `10*` convention, a query register `q : Fin a → Bool` encodes a word `w`
of length `< a` as `w ++ true :: 0^{a - 1 - |w|}` (`Cslib.Quantum.encodeQueryWord`,
`Cslib.Quantum.decodeQueryWord`), while the all-zero register `0^a` decodes to `none` and always
receives `false` regardless of whether `[] ∈ A`. Under `Cslib.Quantum.languageOracleTable`, each
`.query` instruction coherently XORs the membership bit `decide (w ∈ A)` into response wire `0`
while leaving all other wires unchanged.

The relativized class `Cslib.Complexity.BQPWithOracle A enc` consists of the problems decided with
two-sided bounded error `(2 / 3, 1 / 3)` on `enc x` at security parameter `0` and zero quantum
input [Bennett, Bernstein, Brassard and Vazirani][BBBV1997],
[Bernstein and Vazirani][BernsteinVazirani1997], in the uniform circuit formulation of
[Arora and Barak][AroraBarak09], Chapter 10. Appending a final `NOT` gate on qubit `0` closes
the class under complement (`Cslib.Complexity.compl_mem_BQPWithOracle`), ordinary `BQP` embeds into
`BQPWithOracle A` for every oracle (`Cslib.Complexity.BQP_subset_BQPWithOracle`), and against the
empty oracle the query gates act as the identity so `BQPWithOracle ∅ enc = BQP enc`
(`Cslib.Complexity.BQPWithOracle_empty`). Because each family's generator is computable by a native
multi-tape Turing machine, there are countably many uniform oracle circuit families.

## Model and gate set

Bernstein–Vazirani [BernsteinVazirani1997] and Bennett–Bernstein–Brassard–Vazirani [BBBV1997]
formulate relativized `BQP` using oracle quantum Turing machines. Here `BQPWithOracle` quantifies
over polynomial-time uniform families of quantum oracle circuits
(`Cslib.Quantum.UniformOracleCircuitFamily`) over the fixed finite elementary gate set
`{H, NOT, CNOT, Toffoli, S, Λ(S), S⁻¹, Λ(S)⁻¹}` (`Cslib.Quantum.PhaseGateCode`), augmented with
`10*`-delimited coherent XOR bit-queries (`Cslib.Quantum.OracleGateCode.query`). As in
`Cslib.Complexity.BQP`, equivalence to arbitrary elementary gates and oracle quantum Turing machines
via Yao's simulation and Solovay–Kitaev gate approximation is cited rather than formalized here;
restricting to a finite gate set avoids uncountable amplitude pathologies
[Adleman, DeMarrais and Huang][AdlemanDeMarraisHuang1997].

## Main definitions

* `Cslib.Quantum.decodeQueryWord`, `Cslib.Quantum.encodeQueryWord`: `10*`-delimited variable-length
  word framing inside a fixed-width query register.
* `Cslib.Quantum.languageOracleBit`, `Cslib.Quantum.languageOracleTable`: coherent XOR query table
  induced by a language oracle `A : Set (List Bool)`.
* `Cslib.Quantum.UniformOracleCircuitFamily.languageRun`,
  `Cslib.Quantum.UniformOracleCircuitFamily.languageAcceptProb`: execution and acceptance
  probability on a classical input word against a language oracle.
* `Cslib.Complexity.BQPWithOracle`: bounded-error quantum polynomial time relative to `A`.

## Main results

* `Cslib.Quantum.computableInPolyTime_decodeQueryWord`,
  `Cslib.Quantum.computableInPolyTime_encodeQueryWord`: framing and unframing run in polynomial
  time.
* `Cslib.Complexity.compl_mem_BQPWithOracle`, `Cslib.Complexity.compl_mem_BQPWithOracle_iff`:
  closure under complement.
* `Cslib.Complexity.BQP_subset_BQPWithOracle`: `BQP` embeds into `BQP^A` for every oracle `A`.
* `Cslib.Complexity.BQPWithOracle_empty`: `BQP^∅ = BQP`.

## References

* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 10
* [L. Adleman, J. DeMarrais, M.-D. Huang, *Quantum computability*][AdlemanDeMarraisHuang1997]
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

/-! ### Variable-length word framing in a fixed-width query register -/

/-- One right-to-left step of stripping a `10*` delimiter: before the delimiter is seen (`none`),
`true` opens `some []` and `false` stays `none`; after the delimiter is seen (`some w`), every bit
is prepended. -/
@[expose] def decodeQueryStep (o : Option (List Bool)) (b : Bool) : Option (List Bool) :=
  o.elim (if b then some [] else none) fun w => some (b :: w)

/-- Decode a padded query register into a variable-length word by stripping its last `true`
delimiter and all trailing `false` bits (`w ++ true :: 0^k ↦ some w`, and `0^a ↦ none`). -/
@[expose] def decodeQueryWord : List Bool → Option (List Bool)
  | [] => none
  | b :: bs => decodeQueryStep (decodeQueryWord bs) b

/-- Frame a word `w` of length `< a` into `a` bits as `w ++ true :: 0^{a - 1 - |w|}`, returning
`0^a` (which decodes to `none`) if `a ≤ |w|`. -/
@[expose] def encodeQueryWord (a : ℕ) (w : List Bool) : List Bool :=
  if w.length < a then w ++ true :: List.replicate (a - 1 - w.length) false
  else List.replicate a false

@[simp] theorem decodeQueryWord_nil : decodeQueryWord [] = none := rfl

@[simp] theorem decodeQueryWord_cons (b : Bool) (bs : List Bool) :
    decodeQueryWord (b :: bs) = decodeQueryStep (decodeQueryWord bs) b := rfl

@[simp] theorem decodeQueryWord_replicate_false (k : ℕ) :
    decodeQueryWord (List.replicate k false) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decodeQueryStep, ih]

@[simp] theorem decodeQueryWord_append_true_replicate (w : List Bool) (k : ℕ) :
    decodeQueryWord (w ++ true :: List.replicate k false) = some w := by
  induction w with
  | nil => simp [decodeQueryStep]
  | cons b bs ih => simp [decodeQueryStep, ih]

theorem length_lt_of_decodeQueryWord_eq_some {q w : List Bool}
    (h : decodeQueryWord q = some w) : w.length < q.length := by
  induction q generalizing w with
  | nil => simp at h
  | cons b bs ih =>
    rw [decodeQueryWord_cons] at h
    cases hbs : decodeQueryWord bs with
    | none =>
      cases b <;> simp only [hbs, decodeQueryStep, Option.elim_none, ↓reduceIte,
        Bool.false_eq_true, reduceCtorEq, Option.some.injEq] at h
      subst h
      simp
    | some u =>
      simp only [hbs, decodeQueryStep, Option.elim_some, Option.some.injEq] at h
      subst h
      have hlt := ih hbs
      simp only [List.length_cons]
      omega

@[simp] theorem length_encodeQueryWord (a : ℕ) (w : List Bool) :
    (encodeQueryWord a w).length = a := by
  unfold encodeQueryWord
  (split_ifs with h <;> simp); omega

@[simp] theorem decodeQueryWord_encodeQueryWord {a : ℕ} {w : List Bool} (hw : w.length < a) :
    decodeQueryWord (encodeQueryWord a w) = some w := by
  rw [encodeQueryWord, ite_eq_left hw, decodeQueryWord_append_true_replicate]

theorem decodeQueryWord_encodeQueryWord_of_le {a : ℕ} {w : List Bool} (hw : a ≤ w.length) :
    decodeQueryWord (encodeQueryWord a w) = none := by
  rw [encodeQueryWord, ite_eq_right (not_lt.mpr hw), decodeQueryWord_replicate_false]

private theorem decodeQueryWord_eq_foldl_reverse (q : List Bool) :
    decodeQueryWord q = q.reverse.foldl decodeQueryStep none := by
  induction q with
  | nil => rfl
  | cons b bs ih =>
    rw [decodeQueryWord_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← ih]

private theorem computableInPolyTime_decodeQueryStep :
    ComputableInPolyTime (fun p : Option (List Bool) × Bool => decodeQueryStep p.1 p.2)
      (encProd (encOption encBits) encBool) (encOption encBits) := by
  polytime [decodeQueryStep]

private theorem length_encOption_decodeQueryStep (st : Option (List Bool)) (b : Bool) :
    (encOption encBits (decodeQueryStep st b)).length ≤ (encOption encBits st).length + 1 := by
  cases st <;> cases b <;> simp [decodeQueryStep]

/-- **Unframing a `10*`-delimited query register runs in polynomial time.** -/
@[fun_prop] theorem computableInPolyTime_decodeQueryWord {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → List Bool} (hq : ComputableInPolyTime q encIn encBits) :
    ComputableInPolyTime (fun c => decodeQueryWord (q c)) encIn (encOption encBits) := by
  simp only [decodeQueryWord_eq_foldl_reverse]
  exact ComputableInPolyTime.foldl_of_bounded_growth (encA := encBool) (encL := encBits)
    (encB := encOption encBits) (ComputableInPolyTime.bitsReverseWithInput hq) (.const none)
    computableInPolyTime_decodeQueryStep length_encOption_decodeQueryStep

/-- **Framing a word into a unary-width query register runs in polynomial time.** -/
@[fun_prop] theorem computableInPolyTime_encodeQueryWord {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → ℕ} {w : γ → List Bool}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun c => encodeQueryWord (a c) (w c)) encIn encBits := by
  polytime [encodeQueryWord]

/-! ### Coherent language-oracle table and execution -/

/-- The single-bit membership answer of `A` on the padded query register `q`, returning `false`
when `q` contains no `true` delimiter. -/
@[expose] noncomputable def languageOracleBit (A : Set (List Bool)) {a : ℕ}
    (q : Fin a → Bool) : Bool :=
  open Classical in
  (decodeQueryWord (List.ofFn q)).elim false fun w => decide (w ∈ A)

/-- The coherent `(a, b)`-bit function table induced by a language oracle `A : Set (List Bool)`:
the membership bit is XORed into response wire `0` (when `0 < b`), and higher response wires
receive `false`. -/
@[expose] noncomputable def languageOracleTable (A : Set (List Bool)) (a b : ℕ)
    (q : Fin a → Bool) (i : Fin b) : Bool :=
  decide (i.val = 0) && languageOracleBit A q

@[simp] theorem languageOracleBit_empty {a : ℕ} (q : Fin a → Bool) :
    languageOracleBit ∅ q = false := by
  unfold languageOracleBit
  cases decodeQueryWord (List.ofFn q) <;> simp

@[simp] theorem languageOracleTable_empty (a b : ℕ) :
    languageOracleTable ∅ a b = fun _ _ => false := by
  funext q i
  simp [languageOracleTable]

theorem languageOracleBit_eq_of_decodeQueryWord {A : Set (List Bool)} {a : ℕ} {q : Fin a → Bool}
    {w : List Bool} (h : decodeQueryWord (List.ofFn q) = some w) :
    languageOracleBit A q = (open Classical in decide (w ∈ A)) := by
  simp [languageOracleBit, h]

theorem languageOracleBit_eq_false_of_decodeQueryWord_eq_none {A : Set (List Bool)} {a : ℕ}
    {q : Fin a → Bool} (h : decodeQueryWord (List.ofFn q) = none) :
    languageOracleBit A q = false := by
  simp [languageOracleBit, h]

/-- Countability of uniform oracle circuit families via native Turing-machine descriptions. -/
instance : Countable UniformOracleCircuitFamily := by
  have hcnt : Countable {f : OracleInputSize → OracleCircuitDescription //
      IsComputable f encOracleInputSize encOracleCircuitDescription} :=
    Set.countable_coe_iff.mp
      (countable_setOf_isComputable encOracleInputSize encOracleCircuitDescription)
  refine Function.Injective.countable (f := fun F : UniformOracleCircuitFamily =>
    (⟨fun s => F.description s.securityParameter s.classicalInputLength,
      let ⟨_, _, _, _, h⟩ := F.computableInPolyTime_description
      ComputableInTimeAndSpace.isComputable h⟩ :
      {f : OracleInputSize → OracleCircuitDescription //
        IsComputable f encOracleInputSize encOracleCircuitDescription})) ?_
  intro F₁ F₂ h
  have hfun := congrArg Subtype.val h
  have hdesc : F₁.description = F₂.description :=
    funext fun n => funext fun ℓ => congrFun hfun ⟨n, ℓ⟩
  cases F₁
  cases F₂
  simpa only [UniformOracleCircuitFamily.mk.injEq] using hdesc

namespace UniformOracleCircuitFamily

/-- Width of `(F.description 0 ℓ)` is always positive because the framed security parameter `0`
occupies at least one qubit (`2 * 0 + 1 ≤ width`). -/
theorem width_zero_pos (F : UniformOracleCircuitFamily) (ℓ : ℕ) :
    0 < (F.description 0 ℓ).width := by
  have h := (F.wellFormed 0 ℓ).input_le
  change 2 * 0 + 1 + ℓ + (F.description 0 ℓ).quantumInputWidth ≤ (F.description 0 ℓ).width at h
  omega

/-- The final quantum state of `F` at security parameter `0` on classical input word `x` with zero
quantum input, querying the language oracle `A`. -/
noncomputable def languageRun (F : UniformOracleCircuitFamily) (A : Set (List Bool))
    (x : List Bool) : Qubits (F.description 0 x.length).width :=
  F.run 0 x
    (languageOracleTable A (F.description 0 x.length).queryWidth
      (F.description 0 x.length).responseWidth)
    (ket fun _ => false)

theorem languageRun_eq (F : UniformOracleCircuitFamily) (A : Set (List Bool)) (x : List Bool) :
    F.languageRun A x =
      Circuit.eval
        (OracleCircuit.toCircuit (F.description 0 x.length).width
          (languageOracleTable A (F.description 0 x.length).queryWidth
            (F.description 0 x.length).responseWidth)
          (F.description 0 x.length).instructions)
        (ket (inputState (F.description 0 x.length).width (false :: x))) := by
  rw [languageRun, F.run_ket]
  have hinp : encProd encUnary encBits (0, x) ++
      List.ofFn (fun _ : Fin (F.description 0 x.length).quantumInputWidth => false) =
      (false :: x) ++ List.replicate (F.description 0 x.length).quantumInputWidth false := by
    simp [encProd_apply, encUnary_apply, encBits_apply, delimit]
  have hstate :
      inputState (F.description 0 x.length).width
        ((false :: x) ++ List.replicate (F.description 0 x.length).quantumInputWidth false) =
      inputState (F.description 0 x.length).width (false :: x) := by
    funext i
    simp only [inputState, List.getD_eq_getElem?_getD]
    by_cases hi : (i : ℕ) < (false :: x).length
    · rw [List.getElem?_append_left hi]
    · rw [List.getElem?_eq_none (not_lt.mp hi)]
      by_cases hi' :
          (i : ℕ) < ((false :: x) ++
            List.replicate (F.description 0 x.length).quantumInputWidth false).length
      · rw [List.getElem?_append_right (not_lt.mp hi), List.getElem?_replicate]
        split_ifs <;> rfl
      · rw [List.getElem?_eq_none (not_lt.mp hi')]
  rw [hinp, hstate]

@[simp] theorem norm_languageRun (F : UniformOracleCircuitFamily) (A : Set (List Bool))
    (x : List Bool) : ‖F.languageRun A x‖ = 1 := by
  rw [languageRun, LinearIsometry.norm_map, norm_ket]

/-- Acceptance probability of `F` on classical input word `x` relative to the language oracle `A`:
qubit `0` is measured in state `1` at the end of `F.languageRun A x`. -/
noncomputable def languageAcceptProb (F : UniformOracleCircuitFamily) (A : Set (List Bool))
    (x : List Bool) : ℝ :=
  measureProb (F.languageRun A x) (accepting (F.description 0 x.length).width)

theorem languageAcceptProb_eq (F : UniformOracleCircuitFamily) (A : Set (List Bool))
    (x : List Bool) :
    F.languageAcceptProb A x =
      measureProb (F.languageRun A x) (accepting (F.description 0 x.length).width) := by
  rfl

theorem languageAcceptProb_nonneg (F : UniformOracleCircuitFamily) (A : Set (List Bool))
    (x : List Bool) : 0 ≤ F.languageAcceptProb A x :=
  measureProb_nonneg _ _

theorem languageAcceptProb_le_one (F : UniformOracleCircuitFamily) (A : Set (List Bool))
    (x : List Bool) : F.languageAcceptProb A x ≤ 1 := by
  have h := measureProb_le_measureProb_univ (F.languageRun A x)
    (accepting (F.description 0 x.length).width)
  rwa [measureProb_univ, F.norm_languageRun A x, one_pow] at h

/-- Append a `NOT` gate on qubit `0` to every circuit in an oracle circuit family. -/
def appendNot (F : UniformOracleCircuitFamily) : UniformOracleCircuitFamily where
  description n ℓ :=
    { width := (F.description n ℓ).width
      queryWidth := (F.description n ℓ).queryWidth
      responseWidth := (F.description n ℓ).responseWidth
      quantumInputWidth := (F.description n ℓ).quantumInputWidth
      outputWidth := (F.description n ℓ).outputWidth
      instructions := (F.description n ℓ).instructions ++ [.gate ⟨false, ⟨false, 0, []⟩⟩] }
  computableInPolyTime_description := by
    open scoped OracleInputSize OracleCircuitDescription in
    have hd := F.computableInPolyTime_description
    have hnot : ComputableInPolyTime
        (fun _ : OracleInputSize => [OracleGateCode.gate ⟨false, ⟨false, 0, []⟩⟩])
        encOracleInputSize (encList encOracleGateCode) :=
      .const _
    fun_prop
  wellFormed n ℓ := by
    have hwf := F.wellFormed n ℓ
    have hpos : 0 < (F.description n ℓ).width := by
      have := hwf.input_le
      omega
    refine ⟨hwf.input_le, hwf.query_le, hwf.output_le, fun g hg => ?_⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hwf.instructions g hg
    · rw [List.mem_singleton.mp hg]
      simp [OracleGateCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed, hpos]

private theorem description_appendNot (F : UniformOracleCircuitFamily) (n ℓ : ℕ) :
    F.appendNot.description n ℓ =
      { width := (F.description n ℓ).width
        queryWidth := (F.description n ℓ).queryWidth
        responseWidth := (F.description n ℓ).responseWidth
        quantumInputWidth := (F.description n ℓ).quantumInputWidth
        outputWidth := (F.description n ℓ).outputWidth
        instructions := (F.description n ℓ).instructions ++ [.gate ⟨false, ⟨false, 0, []⟩⟩] } :=
  rfl

private theorem measureProb_eval_not {m : ℕ} (hm : 0 < m) (ψ : Qubits m) (hψ : ‖ψ‖ = 1) :
    measureProb ((Circuit.ofCodes m [⟨false, 0, []⟩]).eval ψ) (accepting m) =
      1 - measureProb ψ (accepting m) := by
  have hnot : IsClassical m [⟨false, 0, []⟩] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [GateCode.WellFormed, hm]⟩
  rw [Circuit.measureProb_eval_ofCodes hnot]
  have hcompl := measureProb_compl ψ (accepting m)
  rw [hψ, one_pow] at hcompl
  rw [← hcompl, measureProb, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    mem_accepting hm, classicalRun_cons, classicalRun_nil]
  rw [← readBit_fin (classicalStep ⟨false, 0, []⟩ y) ⟨0, hm⟩, readBit_classicalStep]
  simp [hm, readBit_of_lt]

/-- **A final `NOT` gate on qubit `0` complements the acceptance probability.** -/
@[simp] theorem languageAcceptProb_appendNot (F : UniformOracleCircuitFamily)
    (A : Set (List Bool)) (x : List Bool) :
    F.appendNot.languageAcceptProb A x = 1 - F.languageAcceptProb A x := by
  have hto : OracleCircuit.toCircuit (F.description 0 x.length).width
      (languageOracleTable A (F.description 0 x.length).queryWidth
        (F.description 0 x.length).responseWidth)
      [.gate ⟨false, ⟨false, 0, []⟩⟩] =
      Circuit.ofCodes (F.description 0 x.length).width [⟨false, 0, []⟩] :=
    OracleCircuit.toCircuit_map_gateCode _ [⟨false, 0, []⟩]
  rw [languageAcceptProb, languageAcceptProb, F.appendNot.languageRun_eq, F.languageRun_eq,
    description_appendNot, OracleCircuit.toCircuit_append, Circuit.eval_append, hto,
    ← F.languageRun_eq,
    measureProb_eval_not (F.width_zero_pos x.length) _ (F.norm_languageRun A x)]

private theorem ofBQP_computableInPolyTime_description (F : UniformCircuitFamily) :
    ComputableInPolyTime
      (fun s : OracleInputSize =>
        ({ width := 2 * s.securityParameter + 1 + F.width s.classicalInputLength
           queryWidth := 0
           responseWidth := 0
           quantumInputWidth := 0
           outputWidth := 1
           instructions :=
             ((F.gates s.classicalInputLength).map (GateCode.shift (2 * s.securityParameter + 1)) ++
               GateCode.swapCodes (2 * s.securityParameter + 1)).map fun g => .gate ⟨false, g⟩ } :
          OracleCircuitDescription))
      encOracleInputSize encOracleCircuitDescription := by
  open scoped OracleInputSize OracleCircuitDescription in
  have hw := F.computableInPolyTime_width
  have hg := F.computableInPolyTime_gates
  have hshift : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (F.gates s.classicalInputLength).map (GateCode.shift (2 * s.securityParameter + 1)))
      encOracleInputSize (encList encGateCode) := by
    unfold GateCode.shift GateCode.relabel
    fun_prop
  have hswap : ComputableInPolyTime
      (fun s : OracleInputSize => GateCode.swapCodes (2 * s.securityParameter + 1))
      encOracleInputSize (encList encGateCode) := by
    unfold GateCode.swapCodes GateCode.swapWireCodes
    fun_prop
  fun_prop

private theorem ofBQP_wellFormed (F : UniformCircuitFamily) (n ℓ : ℕ) :
    ({ width := 2 * n + 1 + F.width ℓ
       queryWidth := 0
       responseWidth := 0
       quantumInputWidth := 0
       outputWidth := 1
       instructions :=
         ((F.gates ℓ).map (GateCode.shift (2 * n + 1)) ++
           GateCode.swapCodes (2 * n + 1)).map fun g => .gate ⟨false, g⟩ } :
      OracleCircuitDescription).WellFormed ⟨n, ℓ⟩ := by
  have hle := F.le_width ℓ
  have hpos := F.width_pos ℓ
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun inst hinst => ?_⟩
  dsimp only at hinst ⊢
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hinst
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact (F.wellFormed ℓ g₀ hg₀).shift (by omega)
  · exact (GateCode.isClassical_swapCodes (by omega) (by omega) g hg).2

/-- Embed an ordinary `UniformCircuitFamily` into `UniformOracleCircuitFamily` by running its
gates on the shifted input block `2 * n + 1 .. 2 * n + F.width ℓ` and swapping the output wire
into qubit `0`. -/
@[expose] def ofBQP (F : UniformCircuitFamily) : UniformOracleCircuitFamily where
  description n ℓ :=
    { width := 2 * n + 1 + F.width ℓ
      queryWidth := 0
      responseWidth := 0
      quantumInputWidth := 0
      outputWidth := 1
      instructions :=
        ((F.gates ℓ).map (GateCode.shift (2 * n + 1)) ++
          GateCode.swapCodes (2 * n + 1)).map fun g => .gate ⟨false, g⟩ }
  computableInPolyTime_description := by exact ofBQP_computableInPolyTime_description F
  wellFormed n ℓ := by exact ofBQP_wellFormed F n ℓ

@[simp] theorem languageAcceptProb_ofBQP (F : UniformCircuitFamily) (A : Set (List Bool))
    (x : List Bool) : (ofBQP F).languageAcceptProb A x = F.acceptProb x := by
  set w := F.width x.length
  have hw : 0 < w := F.width_pos x.length
  have h1w : 1 + w ≤ 1 + w := le_rfl
  rw [languageAcceptProb, languageRun_eq]
  change measureProb
    ((OracleCircuit.toCircuit (1 + w) (languageOracleTable A 0 0)
        (((F.gates x.length).map (GateCode.shift 1) ++ GateCode.swapCodes 1).map
          fun g => .gate ⟨false, g⟩)).eval
      (ket (inputState (1 + w) (false :: x))))
    (accepting (1 + w)) = F.acceptProb x
  rw [OracleCircuit.toCircuit_map_gateCode]
  have hempty : (F.gates x.length).map (GateCode.shift 1) ++ GateCode.swapCodes 1 =
      [] ++ ((F.gates x.length).map (GateCode.shift 1) ++ GateCode.swapCodes 1) := rfl
  rw [hempty, measureProb_prep_shift_swap (fun _ h => by simp at h) (F.wellFormed x.length)
    Nat.one_pos hw h1w]
  have hblk : classicalRun [] (inputState (1 + w) (false :: x)) ∘ blockEmb 1 h1w =
      inputState w x := by
    funext i
    simp [inputState, blockEmb_apply_val]
  rw [hblk]
  rfl

end UniformOracleCircuitFamily

/-! ### Reducing empty-oracle families to ordinary phase-gate families -/

/-- Right-shift the first `ℓ` qubits into positions `1 .. ℓ`, moving wire `ℓ` (initially `0`) into
wire `0`. -/
def shiftInputRightCodes (ℓ : ℕ) : List GateCode :=
  (List.range ℓ).reverse.flatMap fun i => swapWireCodes i (i + 1)

private theorem shiftInputRightCodes_zero : shiftInputRightCodes 0 = [] := rfl

private theorem shiftInputRightCodes_succ (k : ℕ) :
    shiftInputRightCodes (k + 1) = swapWireCodes k (k + 1) ++ shiftInputRightCodes k := by
  simp [shiftInputRightCodes, List.range_succ]

/-- `shiftInputRightCodes ℓ` is a well-formed classical circuit on any `W ≥ ℓ + 1` qubits. -/
theorem isClassical_shiftInputRightCodes {ℓ W : ℕ} (hW : ℓ + 1 ≤ W) :
    IsClassical W (shiftInputRightCodes ℓ) := by
  induction ℓ with
  | zero => intro _ h; simp [shiftInputRightCodes_zero] at h
  | succ k ih =>
    rw [shiftInputRightCodes_succ]
    exact IsClassical.append.mpr
      ⟨isClassical_swapWireCodes (by omega) (by omega) (by omega), ih (by omega)⟩

private theorem readBit_classicalRun_shiftInputRightCodes {ℓ W : ℕ} (hW : ℓ + 1 ≤ W)
    (X : Fin W → Bool) (hzero : readBit X ℓ = false) :
    readBit (classicalRun (shiftInputRightCodes ℓ) X) 0 = false ∧
      (∀ j < ℓ, readBit (classicalRun (shiftInputRightCodes ℓ) X) (j + 1) = readBit X j) ∧
      (∀ q > ℓ, readBit (classicalRun (shiftInputRightCodes ℓ) X) q = readBit X q) := by
  induction ℓ generalizing X with
  | zero =>
    rw [shiftInputRightCodes_zero, classicalRun_nil]
    exact ⟨hzero, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ k ih =>
    rw [shiftInputRightCodes_succ, classicalRun_append]
    set Y := classicalRun (swapWireCodes k (k + 1)) X
    have hYk : readBit Y k = false := by
      rw [readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega) X, hzero]
    have hYk1 : readBit Y (k + 1) = readBit X k :=
      readBit_classicalRun_swapWireCodes_right (by omega) (by omega) (by omega) X
    have hYne (q : ℕ) (hqk : q ≠ k) (hqk1 : q ≠ k + 1) : readBit Y q = readBit X q :=
      readBit_classicalRun_swapWireCodes_of_ne hqk hqk1 X
    obtain ⟨h0, hlt, hgt⟩ := ih (by omega) Y hYk
    refine ⟨h0, fun j hj => ?_, fun q hq => (hgt q (by omega)).trans (hYne q (by omega) (by omega))⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
    · exact (hlt j hjk).trans (hYne j (by omega) (by omega))
    · exact (hgt (j + 1) (by omega)).trans hYk1

/-- Running `shiftInputRightCodes x.length` on `inputState W x` shifts `x` right by one qubit,
producing `inputState W (false :: x)`. -/
theorem classicalRun_shiftInputRightCodes_inputState {W : ℕ} (x : List Bool)
    (hW : x.length + 1 ≤ W) :
    classicalRun (shiftInputRightCodes x.length) (inputState W x) =
      inputState W (false :: x) := by
  have hzero : readBit (inputState W x) x.length = false :=
    readBit_inputState_of_le le_rfl
  obtain ⟨h0, hlt, hgt⟩ := readBit_classicalRun_shiftInputRightCodes hW (inputState W x) hzero
  refine funext_readBit fun q => ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [h0, readBit_inputState hW 0]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    by_cases hj : j < x.length
    · rw [hlt j hj, readBit_inputState (by omega) j, readBit_inputState hW (j + 1)]
      rfl
    · rw [hgt (j + 1) (by omega), readBit_inputState_of_le (by omega),
        readBit_inputState_of_le (by simp; omega)]

/-- `shiftInputRightCodes` is computable in polynomial time from `ℓ` in unary. -/
@[fun_prop] theorem computableInPolyTime_shiftInputRightCodes :
    ComputableInPolyTime shiftInputRightCodes encUnary (encList encGateCode) := by
  unfold shiftInputRightCodes swapWireCodes
  fun_prop

/-- Drop `.query` instructions, keeping elementary phase-gate codes. -/
private def dropOracleQueries (codes : OracleCircuit) : List PhaseGateCode :=
  codes.flatMap fun g => match g with
    | .gate c => [c]
    | .query => []

private theorem eval_toCircuit_false (a b m : ℕ) (codes : OracleCircuit) (ψ : Qubits m) :
    Circuit.eval (OracleCircuit.toCircuit m (fun (_ : Fin a → Bool) (_ : Fin b) => false)
      codes) ψ =
      Circuit.eval (Circuit.ofPhaseCodes m (dropOracleQueries codes)) ψ := by
  induction codes generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | gate c =>
      simp only [OracleCircuit.toCircuit, dropOracleQueries, List.flatMap_cons,
        List.singleton_append, Circuit.ofPhaseCodes, List.filterMap_cons,
        OracleGateCode.toPlacedGate?]
      cases hc : PhaseGateCode.toPlacedGate? m c with
      | none =>
        dsimp only
        exact ih ψ
      | some pg =>
        dsimp only
        rw [Circuit.eval_cons, Circuit.eval_cons]
        exact ih (pg.eval ψ)
    | query =>
      simp only [OracleCircuit.toCircuit, List.filterMap_cons, OracleGateCode.toPlacedGate?,
        dropOracleQueries, List.flatMap_cons, List.nil_append]
      split_ifs with h
      · simp only [Circuit.eval_cons]
        have hid : (xorQuery (fun (_ : Fin a → Bool) (_ : Fin b) => false)
            (Fin.castLEEmb h)).eval ψ = ψ := by
          have hy_eq : ∀ y : Fin b → Bool, (y + fun _ => false) = y := fun y => by
            funext i
            simp [Pi.add_apply, Bool.add_eq_xor]
          ext z
          obtain ⟨⟨q, y, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb h)).symm.surjective z
          rw [xorQuery_eval_apply, hy_eq]
        rw [hid, ← OracleCircuit.toCircuit]
        exact ih ψ
      · exact ih ψ

private theorem UniformOracleCircuitFamily.toPhaseFamilyEmpty_computableInPolyTime_width
    (F : UniformOracleCircuitFamily) :
    ComputableInPolyTime (fun ℓ : ℕ => (F.description 0 ℓ).width) encUnary encUnary := by
  open scoped OracleInputSize OracleCircuitDescription in
  have _ : ComputableInPolyTime (fun ℓ : ℕ => F.description 0 ℓ)
      encUnary encOracleCircuitDescription :=
    F.computableInPolyTime_description.comp (g := fun ℓ => OracleInputSize.mk 0 ℓ) (by polytime)
  polytime

private theorem UniformOracleCircuitFamily.toPhaseFamilyEmpty_computableInPolyTime_gates
    (F : UniformOracleCircuitFamily) :
    ComputableInPolyTime
      (fun ℓ : ℕ => (shiftInputRightCodes ℓ).map (⟨false, ·⟩) ++
        dropOracleQueries (F.description 0 ℓ).instructions)
      encUnary (encList encPhaseGateCode) := by
  open scoped OracleInputSize OracleCircuitDescription in
  have _ : ComputableInPolyTime (fun ℓ : ℕ => F.description 0 ℓ)
      encUnary encOracleCircuitDescription :=
    F.computableInPolyTime_description.comp (g := fun ℓ => OracleInputSize.mk 0 ℓ) (by polytime)
  have _ := computableInPolyTime_shiftInputRightCodes
  have hopt : ComputableInPolyTime
      (fun g : OracleGateCode => match g with | .gate c => some c | .query => none)
      encOracleGateCode (encOption encPhaseGateCode) :=
    ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
  have _ : ComputableInPolyTime
      (fun g : OracleGateCode => match g with | .gate c => [c] | .query => [])
      encOracleGateCode (encList encPhaseGateCode) :=
    (by polytime : ComputableInPolyTime
      (fun g : OracleGateCode =>
        (match g with | .gate c => some c | .query => none).elim
          ([] : List PhaseGateCode) (fun c => [c]))
      encOracleGateCode (encList encPhaseGateCode)).of_enc_eq fun g => by cases g <;> rfl
  polytime [dropOracleQueries]

private theorem UniformOracleCircuitFamily.toPhaseFamilyEmpty_le_width
    (F : UniformOracleCircuitFamily) (ℓ : ℕ) : ℓ ≤ (F.description 0 ℓ).width := by
  have h := (F.wellFormed 0 ℓ).input_le
  change 2 * 0 + 1 + ℓ + (F.description 0 ℓ).quantumInputWidth ≤ (F.description 0 ℓ).width at h
  omega

private theorem UniformOracleCircuitFamily.toPhaseFamilyEmpty_wellFormed
    (F : UniformOracleCircuitFamily) (ℓ : ℕ) (c : PhaseGateCode)
    (hc : c ∈ (shiftInputRightCodes ℓ).map (⟨false, ·⟩) ++
      dropOracleQueries (F.description 0 ℓ).instructions) :
    PhaseGateCode.WellFormed (F.description 0 ℓ).width c := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    have hle : ℓ + 1 ≤ (F.description 0 ℓ).width := by
      have h := (F.wellFormed 0 ℓ).input_le
      change 2 * 0 + 1 + ℓ + (F.description 0 ℓ).quantumInputWidth ≤
        (F.description 0 ℓ).width at h
      omega
    exact (isClassical_shiftInputRightCodes hle g hg).2
  · obtain ⟨inst, hinst, hmem⟩ := List.mem_flatMap.mp hc
    cases inst with
    | gate c' =>
      rw [List.mem_singleton.mp hmem]
      exact (F.wellFormed 0 ℓ).instructions (.gate c') hinst
    | query => simp at hmem

/-- Convert a `UniformOracleCircuitFamily` run against the empty oracle into an ordinary
`UniformPhaseCircuitFamily`. -/
private def UniformOracleCircuitFamily.toPhaseFamilyEmpty
    (F : UniformOracleCircuitFamily) : UniformPhaseCircuitFamily where
  width ℓ := (F.description 0 ℓ).width
  gates ℓ := (shiftInputRightCodes ℓ).map (⟨false, ·⟩) ++
    dropOracleQueries (F.description 0 ℓ).instructions
  computableInPolyTime_width := F.toPhaseFamilyEmpty_computableInPolyTime_width
  computableInPolyTime_gates := F.toPhaseFamilyEmpty_computableInPolyTime_gates
  le_width := F.toPhaseFamilyEmpty_le_width
  width_pos ℓ := F.width_zero_pos ℓ
  wellFormed := F.toPhaseFamilyEmpty_wellFormed

private theorem UniformOracleCircuitFamily.acceptProb_realify_toPhaseFamilyEmpty
    (F : UniformOracleCircuitFamily) (x : List Bool) :
    F.toPhaseFamilyEmpty.realify.acceptProb x = F.languageAcceptProb ∅ x := by
  set D := F.description 0 x.length
  have hle : x.length + 1 ≤ D.width := by
    have h := (F.wellFormed 0 x.length).input_le
    change 2 * 0 + 1 + x.length + D.quantumInputWidth ≤ D.width at h
    omega
  have hwidth : F.toPhaseFamilyEmpty.width x.length = D.width := rfl
  have hgates : F.toPhaseFamilyEmpty.gates x.length =
      (shiftInputRightCodes x.length).map (fun g => ⟨false, g⟩) ++
        dropOracleQueries D.instructions := rfl
  rw [UniformCircuitFamily.acceptProb, UniformPhaseCircuitFamily.realify,
    PhaseGateCode.acceptProb_toRealCodes (F.toPhaseFamilyEmpty.wellFormed x.length)
      (F.toPhaseFamilyEmpty.width_pos x.length) (F.toPhaseFamilyEmpty.le_width x.length),
    PhaseGateCode.acceptProb_eq_onesProb, PhaseGateCode.onesProb_eq, Circuit.run, ← accepting,
    hwidth, hgates]
  rw [Circuit.ofPhaseCodes, List.filterMap_append, ← Circuit.ofPhaseCodes, ← Circuit.ofPhaseCodes,
    Circuit.ofPhaseCodes_map, Circuit.eval_append,
    Circuit.eval_ofCodes_ket (isClassical_shiftInputRightCodes hle),
    classicalRun_shiftInputRightCodes_inputState x hle,
    ← eval_toCircuit_false D.queryWidth D.responseWidth D.width D.instructions]
  rw [UniformOracleCircuitFamily.languageAcceptProb, F.languageRun_eq, languageOracleTable_empty]

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)} {L : Set α}

/-- **Bounded-error quantum polynomial time relative to a language oracle**
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997],
[Bernstein and Vazirani][BernsteinVazirani1997]: `L ∈ BQPWithOracle A enc` when a polynomial-time
uniform family of quantum oracle circuits (`Cslib.Quantum.UniformOracleCircuitFamily`) accepts
`enc x` with probability at least `2 / 3` for `x ∈ L` and at most `1 / 3` for `x ∉ L` under
coherent XOR bit-queries to `A`. -/
def BQPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ F : UniformOracleCircuitFamily, ∀ x,
    (x ∈ L → 2 / 3 ≤ F.languageAcceptProb A (enc x)) ∧
      (x ∉ L → F.languageAcceptProb A (enc x) ≤ 1 / 3)}

theorem mem_BQPWithOracle :
    L ∈ BQPWithOracle A enc ↔ ∃ F : UniformOracleCircuitFamily, ∀ x,
      (x ∈ L → 2 / 3 ≤ F.languageAcceptProb A (enc x)) ∧
        (x ∉ L → F.languageAcceptProb A (enc x) ≤ 1 / 3) :=
  Iff.rfl

/-- **`BQPWithOracle` is closed under complement**: appending a final `NOT` gate on qubit `0`
replaces each acceptance probability `p` by `1 - p`. -/
theorem compl_mem_BQPWithOracle (hL : L ∈ BQPWithOracle A enc) :
    Lᶜ ∈ BQPWithOracle A enc := by
  obtain ⟨F, hF⟩ := hL
  refine ⟨F.appendNot, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h := (hF x).2 hx
    rw [F.languageAcceptProb_appendNot]
    linarith
  · have h := (hF x).1 (Set.notMem_compl_iff.mp hx)
    rw [F.languageAcceptProb_appendNot]
    linarith

@[simp] theorem compl_mem_BQPWithOracle_iff :
    Lᶜ ∈ BQPWithOracle A enc ↔ L ∈ BQPWithOracle A enc :=
  ⟨fun h => compl_compl L ▸ compl_mem_BQPWithOracle h, compl_mem_BQPWithOracle⟩

/-- **`BQP ⊆ BQP^A`**: an ordinary uniform quantum circuit family runs without querying `A`. -/
theorem BQP_subset_BQPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BQP enc ⊆ BQPWithOracle A enc := by
  rintro L ⟨F, hF⟩
  refine ⟨UniformOracleCircuitFamily.ofBQP F, fun x => ?_⟩
  simpa only [UniformOracleCircuitFamily.languageAcceptProb_ofBQP] using hF x

/-- **`BQP^∅ = BQP`**: against the empty oracle every query instruction is the identity, so a
uniform oracle circuit family collapses to an ordinary uniform quantum circuit family. -/
@[simp] theorem BQPWithOracle_empty (enc : α ↪ List Bool) :
    BQPWithOracle ∅ enc = BQP enc := by
  refine Set.Subset.antisymm ?_ (BQP_subset_BQPWithOracle ∅ enc)
  rintro L ⟨F, hF⟩
  refine ⟨F.toPhaseFamilyEmpty.realify, fun x => ?_⟩
  simpa only [UniformOracleCircuitFamily.acceptProb_realify_toPhaseFamilyEmpty] using hF x

end Cslib.Complexity
