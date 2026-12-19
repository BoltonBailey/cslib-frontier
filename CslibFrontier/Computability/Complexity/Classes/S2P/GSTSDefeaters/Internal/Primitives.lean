/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Pinning
public import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.SAT.Relation

import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Shared Internal Primitives for GSTS Deterministic and Randomized Defeaters

Provides shared internal building blocks used across `GSTSDefeaters.Deterministic`,
`GSTSDefeaters.Internal.Concentration`, and `GSTSDefeaters.Randomized`:

* Quadratic length bounds (`pinBound`, `pinBoundPoly`), triple-length/error predicates
  (`TripleLenIn`, `TripleErr`), and formula padding (`padToLen`).
* Generic prefix bit-walks (`bitWalkPrefix`), padded witness certificates (`pinPadCert`), and
  direct self-reduction triple assembly (`directRefuteTriple`) shared by the deterministic and
  Stage-2 randomized self-reduction walks.
* Witness pair codecs (`encodePairWit`, `decodePairWit`), witness checking (`witCheckBody`,
  `witCheck`), and refutation-triple extraction (`extractTripleBody`, `extractTriple`).
* Finite short-input lookup tables for `SAT` (`exists_polyTime_sat_table_lt`).
-/

public section

namespace Cslib.Complexity.GSTSDefeaters.Internal

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Length bounds, triple predicates, and `pinCNF` evaluation -/

/-- Quadratic upper bound `L + L * (8 * L + 11)` on `(encCNF (pinCNF ψ α)).length`. -/
@[expose] def pinBound (L : ℕ) : ℕ := L + L * (8 * L + 11)

/-- Monotonicity of `pinBound`. -/
theorem pinBound_mono {a b : ℕ} (h : a ≤ b) : pinBound a ≤ pinBound b := by
  unfold pinBound
  nlinarith

/-- Lower bound `L ≤ pinBound L`. -/
theorem le_pinBound (L : ℕ) : L ≤ pinBound L := by
  unfold pinBound
  omega

/-- Polynomial-time computability of `pinBound` on unary inputs. -/
@[scoped fun_prop]
theorem computableInPolyTime_pinBound : ComputableInPolyTime pinBound encUnary encUnary := by
  polytime [pinBound]

/-- Polynomial representation of `pinBound`. -/
@[expose] noncomputable def pinBoundPoly : Polynomial ℕ :=
  Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X

/-- Evaluation identity linking `pinBound` and `pinBoundPoly`. -/
theorem pinBound_eq_eval (L : ℕ) : pinBound L = pinBoundPoly.eval L := by
  simp only [pinBound, pinBoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The number of distinct variables of `ψ` is bounded by `(encCNF ψ).length`. -/
theorem length_distinctVars_le_encCNF (ψ : CNF ℕ) :
    ψ.distinctVars.length ≤ (encCNF ψ).length :=
  CNF.length_distinctVars ψ ▸ ψ.numVars_le_length_vars.trans (SAT.length_vars_le ψ)

/-- Two-sided length bounds for `pinCNF φ β` given bounds on `(encCNF φ).length`. -/
theorem pinCNF_lengths_in {φ : CNF ℕ} {m B : ℕ}
    (hm : m ≤ (encCNF φ).length) (hB : (encCNF φ).length ≤ B) (β : List Bool) :
    m ≤ (encCNF (pinCNF φ β)).length ∧ (encCNF (pinCNF φ β)).length ≤ pinBound B :=
  let ⟨a, b⟩ := length_encCNF_pinCNF_bounds φ β
  ⟨hm.trans a, b.trans (pinBound_mono hB)⟩

/-- All three components of `t` have encoded lengths in `[lo, hi]`. -/
@[expose] def TripleLenIn {τ : Type} (enc : τ ↪ List Bool) (lo hi : ℕ)
    (t : τ × (τ × τ)) : Prop :=
  let (a, b, c) := t
  lo ≤ (enc a).length ∧ (enc a).length ≤ hi ∧
  lo ≤ (enc b).length ∧ (enc b).length ≤ hi ∧
  lo ≤ (enc c).length ∧ (enc c).length ≤ hi

/-- A diagonal triple `(x, x, x)` satisfies `TripleLenIn` whenever `x` does. -/
theorem TripleLenIn.diag {τ : Type} {enc : τ ↪ List Bool} {lo hi : ℕ} {x : τ}
    (hlo : lo ≤ (enc x).length) (hhi : (enc x).length ≤ hi) :
    TripleLenIn enc lo hi (x, x, x) :=
  ⟨hlo, hhi, hlo, hhi, hlo, hhi⟩

private theorem TripleLenIn.pinTriple {φ : CNF ℕ} {lo B : ℕ}
    (hlo : lo ≤ (encCNF φ).length) (hhi : (encCNF φ).length ≤ B) (α β γ : List Bool) :
    TripleLenIn encCNF lo (pinBound B) (pinCNF φ α, pinCNF φ β, pinCNF φ γ) :=
  let h := pinCNF_lengths_in hlo hhi
  ⟨(h α).1, (h α).2, (h β).1, (h β).2, (h γ).1, (h γ).2⟩

/-- Widens the interval bounds of `TripleLenIn`. -/
theorem TripleLenIn.mono {τ : Type} {enc : τ ↪ List Bool} {lo lo' hi hi' : ℕ}
    {t : τ × (τ × τ)} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : TripleLenIn enc lo hi t) :
    TripleLenIn enc lo' hi' t :=
  ⟨hlo.trans h.1, h.2.1.trans hhi, hlo.trans h.2.2.1, h.2.2.2.1.trans hhi,
    hlo.trans h.2.2.2.2.1, h.2.2.2.2.2.trans hhi⟩

open scoped Classical in
/-- At least one entry of `t` is misclassified by `D` relative to `L`. -/
@[expose] def TripleErr {τ : Type} (L : Set τ) (D : τ → Bool) (t : τ × (τ × τ)) : Prop :=
  let (a, b, c) := t
  D a ≠ decide (a ∈ L) ∨ D b ≠ decide (b ∈ L) ∨ D c ≠ decide (c ∈ L)

open scoped Classical in
/-- If `P₀` accepts `pinCNF φ α` while `Pf` and `Pt` reject its two child pinnings, at least one
of the three evaluations disagrees with `SAT`. -/
theorem pinCNF_branch_defeats {P₀ Pf Pt : CNF ℕ → Bool} {φ : CNF ℕ} {α : List Bool}
    (h0 : P₀ (pinCNF φ α) = true) (hf : Pf (pinCNF φ (α ++ [false])) = false)
    (ht : Pt (pinCNF φ (α ++ [true])) = false) :
    P₀ (pinCNF φ α) ≠ decide (pinCNF φ α ∈ SAT) ∨
    Pf (pinCNF φ (α ++ [false])) ≠ decide (pinCNF φ (α ++ [false]) ∈ SAT) ∨
    Pt (pinCNF φ (α ++ [true])) ≠ decide (pinCNF φ (α ++ [true]) ∈ SAT) := by
  by_cases hsat : pinCNF φ α ∈ SAT
  · rcases (pinCNF_mem_SAT_iff_or φ α).1 hsat with hsf | hst
    · exact Or.inr (Or.inl (by simp [hf, hsf]))
    · exact Or.inr (Or.inr (by simp [ht, hst]))
  · exact Or.inl (by simp [h0, hsat])

/-- Pinning the empty prefix leaves `ψ` unchanged. -/
@[simp]
theorem pinCNF_nil (ψ : CNF ℕ) : pinCNF ψ [] = ψ := by simp [pinCNF]

/-- Assignment reading the bit at each variable's index in `ψ.distinctVars`. -/
@[expose] def pinAssign (ψ : CNF ℕ) (α : List Bool) (v : ℕ) : Bool :=
  α.getD (ψ.distinctVars.idxOf v) false

/-- Evaluating a formula under its `pinAssign` prefix assignment. -/
@[expose] def pinEval (p : CNF ℕ × List Bool) : Bool := p.1.eval (pinAssign p.1 p.2)

/-- Once `α` covers all distinct variables of `ψ`, `pinCNF ψ α` is satisfiable iff `pinEval` is. -/
theorem pinCNF_mem_SAT_iff_pinEval {ψ : CNF ℕ} {α : List Bool}
    (hα : ψ.distinctVars.length ≤ α.length) :
    pinCNF ψ α ∈ SAT ↔ pinEval (ψ, α) = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [pinCNF, show (List.zip ψ.distinctVars α).map (fun l => [l]) =
      SAT.units (List.zip ψ.distinctVars α) from rfl, SAT.eval_units_append] at hσ
    have hcongr : ∀ v ∈ ψ.vars, σ v = pinAssign ψ α v := fun v hv => by
      have hi : ψ.distinctVars.idxOf v < ψ.distinctVars.length :=
        List.idxOf_lt_length_iff.2 (CNF.mem_distinctVars.2 hv)
      have hiα : ψ.distinctVars.idxOf v < α.length := lt_of_lt_of_le hi hα
      have hmin : ψ.distinctVars.idxOf v < (List.zip ψ.distinctVars α).length := by
        rw [List.length_zip]
        exact lt_min hi hiα
      have heq := hσ.1 _ (by simpa only [List.getElem_zip] using List.getElem_mem hmin)
      rw [List.getElem_idxOf hi] at heq
      rw [heq, pinAssign, List.getD_eq_getElem _ _ hiα]
    rw [pinEval, ← CNF.eval_congr hcongr]
    exact hσ.2
  · intro hev
    refine ⟨pinAssign ψ α, (SAT.eval_units_append _ (List.zip ψ.distinctVars α) ψ).2
      ⟨fun l hl => ?_, hev⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have hj' : j < min ψ.distinctVars.length α.length := by simpa only [List.length_zip] using hj
    simp only [List.getElem_zip, pinAssign]
    rw [(CNF.nodup_distinctVars ψ).idxOf_getElem j (lt_of_lt_of_le hj' (Nat.min_le_left _ _)),
      List.getD_eq_getElem _ _ (lt_of_lt_of_le hj' (Nat.min_le_right _ _))]

/-- Polynomial-time computability of `pinCNF`. -/
@[scoped fun_prop]
theorem computableInPolyTime_pinCNF {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {α : γ → List Bool}
    (hφ : ComputableInPolyTime φ encIn encCNF) (hα : ComputableInPolyTime α encIn encBits) :
    ComputableInPolyTime (fun x => pinCNF (φ x) (α x)) encIn encCNF := by
  have _ : ComputableInPolyTime (fun x => List.zip (φ x).distinctVars (α x))
      encIn (encList (encProd encNat encBool)) :=
    (ComputableInPolyTime.zip encNat encBool).comp
      ((Cslib.Complexity.SAT.computableInPolyTime_distinctVars.comp hφ).prod
        (ComputableInPolyTime.bitsToList.comp hα))
  polytime [pinCNF]

@[local fun_prop]
private theorem computableInPolyTime_pinAssign {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {α : γ → List Bool} {v : γ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) (hα : ComputableInPolyTime α encIn encBits)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => pinAssign (φ x) (α x) (v x)) encIn encBool := by
  have _ := Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  polytime [pinAssign]

@[local fun_prop]
private theorem computableInPolyTime_pinEval :
    ComputableInPolyTime pinEval (encProd encCNF encBits) encBool :=
  CNF.computableInPolyTime_eval (encV := encNat) (ComputableInPolyTime.fst encCNF encBits)
    (by polytime)

/-- Builds a padded `SAT` witness certificate for `φ₀` from `pinAssign φ β`. -/
@[expose] def pinPadCert (φ₀ φ : CNF ℕ) (β : List Bool) : List Bool :=
  Cslib.Complexity.SAT.padCertificate φ₀ (φ₀.vars.map (pinAssign φ β))

/-- Polynomial-time computability of `pinPadCert`. -/
@[scoped fun_prop]
theorem computableInPolyTime_pinPadCert {γ : Type} {encIn : γ ↪ List Bool}
    {φ₀ φ : γ → CNF ℕ} {β : γ → List Bool}
    (hφ₀ : ComputableInPolyTime φ₀ encIn encCNF) (hφ : ComputableInPolyTime φ encIn encCNF)
    (hβ : ComputableInPolyTime β encIn encBits) :
    ComputableInPolyTime (fun x => pinPadCert (φ₀ x) (φ x) (β x)) encIn encBits := by
  have _ := hφ.comp (ComputableInPolyTime.fst encIn encNat)
  have _ := hβ.comp (ComputableInPolyTime.fst encIn encNat)
  exact Cslib.Complexity.SAT.computableInPolyTime_padCertificate hφ₀
    (ComputableInPolyTime.mapToBitsWithInput
      (Cslib.Complexity.SAT.computableInPolyTime_vars.comp hφ₀) (by polytime))

/-- Direct self-reduction refutation triple from root acceptance `d0`, optional rejecting branch
`branch`, and full walk `β`. Returns `none` iff the walk yields a satisfying assignment. -/
@[expose] def directRefuteTriple (φ : CNF ℕ) (β : List Bool) (d0 : Bool)
    (branch : Option ℕ) : Option (CNF ℕ × (CNF ℕ × CNF ℕ)) :=
  if !d0 then some (φ, φ, φ)
  else match branch with
    | some i =>
      let α := β.take i
      some (pinCNF φ α, pinCNF φ (α ++ [false]), pinCNF φ (α ++ [true]))
    | none => if !pinEval (φ, β) then some (pinCNF φ β, pinCNF φ β, pinCNF φ β) else none

/-- Length bounds for any triple returned by `directRefuteTriple`. -/
theorem directRefuteTriple_lengths {φ : CNF ℕ} {β : List Bool} {d0 : Bool} {branch : Option ℕ}
    {t : CNF ℕ × (CNF ℕ × CNF ℕ)} {m B : ℕ}
    (hdir : directRefuteTriple φ β d0 branch = some t)
    (hm : m ≤ (encCNF φ).length) (hB : (encCNF φ).length ≤ B) :
    TripleLenIn encCNF m (pinBound B) t := by
  dsimp only [directRefuteTriple] at hdir
  split_ifs at hdir
  · cases hdir
    exact TripleLenIn.diag hm (hB.trans (le_pinBound B))
  · cases branch <;> cases hdir <;> exact TripleLenIn.pinTriple hm hB _ _ _
  · cases branch <;> cases hdir
    exact TripleLenIn.pinTriple hm hB _ _ _

/-- Whenever `directRefuteTriple` returns `none`, the leaf assignment satisfies `φ`. -/
theorem directRefuteTriple_none {φ : CNF ℕ} {β : List Bool} {d0 : Bool} {branch : Option ℕ}
    (hdir : directRefuteTriple φ β d0 branch = none) : pinEval (φ, β) = true := by
  dsimp only [directRefuteTriple] at hdir
  cases branch
  · split_ifs at hdir with _ hev
    simpa using hev
  · split_ifs at hdir

/-- Polynomial-time computability of `directRefuteTriple`. -/
@[scoped fun_prop]
theorem computableInPolyTime_directRefuteTriple {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {β : γ → List Bool} {d0 : γ → Bool} {branch : γ → Option ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) (hβ : ComputableInPolyTime β encIn encBits)
    (hd0 : ComputableInPolyTime d0 encIn encBool)
    (hbr : ComputableInPolyTime branch encIn (encOption encUnary)) :
    ComputableInPolyTime (fun x => directRefuteTriple (φ x) (β x) (d0 x) (branch x)) encIn
      (encOption (encProd encCNF (encProd encCNF encCNF))) := by
  let encT := encProd encCNF (encProd encCNF encCNF)
  have _ := hφ.comp (ComputableInPolyTime.fst encIn encUnary)
  have _ := hβ.comp (ComputableInPolyTime.fst encIn encUnary)
  refine ((by polytime : ComputableInPolyTime (fun x => !d0 x) encIn encBool).ite
    (by polytime : ComputableInPolyTime (fun x => some (φ x, φ x, φ x)) encIn (encOption encT))
    (hbr.optionElimWithInput (body := fun x i =>
      some (pinCNF (φ x) ((β x).take i), pinCNF (φ x) ((β x).take i ++ [false]),
        pinCNF (φ x) ((β x).take i ++ [true])))
      (by polytime : ComputableInPolyTime (fun x => if !pinEval (φ x, β x) then
        some (pinCNF (φ x) (β x), pinCNF (φ x) (β x), pinCNF (φ x) (β x)) else none)
        encIn (encOption encT)) (by polytime))).of_enc_eq fun x => ?_
  dsimp only [directRefuteTriple]
  cases branch x <;> rfl

/-! ### Padding a formula to encoded length at least `m` -/

/-- Pads `φ` with a tautological clause of size proportional to `m`. -/
@[expose] def padToLen (m : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  Cslib.Complexity.SAT.pad φ (List.replicate m false)

/-- Exact encoded-length formula for `padToLen m φ`. -/
theorem length_encCNF_padToLen_eq (m : ℕ) (φ : CNF ℕ) :
    (encCNF (padToLen m φ)).length = 24 * m + 55 + (encCNF φ).length := by
  have hbits :
      (ofBits (List.replicate m false ++ [true])).bits = List.replicate m false ++ [true] := by
    rw [bits_ofBits, List.rdropWhile_concat_neg _ _ _ (by decide)]
  have hnat : (encNat (ofBits (List.replicate m false ++ [true]))).length = m + 1 := by
    simp [encNat_apply, hbits]
  rw [padToLen, Cslib.Complexity.SAT.pad, Cslib.Complexity.SAT.padClause]
  simp only [encCNF, length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, length_encProd, encBool_apply, hnat]
  ring

/-- Lower bound `m ≤ (encCNF (padToLen m φ)).length`. -/
theorem le_length_encCNF_padToLen (m : ℕ) (φ : CNF ℕ) : m ≤ (encCNF (padToLen m φ)).length := by
  rw [length_encCNF_padToLen_eq]
  omega

/-- Padding preserves formula evaluation on every assignment. -/
theorem eval_padToLen (σ : ℕ → Bool) (m : ℕ) (φ : CNF ℕ) :
    (padToLen m φ).eval σ = φ.eval σ :=
  Cslib.Complexity.SAT.eval_pad σ φ (List.replicate m false)

/-- Padding preserves satisfiability. -/
@[simp]
theorem padToLen_mem_SAT_iff (m : ℕ) (φ : CNF ℕ) : padToLen m φ ∈ SAT ↔ φ ∈ SAT :=
  Cslib.Complexity.SAT.satisfiable_pad φ (List.replicate m false)

/-- Polynomial-time computability of `padToLen`. -/
@[scoped fun_prop]
theorem computableInPolyTime_padToLen {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {φ : γ → CNF ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => padToLen (m x) (φ x)) encIn encCNF := by
  have _ := Cslib.Complexity.SAT.computableInPolyTime_pad
  polytime [padToLen]

/-! ### Generic sequential bit-walk prefix -/

/-- Generic `k`-step bit-walk appending `stepBit α i` at step `i = 0, …, k - 1`. -/
@[expose] def bitWalkPrefix (stepBit : List Bool → ℕ → Bool) (k : ℕ) : List Bool :=
  (List.range k).foldl (fun α i => α ++ [stepBit α i]) []

/-- Zero-step bit-walk is empty. -/
@[simp]
theorem bitWalkPrefix_zero (stepBit : List Bool → ℕ → Bool) : bitWalkPrefix stepBit 0 = [] := rfl

/-- One-step recurrence for `bitWalkPrefix`. -/
@[simp]
theorem bitWalkPrefix_succ (stepBit : List Bool → ℕ → Bool) (k : ℕ) :
    bitWalkPrefix stepBit (k + 1) =
      bitWalkPrefix stepBit k ++ [stepBit (bitWalkPrefix stepBit k) k] := by
  simp only [bitWalkPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Length of a `k`-step bit-walk is `k`. -/
@[simp]
theorem length_bitWalkPrefix (stepBit : List Bool → ℕ → Bool) (k : ℕ) :
    (bitWalkPrefix stepBit k).length = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Prefix truncation of `bitWalkPrefix`. -/
theorem take_bitWalkPrefix (stepBit : List Bool → ℕ → Bool) {i k : ℕ} (hik : i ≤ k) :
    (bitWalkPrefix stepBit k).take i = bitWalkPrefix stepBit i := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · rw [List.take_of_length_le (le_of_eq (length_bitWalkPrefix stepBit (k + 1)))]
    · rw [bitWalkPrefix_succ, List.take_append_of_le_length (by
        rw [length_bitWalkPrefix]
        omega)]
      exact ih (by omega)

/-- Stepwise congruence for `bitWalkPrefix`. -/
theorem bitWalkPrefix_congr {f g : List Bool → ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, ∀ α, f α j = g α j) : bitWalkPrefix f k = bitWalkPrefix g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitWalkPrefix_succ, bitWalkPrefix_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- Polynomial-time computability of a parameterized `bitWalkPrefix`. -/
theorem computableInPolyTime_bitWalkPrefix {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {len : γ → ℕ} {stepBit : π → List Bool → ℕ → Bool}
    (hpar : ComputableInPolyTime par encIn encP) (hlen : ComputableInPolyTime len encIn encUnary)
    (hstep : ComputableInPolyTime (fun q : (π × List Bool) × ℕ => stepBit q.1.1 q.1.2 q.2)
      (encProd (encProd encP encBits) encUnary) encBool) :
    ComputableInPolyTime (fun x => bitWalkPrefix (stepBit (par x)) (len x)) encIn encBits := by
  have _ := hstep
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary) (encB := encBits) (encP := encP)
    (par := par) (list := fun x => List.range (len x)) (init := fun _ => [])
    (step := fun p α i => α ++ [stepBit p α i]) hpar (by polytime)
    (ComputableInPolyTime.const []) (by polytime) (growth := fun _ => 1) (.const 1)
    (fun _ _ _ _ => by simp)

/-! ### Witness encoding, checking, and triple extraction -/

/-- Decodes an instance and a bounded-length Boolean prefix from a flat bitstring witness. -/
@[expose] def decodePairWit {τ : Type} {enc : τ ↪ List Bool}
    (dec : Decoder enc) (m B : ℕ) (w : List Bool) : τ × List Bool :=
  (dec.decode (w.take m), ((w.drop (m + B)).take B).take (((w.drop m).take B).count true))

/-- Encodes an instance and a prefix of length at most `B` into `(enc p).length + 2 * B` bits. -/
@[expose] def encodePairWit {τ : Type} (enc : τ ↪ List Bool) (B : ℕ) (p : τ)
    (α : List Bool) : List Bool :=
  enc p ++ List.replicate α.length true ++ List.replicate (B - α.length) false ++
    α ++ List.replicate (B - α.length) false

/-- Encoded length of `encodePairWit enc B p α` is `(enc p).length + 2 * B`. -/
theorem length_encodePairWit {τ : Type} {enc : τ ↪ List Bool} {B : ℕ} {p : τ} {α : List Bool}
    (hα : α.length ≤ B) : (encodePairWit enc B p α).length = (enc p).length + 2 * B := by
  simp only [encodePairWit, List.length_append, List.length_replicate]
  omega

private theorem drop_take_mid {α : Type*} {xs ys zs : List α} {a b : ℕ}
    (ha : xs.length = a) (hb : ys.length = b) : ((xs ++ ys ++ zs).drop a).take b = ys := by
  rw [List.append_assoc, List.drop_left' ha, List.take_left' hb]

/-- Round-trip decoding of `encodePairWit` followed by arbitrary trailing padding. -/
theorem decodePairWit_encodePairWit_append {τ : Type} {enc : τ ↪ List Bool}
    (dec : Decoder enc) {m B : ℕ} {p : τ} {α pad : List Bool}
    (hp : (enc p).length = m) (hα : α.length ≤ B) :
    decodePairWit dec m B (encodePairWit enc B p α ++ pad) = (p, α) := by
  let u := List.replicate α.length true ++ List.replicate (B - α.length) false
  let v := α ++ List.replicate (B - α.length) false
  have hu : u.length = B := by
    simp only [u, List.length_append, List.length_replicate]
    omega
  have hv : v.length = B := by
    simp only [v, List.length_append, List.length_replicate]
    omega
  have h1 : (encodePairWit enc B p α ++ pad).take m = enc p := by
    simp only [encodePairWit, List.append_assoc]
    exact List.take_left' hp
  have h2 : ((encodePairWit enc B p α ++ pad).drop m).take B = u := by
    rw [show encodePairWit enc B p α ++ pad = enc p ++ u ++ (v ++ pad) by
      simp only [encodePairWit, u, v, List.append_assoc], drop_take_mid hp hu]
  have h3 : ((encodePairWit enc B p α ++ pad).drop (m + B)).take B = v := by
    rw [show encodePairWit enc B p α ++ pad = (enc p ++ u) ++ v ++ pad by
      simp only [encodePairWit, u, v, List.append_assoc], drop_take_mid (by simp [hp, hu]) hv]
  have hk : u.count true = α.length := by simp [u, List.count_append, List.count_replicate]
  simp only [decodePairWit, h1, dec.decode_enc, h2, hk, h3, v, List.take_left]

/-- Polynomial-time computability of `decodePairWit`. -/
theorem computableInPolyTime_decodePairWit {γ τ : Type} {encIn : γ ↪ List Bool}
    {enc : τ ↪ List Bool} {dec : Decoder enc}
    (hdec : ComputableInPolyTime dec.decode encBits enc)
    {m B : γ → ℕ} {w : γ → List Bool} (hm : ComputableInPolyTime m encIn encUnary)
    (hB : ComputableInPolyTime B encIn encUnary) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => decodePairWit dec (m x) (B x) (w x))
      encIn (encProd enc encBits) := by
  have _ := hdec
  polytime [decodePairWit]

/-- Specialized witness decoder for `SAT` formulas of length `m`. -/
abbrev decodeWit (m : ℕ) (w : List Bool) : CNF ℕ × List Bool := decodePairWit cnfDecoder m m w

/-- Specialized witness encoder for `SAT` formulas of length `m`. -/
abbrev encodeWit (m : ℕ) (ψ : CNF ℕ) (α : List Bool) : List Bool := encodePairWit encCNF m ψ α

/-- Polynomial-time computability of `decodeWit`. -/
@[scoped fun_prop]
theorem computableInPolyTime_decodeWit {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {w : γ → List Bool} (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => decodeWit (m x) (w x)) encIn (encProd encCNF encBits) :=
  computableInPolyTime_decodePairWit cnfDecoder.computableInPolyTime hm hm hw

/-- Core NP witness checker certifying that `D` errs on `p.1` or a `pinCNF` self-reduction node. -/
@[expose] def witCheckBody (D : CNF ℕ → Bool) (p : CNF ℕ × List Bool) : Bool :=
  let ψ := p.1
  let α := p.2
  let n := ψ.distinctVars.length
  (!D ψ && (α.length == n) && pinEval (ψ, α)) ||
    ((α.length == n) && D (pinCNF ψ α) && !pinEval (ψ, α)) ||
    (decide (α.length < n) && D (pinCNF ψ α) &&
      !D (pinCNF ψ (α ++ [false])) && !D (pinCNF ψ (α ++ [true])))

/-- Length-guarded NP witness checker for `SAT` defeater errors at length `m`. -/
@[expose] def witCheck (D : CNF ℕ → Bool) (m : ℕ) (p : CNF ℕ × List Bool) : Bool :=
  ((encCNF p.1).length == m) && witCheckBody D p

/-- Extracts a candidate refutation triple of pinned formulas from `(ψ, α)`. -/
@[expose] def extractTripleBody (D : CNF ℕ → Bool) (p : CNF ℕ × List Bool) :
    CNF ℕ × (CNF ℕ × CNF ℕ) :=
  let ψ := p.1
  let α := p.2
  let n := ψ.distinctVars.length
  if !D ψ && (α.length == n) && pinEval (ψ, α) then (ψ, ψ, ψ)
  else if (α.length == n) && D (pinCNF ψ α) && !pinEval (ψ, α) then
    (pinCNF ψ α, pinCNF ψ α, pinCNF ψ α)
  else (pinCNF ψ α, pinCNF ψ (α ++ [false]), pinCNF ψ (α ++ [true]))

/-- Length-guarded triple extractor falling back to `(fallback, fallback, fallback)`. -/
@[expose] def extractTriple (D : CNF ℕ → Bool) (fallback : CNF ℕ) (m : ℕ)
    (p : CNF ℕ × List Bool) : CNF ℕ × (CNF ℕ × CNF ℕ) :=
  if (encCNF p.1).length == m then extractTripleBody D p else (fallback, fallback, fallback)

/-- Every formula in `extractTripleBody D p` has length in `[(encCNF p.1).length, pinBound _]`. -/
theorem extractTripleBody_lengths (D : CNF ℕ → Bool) (p : CNF ℕ × List Bool) :
    TripleLenIn encCNF (encCNF p.1).length (pinBound (encCNF p.1).length)
      (extractTripleBody D p) := by
  dsimp only [extractTripleBody]
  split_ifs
  · exact TripleLenIn.diag le_rfl (le_pinBound _)
  · exact TripleLenIn.pinTriple le_rfl le_rfl p.2 p.2 p.2
  · exact TripleLenIn.pinTriple le_rfl le_rfl p.2 (p.2 ++ [false]) (p.2 ++ [true])

/-- Every formula in `extractTriple D fallback m p` has length in `[m, pinBound B]`. -/
theorem extractTriple_lengths (D : CNF ℕ → Bool) (fallback : CNF ℕ) {m B : ℕ}
    (hfb_lo : m ≤ (encCNF fallback).length)
    (hfb_hi : (encCNF fallback).length ≤ B) (p : CNF ℕ × List Bool) :
    TripleLenIn encCNF m (pinBound B) (extractTriple D fallback m p) := by
  dsimp only [extractTriple]
  split_ifs with hm
  · exact (beq_iff_eq.1 hm ▸ extractTripleBody_lengths D p).mono le_rfl
      (pinBound_mono (hfb_lo.trans hfb_hi))
  · exact TripleLenIn.diag hfb_lo (hfb_hi.trans (le_pinBound B))

open scoped Classical in
/-- Any witness accepted by `witCheckBody D p` yields a triple with at least one error for `D`. -/
theorem extractTripleBody_defeats (D : CNF ℕ → Bool) {p : CNF ℕ × List Bool}
    (hw : witCheckBody D p = true) : TripleErr SAT D (extractTripleBody D p) := by
  dsimp only [extractTripleBody]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
    have hsat : p.1 ∈ SAT := ⟨pinAssign p.1 p.2, h1.2⟩
    exact Or.inl (by simp [h1.1.1, hsat])
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
    have hnsat : pinCNF p.1 p.2 ∉ SAT := by
      rw [pinCNF_mem_SAT_iff_pinEval (le_of_eq h2.1.1.symm)]
      simp [h2.2]
    exact Or.inl (by simp [h2.1.2, hnsat])
  · simp only [witCheckBody, h1, h2, Bool.or_false, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hw
    exact pinCNF_branch_defeats hw.1.1.2 hw.1.2 hw.2

open scoped Classical in
/-- Length-guarded wrapper for `extractTripleBody_defeats`. -/
theorem extractTriple_defeats (D : CNF ℕ → Bool) (fallback : CNF ℕ) {m : ℕ}
    {p : CNF ℕ × List Bool} (hw : witCheck D m p = true) :
    TripleErr SAT D (extractTriple D fallback m p) := by
  simp only [witCheck, Bool.and_eq_true] at hw
  simp only [extractTriple, hw.1, ite_true]
  exact extractTripleBody_defeats D hw.2

/-- Upper-bound specialization of `extractTriple` lengths when `witCheck D m p = true`. -/
theorem extractTriple_mem_pinBound (D : CNF ℕ → Bool) (fallback : CNF ℕ) {m : ℕ}
    {p : CNF ℕ × List Bool} (hw : witCheck D m p = true) :
    TripleLenIn encCNF m (pinBound m) (extractTriple D fallback m p) := by
  simp only [witCheck, Bool.and_eq_true, beq_iff_eq] at hw
  simp only [extractTriple, beq_iff_eq, hw.1, ite_true]
  exact hw.1 ▸ extractTripleBody_lengths D p

section WitPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool} {D : γ → CNF ℕ → Bool}

/-- Polynomial-time computability of `witCheckBody`. -/
theorem computableInPolyTime_witCheckBody
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => witCheckBody (D x) (p x)) encIn encBool := by
  have _ := Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  have _ := hD.comp (g := fun x => (x, (p x).1)) (by polytime)
  have _ := hD.comp (g := fun x => (x, pinCNF (p x).1 (p x).2)) (by polytime)
  have _ := hD.comp (g := fun x => (x, pinCNF (p x).1 ((p x).2 ++ [false]))) (by polytime)
  have _ := hD.comp (g := fun x => (x, pinCNF (p x).1 ((p x).2 ++ [true]))) (by polytime)
  polytime [witCheckBody]

/-- Polynomial-time computability of `witCheck`. -/
theorem computableInPolyTime_witCheck
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => witCheck (D x) (m x) (p x)) encIn encBool := by
  have _ := computableInPolyTime_witCheckBody hD hp
  polytime [witCheck]

/-- Polynomial-time computability of `extractTripleBody`. -/
theorem computableInPolyTime_extractTripleBody
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => extractTripleBody (D x) (p x))
      encIn (encProd encCNF (encProd encCNF encCNF)) := by
  have _ := Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  have _ := hD.comp (g := fun x => (x, (p x).1)) (by polytime)
  have _ := hD.comp (g := fun x => (x, pinCNF (p x).1 (p x).2)) (by polytime)
  exact ComputableInPolyTime.ite (by polytime) (by polytime)
    (ComputableInPolyTime.ite (by polytime) (by polytime) (by polytime))

/-- Polynomial-time computability of `extractTriple`. -/
theorem computableInPolyTime_extractTriple
    (hD : ComputableInPolyTime (fun q : γ × CNF ℕ => D q.1 q.2) (encProd encIn encCNF) encBool)
    {fb : γ → CNF ℕ} (hfb : ComputableInPolyTime fb encIn encCNF)
    {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    {p : γ → CNF ℕ × List Bool} (hp : ComputableInPolyTime p encIn (encProd encCNF encBits)) :
    ComputableInPolyTime (fun x => extractTriple (D x) (fb x) (m x) (p x))
      encIn (encProd encCNF (encProd encCNF encCNF)) := by
  have _ := computableInPolyTime_extractTripleBody hD hp
  exact ComputableInPolyTime.ite (by polytime) (by polytime) (by polytime)

end WitPolyTime

/-! ### Deterministic self-reduction walk and witness existence -/

/-- Deterministic downward self-reduction walk guided by `D`. -/
@[expose] def detWalk (D : CNF ℕ → Bool) (φ : CNF ℕ) : List Bool :=
  bitWalkPrefix (fun α _ => D (pinCNF φ (α ++ [true]))) φ.distinctVars.length

/-- Length of `detWalk D φ` equals `φ.distinctVars.length`. -/
@[simp]
theorem length_detWalk (D : CNF ℕ → Bool) (φ : CNF ℕ) :
    (detWalk D φ).length = φ.distinctVars.length :=
  length_bitWalkPrefix _ _

/-- If `D φ = true`, `detWalk D φ` hits a rejecting branch or reaches an accepted leaf. -/
theorem detWalk_branch_or_leaf_true (D : CNF ℕ → Bool) (φ : CNF ℕ) (hD0 : D φ = true) :
    (∃ i < φ.distinctVars.length,
      let α := (detWalk D φ).take i
      D (pinCNF φ α) = true ∧ D (pinCNF φ (α ++ [false])) = false ∧
        D (pinCNF φ (α ++ [true])) = false) ∨
    D (pinCNF φ (detWalk D φ)) = true := by
  rw [or_iff_not_imp_left]
  intro hbr
  have hstep : ∀ k ≤ φ.distinctVars.length,
      D (pinCNF φ (bitWalkPrefix (fun α _ => D (pinCNF φ (α ++ [true]))) k)) = true := by
    intro k hk
    induction k with
    | zero => simpa using hD0
    | succ k ih =>
      have hk' := ih (by omega)
      rw [bitWalkPrefix_succ]
      cases ht : D (pinCNF φ (bitWalkPrefix (fun α _ => D (pinCNF φ (α ++ [true]))) k ++ [true]))
      · cases hf : D (pinCNF φ
            (bitWalkPrefix (fun α _ => D (pinCNF φ (α ++ [true]))) k ++ [false]))
        · exact absurd ⟨k, by omega, by
            rw [detWalk, take_bitWalkPrefix _ (by omega)]
            exact ⟨hk', hf, ht⟩⟩ hbr
        · rfl
      · exact ht
  exact hstep φ.distinctVars.length le_rfl

open scoped Classical in
/-- Every error of `D` on `ψ` yields a short prefix accepted by `witCheckBody D`. -/
theorem exists_witCheckBody_of_err (D : CNF ℕ → Bool) {ψ : CNF ℕ}
    (herr : D ψ ≠ decide (ψ ∈ SAT)) :
    ∃ α : List Bool, α.length ≤ ψ.distinctVars.length ∧ witCheckBody D (ψ, α) = true := by
  cases hD : D ψ
  · obtain ⟨σ, hσ⟩ : ψ ∈ SAT := by
      by_contra hnsat
      exact herr (by simp [hD, hnsat])
    have hev : pinEval (ψ, ψ.distinctVars.map σ) = true := by
      have hcongr : ∀ v ∈ ψ.vars, pinAssign ψ (ψ.distinctVars.map σ) v = σ v := fun v hv => by
        have hi : ψ.distinctVars.idxOf v < ψ.distinctVars.length :=
          List.idxOf_lt_length_iff.2 (CNF.mem_distinctVars.2 hv)
        rw [pinAssign, List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
          List.getElem_map, List.getElem_idxOf hi]
      rw [pinEval, CNF.eval_congr hcongr, hσ]
    exact ⟨ψ.distinctVars.map σ, by simp, by simp [witCheckBody, hD, hev]⟩
  · have hnsat : ψ ∉ SAT := fun hsat => herr (by simp [hD, hsat])
    rcases detWalk_branch_or_leaf_true D ψ hD with ⟨i, hi, h0, hf, ht⟩ | hleaf
    · have hlen : ((detWalk D ψ).take i).length = i := by
        rw [List.length_take, length_detWalk]
        exact Nat.min_eq_left hi.le
      exact ⟨(detWalk D ψ).take i, by omega, by simp [witCheckBody, hlen, hi, h0, hf, ht]⟩
    · have hev : pinEval (ψ, detWalk D ψ) = false :=
        Bool.eq_false_iff.2 fun h => hnsat ⟨pinAssign ψ (detWalk D ψ), h⟩
      exact ⟨detWalk D ψ, (length_detWalk D ψ).le,
        by simp [witCheckBody, length_detWalk, hleaf, hev]⟩

open scoped Classical in
/-- Every error of `D` on a length-`m` formula yields a `≤ m` prefix accepted by `witCheck`. -/
theorem exists_witCheck_of_err (D : CNF ℕ → Bool) {m : ℕ} {ψ : CNF ℕ}
    (hm : (encCNF ψ).length = m) (herr : D ψ ≠ decide (ψ ∈ SAT)) :
    ∃ α : List Bool, α.length ≤ m ∧ witCheck D m (ψ, α) = true := by
  obtain ⟨α, hα, hw⟩ := exists_witCheckBody_of_err D herr
  exact ⟨α, hα.trans (hm ▸ length_distinctVars_le_encCNF ψ), by simp [witCheck, hm, hw]⟩

/-! ### Finite lookup table for short `SAT` instances -/

open scoped Classical in
/-- For every cutoff `M`, there is a polynomial-time decider agreeing with `SAT` on all formulas
of encoded length strictly less than `M`. -/
theorem exists_polyTime_sat_table_lt (M : ℕ) :
    ∃ T : CNF ℕ → Bool, ComputableInPolyTime T encCNF encBool ∧
      ∀ ψ : CNF ℕ, (encCNF ψ).length < M → (T ψ = true ↔ ψ ∈ SAT) := by
  let allShort : List (List Bool) := (List.range M).flatMap Cslib.BitString.enumList
  let satSmall : List (List Bool) :=
    allShort.filter fun w => decide (encCNF (cnfDecoder.decode w) = w ∧ cnfDecoder.decode w ∈ SAT)
  refine ⟨fun ψ => decide (encCNF ψ ∈ satSmall),
    ComputableInPolyTime.decide_mem (ComputableInPolyTime.const satSmall)
      (ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits) fun _ => rfl),
    fun ψ hlt => ?_⟩
  have hmem : encCNF ψ ∈ allShort :=
    List.mem_flatMap.2 ⟨(encCNF ψ).length, List.mem_range.2 hlt, Cslib.BitString.mem_enumList.2 rfl⟩
  simp [satSmall, hmem, cnfDecoder.decode_enc]

end Cslib.Complexity.GSTSDefeaters.Internal

end
