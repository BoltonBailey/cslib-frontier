/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Explicit `𝔽₂`-polynomials and computable binomial-basis interpolation

This module provides a computable monomial-list representation `F2Poly` of multivariate polynomials
over `𝔽₂`, together with explicit, deterministic multi-tape Turing machine algorithms for:

* `chooseMod2`: `Nat.choose n k % 2 == 1` in binary polynomial time via Lucas's theorem;
* `chooseInterpolantF2`: constructive binomial-basis interpolation over `𝔽₂` on a consecutive
  weight window `[a, a + t)` in deterministic polynomial time.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.F2Poly`: explicit monomial-list `𝔽₂`-polynomial.
* `Cslib.Circuits.Boolean.ChenTalWang.F2Poly.eval`, `.degree`, `.add`: Boolean evaluation, maximum
  monomial length, and XOR addition.
* `Cslib.Circuits.Boolean.ChenTalWang.chooseMod2`, `.chooseInterpolantF2`, `.evalChooseBasisF2`:
  computable binary binomial parity and `𝔽₂` consecutive-layer interpolation coefficients.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.chooseMod2_eq`:
  `chooseMod2 n k = decide (n.choose k % 2 = 1)`.
* `Cslib.Circuits.Boolean.ChenTalWang.evalChooseBasisF2_chooseInterpolantF2`: exactness of
  `chooseInterpolantF2` on `[a, a + t)`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_chooseMod2`,
  `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_chooseInterpolantF2`: native
  `MultiTapeTM` polynomial-time certificates.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Explicit `𝔽₂`-polynomials as monomial lists -/

/-- A multivariate polynomial over `𝔽₂` represented explicitly as the XOR (`List.foldl xor false`)
of monomials, each being a list of variable indices (the empty list is `1`). -/
structure F2Poly where
  /-- List of monomials; each monomial lists the indices of its variable factors. -/
  terms : List (List ℕ)
  deriving DecidableEq, Inhabited

namespace F2Poly

/-- Evaluate one monomial (a list of variable indices) on `x : BitString m`; out-of-range indices
evaluate to `false`. -/
@[expose] def evalMonomial {m : ℕ} (x : BitString m) (mon : List ℕ) : Bool :=
  mon.all fun i => if h : i < m then x ⟨i, h⟩ else false

/-- Evaluate an `F2Poly` on `x : BitString m` over `𝔽₂`. -/
@[expose] def eval {m : ℕ} (p : F2Poly) (x : BitString m) : Bool :=
  p.terms.foldl (fun acc mon => acc ^^ evalMonomial x mon) false

/-- Maximum monomial length. -/
@[expose] def degree (p : F2Poly) : ℕ :=
  (p.terms.map List.length).foldr max 0

/-- Addition (XOR) of two `F2Poly`s by term concatenation. -/
@[expose] def add (p q : F2Poly) : F2Poly := ⟨p.terms ++ q.terms⟩

/-- Rewriting `eval`'s fold via `List.map (evalMonomial x)`. -/
theorem foldl_evalMonomial_eq_map {m : ℕ} (x : BitString m) (ts : List (List ℕ)) :
    ts.foldl (fun acc mon => acc ^^ evalMonomial x mon) false =
      (ts.map (evalMonomial x)).foldl xor false := by
  have h (b : Bool) : ts.foldl (fun acc mon => acc ^^ evalMonomial x mon) b =
      (ts.map (evalMonomial x)).foldl xor b := by
    induction ts generalizing b with
    | nil => rfl
    | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih]
  exact h false

@[simp, scoped grind =]
theorem evalMonomial_append {m : ℕ} (x : BitString m) (a b : List ℕ) :
    evalMonomial x (a ++ b) = (evalMonomial x a && evalMonomial x b) := by
  simp [evalMonomial, List.all_append]

@[simp, scoped grind =]
theorem eval_add {m : ℕ} (p q : F2Poly) (x : BitString m) :
    (p.add q).eval x = (p.eval x ^^ q.eval x) := by
  simp only [eval, add, foldl_evalMonomial_eq_map, List.map_append, foldl_xor_append]

/-- `p.degree ≤ d` holds iff every monomial in `p.terms` has length at most `d`. -/
theorem degree_le_iff (p : F2Poly) (d : ℕ) :
    p.degree ≤ d ↔ ∀ mon ∈ p.terms, mon.length ≤ d :=
  List.foldr_map_max_le_iff List.length

end F2Poly

/-! ### 2. Computable binomial parity and `𝔽₂` window interpolation -/

/-- Parity of `Nat.choose n k`, computed in binary via Lucas's theorem. -/
@[expose] def chooseMod2 (n k : ℕ) : Bool :=
  (List.range k.size).all fun i => !(k.bits.getD i false) || n.bits.getD i false

/-- **Lucas's theorem mod 2:** `chooseMod2 n k = decide (n.choose k % 2 = 1)`. -/
theorem chooseMod2_eq (n k : ℕ) : chooseMod2 n k = decide (n.choose k % 2 = 1) := by
  have h1 : chooseMod2 n k = true ↔ ∀ i, k.testBit i = true → n.testBit i = true := by
    simp only [chooseMod2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Turing.MultiTapeTM.BinarySub.bits_getD]
    refine ⟨fun h i hi => ?_, fun h i _ => ?_⟩
    · have hlt : i < k.size := by
        by_contra hge
        have hlt2 : k < 2 ^ i := (Nat.lt_size_self k).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))
        simp [Nat.testBit_lt_two_pow hlt2] at hi
      exact (h i hlt).resolve_left (by simp [hi])
    · cases hk : k.testBit i
      · exact Or.inl rfl
      · exact Or.inr (h i hk)
  rw [Bool.eq_iff_iff, h1, decide_eq_true_iff]
  clear h1
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hluc : n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 := by
        simpa [Nat.ModEq] using
          Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := k)
      rw [hluc]
      have ih' := ih (k / 2) (Nat.div_lt_self hk (by decide)) (n / 2)
      have htb (m i : ℕ) : m.testBit (i + 1) = (m / 2).testBit i := by simp [Nat.testBit_succ]
      have htb0 (m : ℕ) : m.testBit 0 = decide (m % 2 = 1) := by simp [Nat.testBit_zero]
      constructor
      · intro hall
        have h0 := hall 0
        have hrec : (n / 2).choose (k / 2) % 2 = 1 :=
          ih'.mp fun i hi => by simpa [htb] using hall (i + 1) (by simpa [htb] using hi)
        rw [htb0, htb0] at h0
        have hnm : (n % 2).choose (k % 2) = 1 := by
          have : n % 2 < 2 := Nat.mod_lt n (by decide)
          have : k % 2 < 2 := Nat.mod_lt k (by decide)
          interval_cases hn' : n % 2 <;> interval_cases hk' : k % 2 <;> simp_all
        rw [hnm, one_mul, hrec]
      · intro hmod
        have hboth : (n % 2).choose (k % 2) % 2 = 1 ∧ (n / 2).choose (k / 2) % 2 = 1 := by
          rw [Nat.mul_mod] at hmod
          have := Nat.mod_lt ((n % 2).choose (k % 2)) (by decide : 0 < 2)
          have := Nat.mod_lt ((n / 2).choose (k / 2)) (by decide : 0 < 2)
          interval_cases h1 : (n % 2).choose (k % 2) % 2 <;>
            interval_cases h2 : (n / 2).choose (k / 2) % 2 <;> simp_all
        intro i
        cases i with
        | zero =>
          rw [htb0, htb0]
          have : n % 2 < 2 := Nat.mod_lt n (by decide)
          have : k % 2 < 2 := Nat.mod_lt k (by decide)
          interval_cases hn' : n % 2 <;> interval_cases hk' : k % 2 <;> simp_all
        | succ i =>
          rw [htb, htb]
          exact ih'.mpr hboth.2 i

/-- Binary polynomial-time computability of `chooseMod2`. -/
@[fun_prop]
theorem computableInPolyTime_chooseMod2 :
    ComputableInPolyTime (fun p : ℕ × ℕ => chooseMod2 p.1 p.2)
      (encProd encNat encNat) encBool := by
  have _ : ComputableInPolyTime Nat.size encNat encUnary := binary_size
  have _ : ComputableInPolyTime Nat.bits encNat encBits := of_eq fun _ => rfl
  polytime [chooseMod2]

private def diffStepF2 (vals : List Bool) : List Bool :=
  vals.zipWith xor vals.tail

/-- Constructive `𝔽₂` interpolation coefficients `α_0, …, α_{t-1}` on `[a, a + t)` for a Boolean
table `vals` of length `t`, satisfying
`∑ j < t, α_j · (w.choose j mod 2) = vals[w - a]` for `a ≤ w < a + t`. -/
def chooseInterpolantF2 (a : ℕ) : List Bool → List Bool
  | [] => []
  | v :: rest =>
    let tailCoeffs := chooseInterpolantF2 a (diffStepF2 (v :: rest))
    let primA := (tailCoeffs.zipIdx.map fun p =>
      p.1 && chooseMod2 a (p.2 + 1)).foldl xor false
    (v ^^ primA) :: tailCoeffs
termination_by l => l.length
decreasing_by
  simp [diffStepF2]

/-- Length of `chooseInterpolantF2 a vals` equals `vals.length`. -/
@[simp, scoped grind =]
theorem length_chooseInterpolantF2 (a : ℕ) (vals : List Bool) :
    (chooseInterpolantF2 a vals).length = vals.length := by
  fun_induction chooseInterpolantF2 a vals with
  | case1 => rfl
  | case2 v rest tailCoeffs primA ih =>
    rw [List.length_cons, ih, diffStepF2, List.length_zipWith, List.length_cons, List.tail_cons]
    omega

/-- Evaluate a binomial-basis `𝔽₂` coefficient list at weight `w`. -/
@[expose] def evalChooseBasisF2 (coeffs : List Bool) (w : ℕ) : Bool :=
  (coeffs.zipIdx.map fun p => p.1 && chooseMod2 w p.2).foldl xor false

private theorem evalChooseBasisF2_shift_step (cs : List Bool) (w : ℕ) :
    ((cs.zipIdx.map fun p => p.1 && chooseMod2 (w + 1) (p.2 + 1)).foldl xor false) =
      (((cs.zipIdx.map fun p => p.1 && chooseMod2 w (p.2 + 1)).foldl xor false) ^^
        evalChooseBasisF2 cs w) := by
  have h1 : ∀ (k : ℕ) (l : List Bool),
      ((l.zipIdx k).map fun p => p.1 && chooseMod2 (w + 1) (p.2 + 1)).foldl xor false =
        (((l.zipIdx k).map fun p => p.1 && chooseMod2 w (p.2 + 1)).foldl xor false ^^
          ((l.zipIdx k).map fun p => p.1 && chooseMod2 w p.2).foldl xor false) := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons b l ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init (b && chooseMod2 (w + 1) (k + 1)),
        foldl_xor_init (b && chooseMod2 w (k + 1)),
        foldl_xor_init (b && chooseMod2 w k), ih (k + 1)]
      have hpas : chooseMod2 (w + 1) (k + 1) = (chooseMod2 w (k + 1) ^^ chooseMod2 w k) := by
        rw [chooseMod2_eq, chooseMod2_eq, chooseMod2_eq, Nat.choose_succ_succ, Nat.add_mod]
        have := Nat.mod_lt (w.choose k) (by decide : 0 < 2)
        have := Nat.mod_lt (w.choose (k + 1)) (by decide : 0 < 2)
        interval_cases h1 : w.choose k % 2 <;> interval_cases h2 : w.choose (k + 1) % 2 <;> decide
      rw [hpas]
      cases b <;> cases chooseMod2 w (k + 1) <;> cases chooseMod2 w k <;>
        cases ((l.zipIdx (k + 1)).map fun p => p.1 && chooseMod2 w (p.2 + 1)).foldl xor false <;>
        cases ((l.zipIdx (k + 1)).map fun p => p.1 && chooseMod2 w p.2).foldl xor false <;> rfl
  exact h1 0 cs

/-- **Exactness of `chooseInterpolantF2`**: for every `k < vals.length`, evaluating the interpolated
binomial basis at `a + k` recovers `vals[k]`. -/
theorem evalChooseBasisF2_chooseInterpolantF2 (a : ℕ) (vals : List Bool) :
    ∀ k (hk : k < vals.length),
      evalChooseBasisF2 (chooseInterpolantF2 a vals) (a + k) = vals[k] := by
  fun_induction chooseInterpolantF2 a vals with
  | case1 => intro k hk; cases hk
  | case2 v rest tailCoeffs primA ih =>
    have hstep (w : ℕ) : evalChooseBasisF2 ((v ^^ primA) :: tailCoeffs) w =
        ((v ^^ primA) ^^
          (tailCoeffs.zipIdx.map fun p => p.1 && chooseMod2 w (p.2 + 1)).foldl xor false) := by
      unfold evalChooseBasisF2
      rw [List.zipIdx_cons, List.map_cons, List.foldl_cons, Bool.false_xor, foldl_xor_init,
        show chooseMod2 w 0 = true by simp [chooseMod2_eq], Bool.and_true]
      congr 2
      rw [List.zipIdx_succ, List.map_map]
      rfl
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, hstep, List.getElem_cons_zero]
      change ((v ^^ primA) ^^ primA) = v
      cases v <;> cases primA <;> rfl
    | succ k ihk =>
      have hprev := ihk (by omega)
      have hdiff_k : k < (diffStepF2 (v :: rest)).length := by
        simp only [diffStepF2, List.length_zipWith, List.length_cons, List.tail_cons]
        simp only [List.length_cons] at hk
        omega
      have hdiff_val :
          (diffStepF2 (v :: rest))[k]'hdiff_k = ((v :: rest)[k] ^^ (v :: rest)[k + 1]) := by
        simp [diffStepF2]
      rw [Nat.add_succ, hstep, evalChooseBasisF2_shift_step, ih k hdiff_k, hdiff_val]
      rw [hstep] at hprev
      rw [← Bool.xor_assoc, hprev]
      cases (v :: rest)[k] <;> cases (v :: rest)[k + 1] <;> rfl

private def diffTables (vals : List Bool) : List (List Bool) :=
  ((List.range vals.length).foldl
    (fun acc _ => match acc with
      | [] => []
      | cur :: _ => diffStepF2 cur :: acc)
    [vals])

private theorem diffTables_eq (vals : List Bool) :
    ∀ k ≤ vals.length,
      ((List.range k).foldl
        (fun acc _ => match acc with
          | [] => []
          | cur :: _ => diffStepF2 cur :: acc)
        [vals]) =
        (List.range (k + 1)).reverse.map (fun j => diffStepF2^[j] vals) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    have hhead : ((List.range (k + 1)).reverse.map fun j => diffStepF2^[j] vals) =
        diffStepF2^[k] vals :: ((List.range k).reverse.map fun j => diffStepF2^[j] vals) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
    conv_lhs => rw [hhead]
    dsimp only
    rw [List.range_succ (n := k + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, Function.iterate_succ_apply', hhead]

private def chooseInterpolantF2Iter (a : ℕ) (vals : List Bool) : List Bool :=
  (diffTables vals).tail.foldl
    (fun tailCoeffs cur =>
      let v := cur.headD false
      let primA := (tailCoeffs.zipIdx.map fun p =>
        p.1 && chooseMod2 a (p.2 + 1)).foldl xor false
      (v ^^ primA) :: tailCoeffs)
    []

private theorem chooseInterpolantF2Iter_eq (a : ℕ) (vals : List Bool) :
    chooseInterpolantF2Iter a vals = chooseInterpolantF2 a vals := by
  have hgen (n : ℕ) : ∀ l : List Bool, l.length = n →
      (((List.range n).reverse.map fun j => diffStepF2^[j] l).foldl
        (fun tailCoeffs cur =>
          let primA := (tailCoeffs.zipIdx.map fun p =>
            p.1 && chooseMod2 a (p.2 + 1)).foldl xor false
          (cur.headD false ^^ primA) :: tailCoeffs)
        []) = chooseInterpolantF2 a l := by
    induction n with
    | zero => intro l hl; cases l <;> simp_all [chooseInterpolantF2]
    | succ n ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons v rest =>
        rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
          List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_reverse, List.map_map,
          ← List.map_reverse]
        have hstep : (fun j => diffStepF2^[j] (v :: rest)) ∘ (· + 1) =
            fun j => diffStepF2^[j] (diffStepF2 (v :: rest)) :=
          funext fun _ => Function.iterate_succ_apply ..
        rw [hstep, ih (diffStepF2 (v :: rest)) (by simpa [diffStepF2] using hl)]
        simp [chooseInterpolantF2]
  unfold chooseInterpolantF2Iter diffTables
  rw [diffTables_eq vals vals.length le_rfl, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.tail_cons]
  exact hgen vals.length vals rfl

private theorem computableInPolyTime_diffTables :
    ComputableInPolyTime diffTables encBits (encList encBits) := by
  let dtStep : List (List Bool) → List (List Bool) := fun acc =>
    match acc with
    | [] => []
    | cur :: _ => diffStepF2 cur :: acc
  have hdtStep : ComputableInPolyTime (fun q : (Unit × List (List Bool)) × ℕ => dtStep q.1.2)
      (encProd (encProd encUnit (encList encBits)) encUnary) (encList encBits) := by
    have _ : ComputableInPolyTime diffStepF2 encBits encBits := by polytime [diffStepF2]
    exact (by polytime : ComputableInPolyTime (fun q : (Unit × List (List Bool)) × ℕ =>
        if decide (q.1.2.length = 0) then [] else diffStepF2 (q.1.2.headD []) :: q.1.2)
      (encProd (encProd encUnit (encList encBits)) encUnary) (encList encBits)).of_enc_eq
        fun q => by cases q.1.2 <;> simp [dtStep]
  exact (ComputableInPolyTime.foldlWith_spec (encIn := encBits) (encP := encUnit)
    (encA := encUnary) (encB := encList encBits) (encL := encList encUnary)
    (par := fun _ => ()) (list := fun vals => List.range vals.length) (init := fun vals => [vals])
    (step := fun _ acc _ => dtStep acc) (by polytime) (by polytime) (by polytime) hdtStep
    (invariant := fun vals consumed acc =>
      acc.length ≤ consumed.length + 1 ∧ ∀ w ∈ acc, w.length ≤ vals.length)
    (fun _ => ⟨le_rfl, by simp⟩)
    (fun vals _ acc _ _ hinv => by
      cases acc with
      | nil => simp [dtStep]
      | cons cur rest =>
        refine ⟨by simp only [dtStep, List.length_cons, List.length_append] at hinv ⊢; omega,
          fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (by simp [diffStepF2] : (diffStepF2 cur).length ≤ cur.length).trans
            (hinv.2 cur List.mem_cons_self)
        · exact hinv.2 w hw)
    (size := fun vals => (vals.length + 1) * (2 * vals.length + 1))
    (by growth_poly)
    (fun vals _ acc hpre hinv => by
      have hlen : acc.length ≤ vals.length + 1 := by
        have := hpre.length_le; simp at this; omega
      exact length_encList_le_mul encBits hlen fun w hw => by
        simpa [encBits_apply] using hinv.2 w hw)).1

/-- Polynomial-time computability of `chooseInterpolantF2` (binary window start `a`, bit-list
table `vals` of length `t`). -/
theorem computableInPolyTime_chooseInterpolantF2 :
    ComputableInPolyTime (fun p : ℕ × List Bool => chooseInterpolantF2 p.1 p.2)
      (encProd encNat encBits) encBits := by
  have _ : ComputableInPolyTime diffTables encBits (encList encBits) :=
    computableInPolyTime_diffTables
  have hiter := (ComputableInPolyTime.foldlWith_spec (encIn := encProd encNat encBits)
    (encP := encNat) (encA := encBits) (encB := encBits)
    (par := Prod.fst) (list := fun p : ℕ × List Bool => (diffTables p.2).tail) (init := fun _ => [])
    (step := fun k tailCoeffs cur =>
      let primA := ((List.range tailCoeffs.length).map fun j =>
        tailCoeffs.getD j false && chooseMod2 k (j + 1)).foldl xor false
      (cur.headD false ^^ primA) :: tailCoeffs)
    (by polytime) (by polytime) (const []) (by polytime)
    (invariant := fun _ consumed acc => acc.length = consumed.length)
    (fun _ => rfl) (fun _ _ _ _ _ h => by simp [h])
    (size := fun p => p.2.length) (by growth_poly)
    (fun p _ acc hpre hinv => by
      have hlen : (diffTables p.2).tail.length = p.2.length := by
        unfold diffTables; rw [diffTables_eq p.2 p.2.length le_rfl]; simp
      have := hpre.length_le
      rw [encBits_apply, hinv]
      omega)).1
  exact hiter.of_enc_eq fun p => congrArg encBits <| by
    rw [← chooseInterpolantF2Iter_eq p.1 p.2]
    unfold chooseInterpolantF2Iter
    congr 1
    funext tailCoeffs cur
    simp only [List.cons.injEq, and_true]
    congr 2
    refine List.ext_getElem (by simp) fun i _ h2 => ?_
    have hi : i < tailCoeffs.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

end Cslib.Circuits.Boolean.ChenTalWang
