/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension

/-!
# The algebraic query complexity of `OR`

A **deterministic algebraic query algorithm** ([AaronsonWigderson2009], Definition 4.1) reads a
Boolean function `f` on the cube `{0, 1} ^ σ` through a polynomial over a field `F` that extends
`f`, with degree at most `c` in each variable: it asks for the values of the polynomial at points of
`F ^ σ`, adaptively. Here it is a program `Cslib.OracleComp` whose requests are points and whose
answers are field elements. Theorem 4.4 of the source says that for `c = 2`, over every field,
deciding whether `f` takes the value `true` needs as many queries as without the extension:
`2 ^ n` on `n = |σ|` variables.

The source's Definition 4.1 speaks of finite field extensions; Theorem 4.4 is stated, and proved
here, over every field. The fields are those of the lowest universe.

The theorem is stated for `c = 2`, as in the source, whose results use only the degree bounds `1`
and `2`. The bound `1` gives a different answer: the source notes after Theorem 4.4 that one query
decides `OR` from multilinear extensions over fields of characteristic greater than `2`. No
statement for `c > 2` is made here.

For the lower bound, answer every request with `0`. If fewer than `2 ^ n` points are requested,
then by Lemma 4.3 of the source
(`Cslib.BitString.exists_card_le_indicator_mem_restrictDegree_two`) some point of the cube can be
switched on by a polynomial of degree at most two in each variable that vanishes at all of them.
The program cannot tell this function from the zero function. For the upper bound, ask for the
values at the `2 ^ n` points of the cube; this computes every property of `f`
(`Cslib.BitString.exists_computesFromExtensions`), so the complexity over finitely many variables is
an infimum over a nonempty set.

## Main definitions

* `Cslib.BitString.ComputesFromExtensions`: a program computes a property of Boolean functions
  from their extensions of degree at most `c` in each variable, with at most `t` requests.
* `Cslib.BitString.algebraicQueryComplexity`: the deterministic algebraic query complexity.

## Main results

* `Cslib.BitString.exists_computesFromExtensions`: `2 ^ |σ|` requests always suffice.
* `Cslib.BitString.algebraicQueryComplexity_two_or`: Theorem 4.4, `D_{F,2}(OR) = 2 ^ n`.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Definition 4.1, Lemma 4.3 and Theorem 4.4.
-/

public section

open MvPolynomial

namespace Cslib.BitString

variable {σ F : Type} [Field F]

/-- The program **computes `g` from extensions** of degree at most `c` in each variable with at most
`t` requests ([AaronsonWigderson2009], Definition 4.1): for every Boolean function `f` on the cube
and every such polynomial `p` over `F` extending `f`, the program, answered at each requested point
with the value of `p` there, returns `g f` after at most `t` requests. -/
@[expose] def ComputesFromExtensions (c : ℕ) (g : ((σ → Bool) → Bool) → Bool)
    (program : OracleComp (fun _ : σ → F => F) Bool) (t : ℕ) : Prop :=
  ∀ (f : (σ → Bool) → Bool) (p : MvPolynomial σ F), p ∈ restrictDegree σ F c →
    (∀ x, eval (bitPoint x) p = bitVal F (f x)) →
      OracleComp.interpret (m := Id) ((fun y => eval y p) : (σ → F) → F) program = g f ∧
        (OracleComp.queriesWith ((fun y => eval y p) : (σ → F) → F) program).length ≤ t

open Classical in
/-- Asking for the value at each point of a list of points of the cube finds those where the value
is `1`, with one request for each point. -/
private theorem exists_program_filter_eq_one (l : List (σ → Bool)) :
    ∃ program : OracleComp (fun _ : σ → F => F) (List (σ → Bool)), ∀ answer : (σ → F) → F,
      OracleComp.interpret (m := Id) answer program =
          l.filter (fun x => answer (bitPoint x) = 1) ∧
        (OracleComp.queriesWith answer program).length = l.length := by
  induction l with
  | nil => exact ⟨pure [], fun _ => ⟨rfl, rfl⟩⟩
  | cons x l ih =>
    obtain ⟨rest, h⟩ := ih
    refine ⟨OracleComp.query (bitPoint x) >>= fun a : F =>
      (fun s => if a = 1 then x :: s else s) <$> rest, fun answer => ⟨?_, ?_⟩⟩
    · simp only [OracleComp.interpret_id_query_bind, OracleComp.interpret_map, List.filter_cons,
        (h answer).1, decide_eq_true_eq]
      rfl
    · simp [OracleComp.queriesWith_query_bind, OracleComp.queriesWith_map, (h answer).2]

/-- Over finitely many variables every property is computed from extensions with one request for
each of the `2 ^ |σ|` points of the cube, since these values determine the function. -/
theorem exists_computesFromExtensions [Finite σ] (c : ℕ) (g : ((σ → Bool) → Bool) → Bool) :
    ∃ program : OracleComp (fun _ : σ → F => F) Bool,
      ComputesFromExtensions c g program (2 ^ Nat.card σ) := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨ask, h⟩ := exists_program_filter_eq_one (F := F) (Finset.univ : Finset (σ → Bool)).toList
  refine ⟨(fun s => g fun x => decide (x ∈ s)) <$> ask, fun f p _ hp => ⟨?_, ?_⟩⟩
  · rw [OracleComp.interpret_map, (h _).1]
    exact congrArg g <| funext fun x => by
      cases hx : f x <;> simp [hp, hx, bitVal]
  · simp [OracleComp.queriesWith_map, (h _).2, Nat.card_eq_fintype_card]

/-- The **deterministic algebraic query complexity** `D_{F,c}(g)` ([AaronsonWigderson2009],
Definition 4.1): the least `t` such that some program computes `g` from extensions of degree at most
`c` in each variable with at most `t` requests, over finitely many variables. Some program always
does (`Cslib.BitString.exists_computesFromExtensions`). -/
-- Finiteness restricts the public domain; `sInf` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def algebraicQueryComplexity (σ F : Type) [Finite σ] [Field F] (c : ℕ)
    (g : ((σ → Bool) → Bool) → Bool) : ℕ :=
  sInf {t | ∃ program : OracleComp (fun _ : σ → F => F) Bool, ComputesFromExtensions c g program t}

/-- A program that decides `OR` from extensions of degree at most two in each variable requests at
least `2 ^ |σ|` points when every answer is `0`. -/
private theorem two_pow_card_le_length_queriesWith_zero [Fintype σ]
    {program : OracleComp (fun _ : σ → F => F) Bool} {g : ((σ → Bool) → Bool) → Bool} {t : ℕ}
    (hg : ∀ f, g f = true ↔ ∃ x, f x = true) (h : ComputesFromExtensions 2 g program t) :
    2 ^ Fintype.card σ ≤ (OracleComp.queriesWith (fun _ => (0 : F)) program).length := by
  classical
  by_contra! hlt
  obtain ⟨bad, u, hbad, hdeg, hvanish, hcube⟩ := exists_card_le_indicator_mem_restrictDegree_two
    (OracleComp.queriesWith (fun _ => (0 : F)) program).toFinset
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad) (t := Finset.univ)
    (by simpa using hbad.trans_lt ((List.toFinset_card_le _).trans_lt hlt))
  have hsame := (OracleComp.interpret_id_congr (fun _ => (0 : F)) (fun y => eval y (u w)) program
    fun y hy => hvanish w y (List.mem_toFinset.2 hy)).1
  have hzero : OracleComp.interpret (m := Id) (fun _ => (0 : F)) program = g fun _ => false := by
    simpa only [map_zero] using (h (fun _ => false) 0 (zero_mem _) fun _ => by simp [bitVal]).1
  have hone := (h (fun x => decide (x = w)) (u w) (hdeg w) fun x => by
    simp [hcube w hw x, bitVal]).1
  have := (hg _).1 (hzero.symm.trans (hsame.symm.trans (hone.trans ((hg _).2 ⟨w, by simp⟩))))
  simp at this

/-- **Aaronson–Wigderson, Theorem 4.4** [AaronsonWigderson2009]: over every field, the
deterministic algebraic query complexity of `OR` for extensions of degree at most two in each
variable is `2 ^ n`, where `n = |σ|` is the number of variables. -/
theorem algebraicQueryComplexity_two_or (σ F : Type) [Fintype σ] [DecidableEq σ] [Field F] :
    algebraicQueryComplexity σ F 2 (fun f => decide (∃ x, f x = true)) = 2 ^ Fintype.card σ := by
  rw [← Nat.card_eq_fintype_card]
  refine IsLeast.csInf_eq ⟨exists_computesFromExtensions 2 _, fun t ⟨program, hc⟩ => ?_⟩
  have h0 := (hc (fun _ => false) 0 (zero_mem _) fun _ => by simp [bitVal]).2
  rw [Nat.card_eq_fintype_card]
  exact (two_pow_card_le_length_queriesWith_zero (fun _ => decide_eq_true_iff) hc).trans
    (by simpa only [map_zero] using h0)

end Cslib.BitString
