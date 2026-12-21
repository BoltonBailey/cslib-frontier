/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Computability.Language
public import Mathlib.Algebra.Group.End
import CslibFrontier.Foundations.Data.List.FixedWidth

/-!
# The word problem over `S₅` and connectivity in graphs of width five

Two of the problems of Allender and Koucký that are complete for `NC¹`
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, pp. 7–8], as languages of bit
strings.

* The *word problem over `S₅`*, in the source's language form: the pairs `(m, (m₁, …, mₙ))` of a
  permutation of five points and a sequence of such permutations with `m = m₁ ⋯ mₙ`. A pair is
  written as the word of the sequence `m, m₁, …, mₙ`.
* *`s`–`t` connectivity in graphs of width five*: a sequence `A₁, …, Aₙ` of `5 × 5` Boolean
  matrices is the sequence of adjacency matrices between consecutive layers of a layered graph, and
  vertex `s` of the first layer reaches vertex `t` of the last one exactly when entry `(s, t)` of
  the product `A₁ ⋯ Aₙ` over `(OR, AND)` is set. The source's functional version asks for the whole
  product; here `s` and `t` are fixed, one language for each entry.

The source reads both problems over an alphabet and allows any binary encoding of its letters.
Here every letter is a `5 × 5` Boolean matrix written as `25` bits, row by row, and a permutation
`σ` is written as its permutation matrix, with entry `(i, j)` set when `σ j = i`, so that the
product of permutations in `Equiv.Perm` (composition, the right factor applied first) is the
product of their matrices. The languages are total: a bit string that is not such a word is not a
member.

## Main definitions

* `Cslib.Complexity.matrixWord`, `Cslib.Complexity.permWord`: the words of sequences of matrices
  and of permutations.
* `Cslib.Complexity.wordProblemS5`: the word problem over `S₅`.
* `Cslib.Complexity.w5STConn`: `s`–`t` connectivity in graphs of width five.

## Main results

* `Cslib.Complexity.matrixWord_injective`: a word determines its sequence of letters.
* `Cslib.Complexity.permWord_cons_mem_wordProblemS5_iff`,
  `Cslib.Complexity.matrixWord_mem_w5STConn_iff`: membership of the word of an instance.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
-/

public section

open Cslib.ForMathlib.List (flatMap_injective_of_forall_length_eq)

namespace Cslib.Complexity

open Circuits.Linear (boolMul)

/-- The letter of a `5 × 5` Boolean matrix: its entries row by row, so that bit `5 i + j` is entry
`(i, j)`. -/
@[expose] def matrixLetter (A : Matrix (Fin 5) (Fin 5) Bool) : BitString (5 * 5) :=
  fun p => A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- The word of a sequence of `5 × 5` Boolean matrices: their letters one after another. -/
@[expose] def matrixWord (As : List (Matrix (Fin 5) (Fin 5) Bool)) : List Bool :=
  As.flatMap fun A => List.ofFn (matrixLetter A)

/-- The permutation matrix of `σ`: entry `(i, j)` is set when `σ j = i`. -/
@[expose] def permutationAdjacency (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) Bool :=
  Matrix.of fun i j => decide (σ j = i)

/-- The word of a sequence of permutations of five points: the word of their permutation
matrices. -/
@[expose] def permWord (ms : List (Equiv.Perm (Fin 5))) : List Bool :=
  matrixWord (ms.map permutationAdjacency)

/-- A letter determines its matrix. -/
theorem matrixLetter_injective : Function.Injective matrixLetter := fun A B h => by
  ext i j
  simpa [matrixLetter] using congrFun h (finProdFinEquiv (i, j))

/-- A permutation matrix determines its permutation. -/
theorem permutationAdjacency_injective : Function.Injective permutationAdjacency :=
  fun σ τ h => Equiv.ext fun j => by
    have h' : decide (σ j = σ j) = decide (τ j = σ j) := congrFun (congrFun h (σ j)) j
    rw [decide_eq_true rfl] at h'
    exact (of_decide_eq_true h'.symm).symm

/-- A word of `n` matrices has `25 n` bits. -/
@[simp] theorem length_matrixWord (As : List (Matrix (Fin 5) (Fin 5) Bool)) :
    (matrixWord As).length = As.length * (5 * 5) := by
  simp [matrixWord, List.length_flatMap, List.map_const']

/-- The word of `n` matrices is the concatenation of their `n` letters. -/
theorem matrixWord_ofFn {n : ℕ} (A : Fin n → Matrix (Fin 5) (Fin 5) Bool) :
    matrixWord (List.ofFn A) =
      List.ofFn (BitString.blocksEquiv.symm fun i => matrixLetter (A i)) := by
  rw [BitString.ofFn_blocksEquiv_symm, matrixWord, List.flatMap_def, List.map_ofFn]
  rfl

/-- A word determines its sequence of matrices. -/
theorem matrixWord_injective : Function.Injective matrixWord :=
  flatMap_injective_of_forall_length_eq (k := 5 * 5) (by omega) (fun _ => List.length_ofFn)
    (List.ofFn_injective.comp matrixLetter_injective)

/-- A word determines its sequence of permutations. -/
theorem permWord_injective : Function.Injective permWord := fun _ _ h =>
  List.map_injective_iff.2 permutationAdjacency_injective (matrixWord_injective h)

/-- **The word problem over `S₅`** [AllenderKoucky2010, Section 2.2, p. 7]: the words of the
sequences `m, m₁, …, mₙ` of permutations of five points with `m = m₁ ⋯ mₙ`. -/
def wordProblemS5 : Language Bool :=
  {w | ∃ ms : List (Equiv.Perm (Fin 5)), w = permWord (ms.prod :: ms)}

/-- Membership in the word problem over `S₅`. -/
theorem mem_wordProblemS5_iff {w : List Bool} :
    w ∈ wordProblemS5 ↔ ∃ ms : List (Equiv.Perm (Fin 5)), w = permWord (ms.prod :: ms) :=
  Iff.rfl

/-- The word of `m, m₁, …, mₙ` is a member exactly when `m = m₁ ⋯ mₙ`. -/
theorem permWord_cons_mem_wordProblemS5_iff (m : Equiv.Perm (Fin 5))
    (ms : List (Equiv.Perm (Fin 5))) : permWord (m :: ms) ∈ wordProblemS5 ↔ m = ms.prod := by
  refine ⟨fun ⟨ns, h⟩ => ?_, fun h => ⟨ms, h ▸ rfl⟩⟩
  obtain ⟨hm, rfl⟩ := List.cons.inj (permWord_injective h)
  exact hm

/-- **`s`–`t` connectivity in graphs of width five** [AllenderKoucky2010, Section 2.2, pp. 7–8]:
the words of the sequences of `5 × 5` Boolean matrices whose product over `(OR, AND)` has entry
`(s, t)` set. The empty sequence has the identity matrix as its product. -/
def w5STConn (s t : Fin 5) : Language Bool :=
  {w | ∃ As : List (Matrix (Fin 5) (Fin 5) Bool), w = matrixWord As ∧
    As.foldr boolMul (Matrix.of fun i j => decide (i = j)) s t = true}

/-- Membership in `s`–`t` connectivity in graphs of width five. -/
theorem mem_w5STConn_iff {s t : Fin 5} {w : List Bool} :
    w ∈ w5STConn s t ↔ ∃ As : List (Matrix (Fin 5) (Fin 5) Bool), w = matrixWord As ∧
      As.foldr boolMul (Matrix.of fun i j => decide (i = j)) s t = true :=
  Iff.rfl

/-- The word of a sequence of matrices is a member exactly when entry `(s, t)` of its product is
set. -/
theorem matrixWord_mem_w5STConn_iff (s t : Fin 5) (As : List (Matrix (Fin 5) (Fin 5) Bool)) :
    matrixWord As ∈ w5STConn s t ↔
      As.foldr boolMul (Matrix.of fun i j => decide (i = j)) s t = true := by
  refine ⟨fun ⟨Bs, h, hB⟩ => ?_, fun h => ⟨As, rfl, h⟩⟩
  rwa [matrixWord_injective h]

end Cslib.Complexity
