/-
Copyright (c) 2026 Samuel Schlesinger, real-roots. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, real-roots
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Coordinate-shift and trial-law semantics for prime-modulus LWE

Using Regev's coordinate transformation, a decision distinguisher `D` yields trial distributions
over prime `ZMod q`. To test whether a guess `g` equals coordinate `j` of the secret `s`, a trial
takes a fresh `m`-row sample `[b | A]`, re-randomizes the secret to `s + s'` with a uniform `s'`
(`b ↦ b + A *ᵥ s'`), and adds `r` to column `j` of `A` and `(g + s' j) • r` to `b` for a uniform
`r`. When `g = s j`, the result is distributed as a real LWE sample; otherwise it is a uniform
matrix. These semantic trial laws support the uniform strict-PPT word search-to-decision step in
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient`.

## Main definitions

* `Cslib.Crypto.PrimeLWE.shiftCoordinate`: shift column `j` and `b` in `[b | A]`.
* `Cslib.Crypto.PrimeLWE.lweSelfReduceDistinguisher`: apply `shiftCoordinate` with uniform `r`.
* `Cslib.Crypto.PrimeLWE.rerandomizeSecret`: move the secret of a sample from `s` to `s + s'`.
* `Cslib.Crypto.PrimeLWE.coordinateTrial`: re-randomized coordinate trial for `(j, g)`.
* `Cslib.Crypto.PrimeLWE.realLaw`, `Cslib.Crypto.PrimeLWE.uniformLaw`,
  `Cslib.Crypto.PrimeLWE.sampleLaw`, `Cslib.Crypto.PrimeLWE.estimatorLaw`: sample and trial laws.
* `Cslib.Crypto.PrimeLWE.searchSamples`, `Cslib.Crypto.PrimeLWE.trueCount`: sample budget
  `(n * q + 1) * N * m` and Boolean acceptance count.

## Main results

* `Cslib.Crypto.PrimeLWE.lweSelfReduce_real`, `Cslib.Crypto.PrimeLWE.lweSelfReduce_ideal`: a
  correct guess preserves an LWE sample; a wrong guess makes it uniform.
* `Cslib.Crypto.PrimeLWE.sampleLaw_bind_coordinateTrial`: on a fresh sample with secret `s`,
  `coordinateTrial` has law `realLaw` when `g = s j` and `uniformLaw` otherwise.
* `Cslib.Crypto.PrimeLWE.sampleLaw_eq_pi`: rows of `sampleLaw` are independent.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF, `https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Lemma 4.2 (p. 31),
  for the coordinate-shift and secret-rerandomization mechanism used here as semantic helpers
  supporting `CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient`.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Probability Turing.MultiTapeTM LWE
open scoped _root_.Matrix

/-! ### Shifting one coordinate -/

/-- Shift the `j`-th coordinate of the public matrix by adding a vector `r` to the `j`-th
column of `A`, and adding `g * r` to the `0`-th column `b`. -/
@[expose] def shiftCoordinate {n m q : ℕ} (P : Matrix (Fin m) (Fin (n + 1)) (ZMod q))
    (j : Fin n) (g : ZMod q) (r : Fin m → ZMod q) :
    Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  fun i => Fin.cons (P i 0 + g * r i) (fun c => if c = j then P i c.succ + r i else P i c.succ)

/-- Shifting an LWE sample adds `r` to column `j` of `A` and `(g - s j) * r` to the error. -/
theorem shiftCoordinate_publicMatrix {n m q : ℕ} [Fact (Nat.Prime q)]
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q)
    (j : Fin n) (g : ZMod q) (r : Fin m → ZMod q) :
    shiftCoordinate (publicMatrix A s e) j g r =
    publicMatrix (fun i c => if c = j then A i c + r i else A i c) s
      (fun i => e i + (g - s j) * r i) := by
  funext i c
  refine Fin.cases ?_ (fun _ => rfl) c
  have hite (x : Fin n) : (if x = j then A i x + r i else A i x) * s x =
      A i x * s x + if x = j then r i * s x else 0 := by
    split_ifs <;> ring
  simp only [shiftCoordinate, publicMatrix, Fin.cons_zero, Matrix.mulVec, dotProduct, hite,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- For a fixed `r`, adding `r` to the `j`-th column is a bijection on matrices. -/
private def shiftMatrixEquiv {n m q : ℕ} (j : Fin n) (r : Fin m → ZMod q) :
    Matrix (Fin m) (Fin n) (ZMod q) ≃ Matrix (Fin m) (Fin n) (ZMod q) where
  toFun A i c := if c = j then A i c + r i else A i c
  invFun A i c := if c = j then A i c - r i else A i c
  left_inv A := by ext i c; dsimp; split_ifs <;> ring
  right_inv A := by ext i c; dsimp; split_ifs <;> ring

/-- For `c ≠ 0`, `r ↦ e + c • r` is a bijection on vectors over the field `ZMod q`. -/
private def shiftErrorEquiv {m q : ℕ} [Fact (Nat.Prime q)] (e : Fin m → ZMod q)
    (c : ZMod q) (hc : c ≠ 0) :
    (Fin m → ZMod q) ≃ (Fin m → ZMod q) where
  toFun r i := e i + c * r i
  invFun r' i := c⁻¹ * (r' i - e i)
  left_inv r := by ext i; dsimp; field_simp; ring
  right_inv r' := by ext i; dsimp; field_simp; ring

open Cslib Cslib.ProbComp

/-- The self-reduction for decision LWE: shift coordinate `j` by the guess `g` with a uniform
vector, then run the distinguisher. -/
@[expose] noncomputable def lweSelfReduceDistinguisher {n m q : ℕ} [Fact (Nat.Prime q)]
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (P : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (j : Fin n) (g : ZMod q) : ProbComp Bool := do
  let r ← ProbComp.uniform (Fin m → ZMod q)
  distinguisher (shiftCoordinate P j g r)

/-- Over a uniform `A`, the self-reduction runs the distinguisher on an LWE sample with error
`e + (g - s j) • r` for a uniform `r`. -/
theorem uniform_bind_lweSelfReduceDistinguisher {n m q : ℕ} [Fact (Nat.Prime q)]
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) (j : Fin n) (g : ZMod q) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      eval (lweSelfReduceDistinguisher distinguisher (publicMatrix A s e) j g)) =
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun r =>
        eval (distinguisher (publicMatrix A s (fun i => e i + (g - s j) * r i)))) := by
  simp_rw [lweSelfReduceDistinguisher, eval_bind, eval_uniform, shiftCoordinate_publicMatrix]
  pmf_hoist (PMF.uniformOfFintype (Fin m → ZMod q))
  pmf_swap with r
  relabel_uniform (shiftMatrixEquiv j r)

/-- A correct guess leaves the law of an LWE sample with a uniform `A` unchanged. -/
theorem lweSelfReduce_real {n m q : ℕ} [Fact (Nat.Prime q)]
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) (j : Fin n) (g : ZMod q) (hg : g = s j) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      eval (lweSelfReduceDistinguisher distinguisher (publicMatrix A s e) j g)) =
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      eval (distinguisher (publicMatrix A s e))) := by
  rw [uniform_bind_lweSelfReduceDistinguisher]
  simp only [hg, sub_self, zero_mul, add_zero, PMF.bind_const]

/-- A wrong guess replaces the error of an LWE sample with a uniform `A` by a uniform vector. -/
theorem lweSelfReduce_ideal {n m q : ℕ} [Fact (Nat.Prime q)]
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) (j : Fin n) (g : ZMod q) (hg : g ≠ s j) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      eval (lweSelfReduceDistinguisher distinguisher (publicMatrix A s e) j g)) =
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
      (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun v =>
        eval (distinguisher (publicMatrix A s v))) := by
  rw [uniform_bind_lweSelfReduceDistinguisher]
  pmf_swap with A
  relabel_uniform (shiftErrorEquiv e (g - s j) (sub_ne_zero.mpr hg))

/-! ### Secret re-randomization and single trials -/

/-- Move the secret of a sample `[b | A]` from `s` to `s + s'` by adding `A *ᵥ s'` to `b`. -/
@[expose] def rerandomizeSecret {n m q : ℕ} (P : Matrix (Fin m) (Fin (n + 1)) (ZMod q))
    (s' : Fin n → ZMod q) : Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  fun i => Fin.cons (P i 0 + ((fun i c => P i c.succ) *ᵥ s') i) (fun c => P i c.succ)

/-- Re-randomizing an LWE sample by `s'` adds `s'` to its secret. -/
theorem rerandomizeSecret_publicMatrix {n m q : ℕ} [Fact (Nat.Prime q)]
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (s s' : Fin n → ZMod q) (e : Fin m → ZMod q) :
    rerandomizeSecret (publicMatrix A s e) s' = publicMatrix A (s + s') e := by
  funext i c
  refine Fin.cases ?_ (fun _ => rfl) c
  simp only [rerandomizeSecret, publicMatrix, Fin.cons_zero, Fin.cons_succ, Matrix.mulVec_add,
    Pi.add_apply]
  ring

/-- One trial for coordinate `j` and guess `g` on a fresh sample: re-randomize the secret by a
uniform `s'`, then run the self-reduction with the guess `g + s' j`. -/
@[expose] noncomputable def coordinateTrial {n m q : ℕ} [Fact (Nat.Prime q)]
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (j : Fin n) (g : ZMod q) (P : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ProbComp Bool := do
  let s' ← ProbComp.uniform (Fin n → ZMod q)
  lweSelfReduceDistinguisher distinguisher (rerandomizeSecret P s') j (g + s' j)

/-- The distinguisher's output law on real LWE samples. -/
@[expose] noncomputable def realLaw {n m q : ℕ} [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool) : PMF Bool :=
  (publicMatrixLaw n m noise).bind fun P => eval (distinguisher P)

/-- The distinguisher's output law on uniform matrices. -/
@[expose] noncomputable def uniformLaw {n m q : ℕ} [Fact (Nat.Prime q)]
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind fun P =>
    eval (distinguisher P)

/-- The law of an LWE sample with the fixed secret `s`. -/
@[expose] noncomputable def sampleLaw (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (s : Fin n → ZMod q) : PMF (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
    (PMF.pi fun _ : Fin m => noise).bind fun e => PMF.pure (publicMatrix A s e)

/-- The output law of an estimator's trial on a fresh sample with secret `s`. -/
@[expose] noncomputable def estimatorLaw {n m q : ℕ} [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (s : Fin n → ZMod q) : Option (Fin n × ZMod q) → PMF Bool
  | none => uniformLaw distinguisher
  | some (j, g) => if g = s j then realLaw noise distinguisher else uniformLaw distinguisher

/-- On a fresh sample with secret `s`, a trial of guess `g` for coordinate `j` behaves like the
distinguisher on real samples when `g = s j` and like the distinguisher on uniform matrices
otherwise. -/
theorem sampleLaw_bind_coordinateTrial {n m q : ℕ} [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (distinguisher : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (s : Fin n → ZMod q) (j : Fin n) (g : ZMod q) :
    (sampleLaw n m q noise s).bind (fun P => eval (coordinateTrial distinguisher j g P)) =
      if g = s j then realLaw noise distinguisher else uniformLaw distinguisher := by
  simp only [sampleLaw, coordinateTrial, eval_uniform, rerandomizeSecret_publicMatrix, pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (Fin n → ZMod q))
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q)))]
  split_ifs with hg
  · simp_rw [fun s' e => lweSelfReduce_real distinguisher (s + s') e j (g + s' j) (by simp [hg]),
      realLaw, publicMatrixLaw, pmf_norm]
    relabel_uniform (Equiv.addLeft s)
    pmf_swap
  · simp_rw [fun s' e => lweSelfReduce_ideal distinguisher (s + s') e j (g + s' j)
      (by simpa [add_comm] using hg)]
    drop_uniform with s'
    rw [uniformLaw, ← uniform_bind_publicMatrix (s + s')]
    simp only [pmf_norm]

/-! ### Independent blocks -/

/-- The law of one row `[a ⬝ᵥ s + x | a]` of an LWE sample with secret `s`. -/
noncomputable def rowLaw (n q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (s : Fin n → ZMod q) : PMF (Fin (n + 1) → ZMod q) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a =>
    noise.bind fun x => PMF.pure (Fin.cons (a ⬝ᵥ s + x) a)

/-- The rows of an LWE sample with a fixed secret are independent. -/
theorem sampleLaw_eq_pi (n m q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q))
    (s : Fin n → ZMod q) :
    sampleLaw n m q noise s = PMF.pi fun _ : Fin m => rowLaw n q noise s := by
  simp only [rowLaw, PMF.pi_bind, PMF.pi_pure, PMF.pi_uniformOfFintype]
  rfl

/-- Number of search-to-decision samples: `N` blocks of `m` samples for each of the `n * q + 1`
estimators. -/
@[expose] def searchSamples (n q N m : ℕ) : ℕ := (n * q + 1) * N * m

/-- The number of accepting trials. -/
@[expose]
def trueCount {N : ℕ} (x : Fin N → Bool) : ℕ := (Finset.univ.filter fun t => x t = true).card

end Cslib.Crypto.PrimeLWE
