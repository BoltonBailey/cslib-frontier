/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Complexity.Problems.USTCON.UniversalTraversal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Step
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Undirected s–t connectivity in `L/poly` via Universal Traversal Sequences (AKLLR 1979)

This module gives the direct Aleliunas–Karp–Lipton–Lovász–Rackoff [AleliunasEtAl1979] proof that
undirected `s`–`t` connectivity belongs to **`L/poly`**, independent of Reingold's deterministic
log-space algorithm (`USTCON_mem_L`):

1. **Polynomial-length unary-port UTS advice (`utsDeg`, `utsAdviceLen`):**
   For input bit-length `m`, set `d := Nat.sqrt m + 2`, so every `USTCONInstance` of encoded length
   `m` satisfies `I.n ≤ d`. Taking a component-universal traversal sequence `σ : List (Fin d)` from
   `exists_componentUniversalTraversalSequence d d`, encoding each port `p : Fin d` in unary as
   `1^p 0` (`≤ d` bits), and padding with trailing `false` bits yields a non-uniform advice string
   of exact polynomially bounded length
   `utsAdviceLen m := 8 * d ^ 6 * (Nat.clog 2 (d * d + 2) + 1)`.
2. **Deterministic log-space traversal verifier:**
   A fixed 8-register `Turing.CounterProgram` reads
   `encProd encBits encBits (adv, x) = delimit adv ++ x`, parses and validates that `x` is a
   well-formed `encUSTCON I` (positive `n`, `s < n`, `t < n`, symmetric zero-diagonal `n × n`
   adjacency matrix, exact length), and streams the unary ports of `adv` to walk
   `I.toRotationMap d hd` from `I.s`, accepting if and only if `I.t` is visited. Every register
   stays at most the encoded pair length `+ 1`, placing the verifier language in
   `L (encProd encBits encBits)` via `Turing.CounterProgram.computableInLogSpace_of_reaches`.
3. **Direct `USTCON ∈ L/poly` (`USTCON_mem_LWithAdvice_of_universalTraversal`,
   `USTCON_image_mem_LPoly_of_universalTraversal`):**
   Combining `USTCONInstance.mem_USTCON_iff_exists_walkAt_of_componentUTS` with the log-space
   verifier proves `encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen` and hence
   `encUSTCON '' USTCON ∈ LPoly`.

This proves the AKLLR non-uniform containment for undirected connectivity (`USTCON ∈ L/poly`)
directly from universal traversal sequences; general randomized log-space inclusions (`RL`, `BPL`)
are tracked separately in #459.

## Main definitions

* `Cslib.Complexity.utsDeg`, `Cslib.Complexity.utsAdviceLen`: degree parameter and exact
  polynomially bounded advice-length schedule for unary-encoded UTS advice.

## Main results

* `Cslib.Complexity.polynomiallyBounded_utsAdviceLen`: `utsAdviceLen` is polynomially bounded.
* `Cslib.Complexity.USTCON_mem_LWithAdvice_of_universalTraversal`:
  `encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen`.
* `Cslib.Complexity.USTCON_image_mem_LPoly_of_universalTraversal`:
  **`USTCON ∈ L/poly`** proved directly from polynomial-length Universal Traversal Sequences
  [AleliunasEtAl1979].

## References

* [R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász, C. Rackoff, *Random Walks, Universal
  Traversal Sequences, and the Complexity of Maze Problems*][AleliunasEtAl1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 21.4][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Turing CounterProgram Instr Expr MultiTapeTM

/-! ### Part 1: Unary port encoding, advice schedule, and pure walk semantics -/

/-- Degree parameter `d(m) := Nat.sqrt m + 2` for `USTCON` inputs of encoded length `m`. -/
@[expose] def utsDeg (m : ℕ) : ℕ :=
  Nat.sqrt m + 2

/-- Exact advice bit-length schedule for unary-encoded component-universal traversal sequences
at input bit-length `m`. -/
@[expose] def utsAdviceLen (m : ℕ) : ℕ :=
  8 * utsDeg m ^ 6 * (Nat.clog 2 (utsDeg m * utsDeg m + 2) + 1)

/-- `utsAdviceLen` is polynomially bounded in the input bit-length `m`. -/
theorem polynomiallyBounded_utsAdviceLen : PolynomiallyBounded utsAdviceLen := by
  have hdeg : PolynomiallyBounded utsDeg := .of_forall_le 2 1 fun m => by
    have := Nat.sqrt_le_self m
    simp only [utsDeg, pow_one]; omega
  exact ((PolynomiallyBounded.const 8).mul (hdeg.pow 6)).mul
    ((polynomiallyBounded_clog_two ((hdeg.mul hdeg).add (.const 2))).add (.const 1))

/-- Unary bit encoding of a port-label sequence `σ : List (Fin d)`: each port `p` is written as
`p` ones followed by a single `false` delimiter (`p + 1 ≤ d` bits). -/
private def encodePortSeq {d : ℕ} (σ : List (Fin d)) : List Bool :=
  σ.flatMap fun p => List.replicate p.val true ++ [false]

/-- Pure functional semantics of the unary-port advice walk on `I : USTCONInstance`, starting at
vertex `v` with current port accumulator `p` and remaining advice bits `adv`. -/
private def runAdviceWalk (I : USTCONInstance) : ℕ → ℕ → List Bool → Bool
  | v, p, adv =>
    if v = I.t.val then true
    else
      match adv with
      | [] => false
      | true :: rest => runAdviceWalk I v (p + 1) rest
      | false :: rest =>
        let v' :=
          if hp : p < I.n then
            if hv : v < I.n then
              if I.adj ⟨v, hv⟩ ⟨p, hp⟩ then p else v
            else v
          else v
        runAdviceWalk I v' 0 rest

private theorem runAdviceWalk_sound (I : USTCONInstance) :
    ∀ (adv : List Bool) (v p : ℕ) (hv : v < I.n),
      I.graph.Reachable I.s ⟨v, hv⟩ →
      runAdviceWalk I v p adv = true →
      I ∈ USTCON
  | adv, v, p, hv, hreach, hacc => by
    unfold runAdviceWalk at hacc
    by_cases hvt : v = I.t.val
    · exact show I.graph.Reachable I.s I.t from (Fin.ext hvt : (⟨v, hv⟩ : Fin I.n) = I.t) ▸ hreach
    · simp only [hvt, ↓reduceIte] at hacc
      cases adv with
      | nil => cases hacc
      | cons b rest =>
        cases b with
        | true => exact runAdviceWalk_sound I rest v (p + 1) hv hreach hacc
        | false =>
          dsimp only at hacc
          split_ifs at hacc with hp hadj
          · exact runAdviceWalk_sound I rest p 0 hp
              (hreach.trans (SimpleGraph.Adj.reachable hadj)) hacc
          all_goals exact runAdviceWalk_sound I rest v 0 hv hreach hacc

private theorem runAdviceWalk_replicate_true (I : USTCONInstance) (v : ℕ) (hvt : v ≠ I.t.val) :
    ∀ (k p : ℕ) (rest : List Bool),
      runAdviceWalk I v p (List.replicate k true ++ rest) = runAdviceWalk I v (p + k) rest
  | 0, p, rest => by simp
  | k + 1, p, rest => by
    rw [List.replicate_succ, List.cons_append]
    conv_lhs => unfold runAdviceWalk
    simp only [hvt, ↓reduceIte]
    rw [runAdviceWalk_replicate_true I v hvt k (p + 1) rest, Nat.add_right_comm, Nat.add_assoc]

private theorem runAdviceWalk_complete_of_walkAt (I : USTCONInstance) {d : ℕ} (hd : I.n ≤ d)
    (pad : List Bool) :
    ∀ (σ : List (Fin d)) (v : Fin I.n),
      (∃ i ≤ σ.length, (I.toRotationMap d hd).walkAt (v,
          fun j : Fin σ.length => σ[j.val]) i = I.t) →
      runAdviceWalk I v.val 0 (encodePortSeq σ ++ pad) = true
  | [], v, ⟨i, hi, hit⟩ => by
    obtain rfl : i = 0 := by simp at hi; omega
    unfold runAdviceWalk
    simp [show v = I.t from hit]
  | q :: tl, v, ⟨i, hi, hit⟩ => by
    by_cases hvt : v.val = I.t.val
    · unfold runAdviceWalk
      simp [hvt]
    · cases i with
      | zero => exact absurd (congrArg Fin.val hit) hvt
      | succ i =>
        rw [show (fun j : Fin (q :: tl).length => (q :: tl)[j.val]) =
              Fin.cons q (fun j : Fin tl.length => tl[j.val]) from
              funext (Fin.cases rfl fun _ => rfl),
          (I.toRotationMap d hd).walkAt_cons_succ] at hit
        simp only [encodePortSeq, List.flatMap_cons, List.append_assoc]
        rw [runAdviceWalk_replicate_true I v.val hvt q.val 0, Nat.zero_add]
        conv_lhs => unfold runAdviceWalk
        simp only [hvt, ↓reduceIte, List.cons_append]
        rw [show (if hp : q.val < I.n then if hv : v.val < I.n then
              if I.adj ⟨v.val, hv⟩ ⟨q.val, hp⟩ then q.val else v.val else v.val else v.val) =
              ((I.toRotationMap d hd).neighbor v q).val by
            rw [USTCONInstance.neighbor_toRotationMap]
            split_ifs <;> simp_all]
        exact runAdviceWalk_complete_of_walkAt I hd pad tl _ ⟨i, by simp at hi; omega, hit⟩

/-- Non-uniform UTS advice string at input bit-length `m`, padded with `false` to exact length
`utsAdviceLen m`. -/
private noncomputable def utsAdvice (m : ℕ) : List Bool :=
  let d := utsDeg m
  let σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
  encodePortSeq σ ++ List.replicate (utsAdviceLen m - (encodePortSeq σ).length) false

private theorem length_utsAdvice (m : ℕ) : (utsAdvice m).length = utsAdviceLen m := by
  dsimp only [utsAdvice]
  set d := utsDeg m
  set σ := Classical.choose (exists_componentUniversalTraversalSequence d d)
  have hspec := Classical.choose_spec (exists_componentUniversalTraversalSequence d d)
  have hlen_enc : ∀ τ : List (Fin d), (encodePortSeq τ).length ≤ τ.length * d := fun τ => by
    induction τ with
    | nil => simp [encodePortSeq]
    | cons p tl ih =>
      have := p.isLt
      simp only [encodePortSeq, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, Nat.add_mul, one_mul] at ih ⊢; omega
  have hlen_le : (encodePortSeq σ).length ≤ utsAdviceLen m :=
    (hlen_enc σ).trans
      ((Nat.mul_le_mul_right d hspec.1).trans_eq (by simp only [utsAdviceLen]; ring))
  simp only [List.length_append, List.length_replicate]; omega

private theorem mem_USTCON_iff_runAdviceWalk_utsAdvice (I : USTCONInstance) :
    I ∈ USTCON ↔ runAdviceWalk I I.s.val 0 (utsAdvice I.encode.length) = true := by
  refine ⟨fun hI => ?_, runAdviceWalk_sound I _ I.s.val 0 I.s.isLt (.refl I.s)⟩
  set m := I.encode.length
  set d := utsDeg m
  have hspec := Classical.choose_spec (exists_componentUniversalTraversalSequence d d)
  have hlen : I.encode.length = I.n + I.s + I.t + 3 + I.n * I.n := I.toSTCONInstance.length_encode
  have hnd : I.n ≤ d := (Nat.le_sqrt.mpr (by omega)).trans (Nat.le_add_right _ 2)
  exact runAdviceWalk_complete_of_walkAt I hnd _ _ I.s
    ((I.mem_USTCON_iff_exists_walkAt_of_componentUTS hnd
      fun k hk => hspec.2 k (hk.trans hnd)).mp hI)

/-! ### Part 2: Deterministic log-space counter program verifier for `(adv, x)` -/

/-- The decider language evaluated by `utsWalkProgram`: `true` iff `p.2 = encUSTCON I` for a
`USTCONInstance` `I` on which `runAdviceWalk I I.s 0 p.1 = true`. -/
private noncomputable def utsDecider (p : List Bool × List Bool) : Bool :=
  Function.extend encUSTCON (fun I => runAdviceWalk I I.s.val 0 p.1) (fun _ => false) p.2

private theorem utsDecider_encUSTCON (adv : List Bool) (I : USTCONInstance) :
    utsDecider (adv, encUSTCON I) = runAdviceWalk I I.s.val 0 adv :=
  Function.Injective.extend_apply encUSTCON.injective _ _ I

private theorem utsDecider_of_not_encUSTCON (adv x : List Bool)
    (h : ¬ ∃ I : USTCONInstance, x = encUSTCON I) :
    utsDecider (adv, x) = false :=
  Function.extend_apply' _ _ _ fun ⟨I, hI⟩ => h ⟨I, hI.symm⟩

private def xOffExpr : Expr :=
  add (mul (const 2) (reg 0)) (const 1)

private def matEntryExpr (a b : Expr) : Expr :=
  add (reg 7) (add (mul a (reg 1)) b)

/-- Eight-register deterministic log-space counter program deciding `utsDecider` on
`encProd encBits encBits (adv, x) = delimit adv ++ x`.
Registers: `0 = advLen`, `1 = n`, `2 = s`, `3 = t`, `4 = u / v`, `5 = w / j`, `6 = p`, `7 = hdr`. -/
private def utsWalkProgram : CounterProgram where
  code :=
    [read (mul (const 2) (reg 0)) 1 2 35,
     assign 0 (add (reg 0) (const 1)) 0,
     read (add xOffExpr (reg 1)) 3 4 35,
     assign 1 (add (reg 1) (const 1)) 2,
     lt (const 0) (reg 1) 5 35,
     read (add (add xOffExpr (add (reg 1) (const 1))) (reg 2)) 6 7 35,
     assign 2 (add (reg 2) (const 1)) 5,
     lt (reg 2) (reg 1) 8 35,
     read (add (add xOffExpr (add (add (reg 1) (reg 2)) (const 2))) (reg 3)) 9 10 35,
     assign 3 (add (reg 3) (const 1)) 8,
     lt (reg 3) (reg 1) 11 35,
     assign 7 (add xOffExpr (add (add (add (reg 1) (reg 2)) (reg 3)) (const 3))) 12,
     lt (reg 4) (reg 1) 13 21,
     assign 5 (const 0) 14,
     lt (reg 5) (reg 1) 15 20,
     read (matEntryExpr (reg 4) (reg 5)) 16 18 35,
     lt (const 0) (eqB (reg 4) (reg 5)) 35 17,
     read (matEntryExpr (reg 5) (reg 4)) 19 35 35,
     read (matEntryExpr (reg 5) (reg 4)) 35 19 35,
     assign 5 (add (reg 5) (const 1)) 14,
     assign 4 (add (reg 4) (const 1)) 12,
     read (add (reg 7) (mul (reg 1) (reg 1))) 35 35 22,
     assign 4 (reg 2) 23,
     assign 5 (const 0) 24,
     assign 6 (const 0) 25,
     lt (const 0) (eqB (reg 4) (reg 3)) 34 26,
     lt (reg 5) (reg 0) 27 35,
     read (add (mul (const 2) (reg 5)) (const 1)) 28 29 35,
     assign 6 (add (reg 6) (const 1)) 33,
     lt (reg 6) (reg 1) 30 32,
     read (matEntryExpr (reg 4) (reg 6)) 31 32 32,
     assign 4 (reg 6) 32,
     assign 6 (const 0) 33,
     assign 5 (add (reg 5) (const 1)) 25,
     accept,
     reject]
  registers := 8

section ProgramVerification

/-- Validated header fields parsed from the unary prefix `1^n 0 1^s 0 1^t 0` of `x`. -/
private structure ParsedHeader (x : List Bool) (n s t : ℕ) : Prop where
  n_pos : 0 < n
  s_lt : s < n
  t_lt : t < n
  n_bits : ∀ i ≤ n, x[i]? = some (decide (i < n))
  s_bits : ∀ i ≤ s, x[n + 1 + i]? = some (decide (i < s))
  t_bits : ∀ i ≤ t, x[n + s + 2 + i]? = some (decide (i < t))
  fields_eq : ∀ I : USTCONInstance, x = encUSTCON I → I.n = n ∧ I.s.val = s ∧ I.t.val = t

/-- Symmetric, loopless adjacency-matrix cell validity at `(u, w)` inside `x`. -/
private def MatrixCellValid (x : List Bool) (n s t u w : ℕ) : Prop :=
  ∃ b : Bool, x[n + s + t + 3 + (u * n + w)]? = some b ∧
    (b = true → u ≠ w) ∧ x[n + s + t + 3 + (w * n + u)]? = some b

/-- Phase 1: scanning `delimit adv` leaves `reg 0 = adv.length` at label `2`. -/
private theorem reaches_scanFrame (adv x : List Bool) {B : ℕ} (hB : adv.length ≤ B)
    (k : ℕ) (hk : k ≤ adv.length) :
    utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
      ⟨0, [k, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩ := by
  by_cases hlt : k < adv.length
  · cp_step [(getElem?_delimit_append adv x hlt).1]
    cp_step
    exact reaches_scanFrame adv x hB (k + 1) hlt
  · obtain rfl : k = adv.length := by omega
    cp_step [getElem?_delimit_append_length]
termination_by adv.length - k

/-- Scan one unary header field at `(c, c + 1)` and run its range-check `lt` instruction at
`c + 2`, either reaching `c + 3` with the validated value or rejecting at `35`. -/
private theorem reaches_scanAndCheckField (adv x : List Bool) {B c r off : ℕ}
    {e lhs rhs : Expr} {P : ℕ → Prop} (field : USTCONInstance → ℕ)
    (hread : utsWalkProgram.instr c = read e (c + 1) (c + 2) 35)
    (hinc : utsWalkProgram.instr (c + 1) = assign r (add (reg r) (const 1)) c)
    (hlt_instr : utsWalkProgram.instr (c + 2) = lt lhs rhs (c + 3) 35)
    (regs : ℕ → List ℕ)
    (hset : ∀ k, (regs k).set r ((regs k).getD r 0 + 1) = regs (k + 1))
    (heval : ∀ k, e.eval (regs k) = 2 * adv.length + 1 + (off + k))
    (hcheck : ∀ k, lhs.eval (regs k) < rhs.eval (regs k) ↔ P k)
    (hbound : ∀ k ≤ x.length, ∀ rv ∈ regs k, rv ≤ B)
    (hspec : ∀ I : USTCONInstance, x = encUSTCON I →
      P (field I) ∧ ∀ i ≤ field I, x[off + i]? = some (decide (i < field I)))
    (k : ℕ) (hk : k ≤ x.length) (hpre : ∀ i < k, x[off + i]? = some true) :
    (∃ m, P m ∧ off + m < x.length ∧
          (∀ i ≤ m, x[off + i]? = some (decide (i < m))) ∧
          (∀ I : USTCONInstance, x = encUSTCON I → field I = m) ∧
          utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
            ⟨c, regs k⟩ ⟨c + 3, regs m⟩) ∨
    ((¬ ∃ I : USTCONInstance, x = encUSTCON I) ∧
      ∃ regs', (∀ rv ∈ regs', rv ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨c, regs k⟩ ⟨35, regs'⟩) := by
  have hbk := hbound k hk
  by_cases hlt : off + k < x.length
  · cases hb : x[off + k] with
    | false =>
      have hfl : x[off + k]? = some false := by rw [List.getElem?_eq_getElem hlt, hb]
      have heq : ∀ I, x = encUSTCON I → field I = k := fun I hI => by
        have hbits := (hspec I hI).2
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · exact absurd ((hpre _ h1).symm.trans (hbits _ le_rfl)) (by simp)
        · exact absurd (hfl.symm.trans (hbits k h2.le)) (by simp [h2])
      by_cases hPk : P k
      · refine Or.inl ⟨k, hPk, hlt, fun i hi =>
          (lt_or_eq_of_le hi).elim (fun h => by simpa [h] using hpre i h)
            (fun h => by simpa [h] using hfl), heq, ?_⟩
        cp_step [heval k, getElem?_delimit_append_boundary, hfl]
        cp_step [↓hcheck k, hPk]
      · refine Or.inr ⟨fun ⟨I, hI⟩ => hPk (heq I hI ▸ (hspec I hI).1), regs k, hbk, ?_⟩
        cp_step [heval k, getElem?_delimit_append_boundary, hfl]
        cp_step [↓hcheck k, hPk]
    | true =>
      have htr : x[off + k]? = some true := by rw [List.getElem?_eq_getElem hlt, hb]
      have hstep : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨c, regs k⟩ ⟨c, regs (k + 1)⟩ := by
        cp_step [heval k, getElem?_delimit_append_boundary, htr]
        cp_step [hset k]
      exact (reaches_scanAndCheckField adv x field hread hinc hlt_instr regs hset heval hcheck
          hbound hspec (k + 1) (by omega)
          fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hpre i) (· ▸ htr)).imp
        (fun ⟨m, h1, h2, h3, h4, hr⟩ => ⟨m, h1, h2, h3, h4, hstep.trans hr⟩)
        (fun ⟨h1, r', h2, hr⟩ => ⟨h1, r', h2, hstep.trans hr⟩)
  · have hnone : x[off + k]? = none := List.getElem?_eq_none (by omega)
    refine Or.inr ⟨fun ⟨I, hI⟩ => ?_, regs k, hbk, ?_⟩
    · have hbits := (hspec I hI).2
      by_cases hle : k ≤ field I
      · exact absurd (hnone.symm.trans (hbits k hle)) (by simp)
      · exact absurd ((hpre _ (by omega)).symm.trans (hbits _ le_rfl)) (by simp)
    · cp_step [heval k, getElem?_delimit_append_boundary, hnone]
termination_by x.length - (off + k)

private theorem length_encUSTCON (I : USTCONInstance) :
    (encUSTCON I).length = I.n + I.s + I.t + 3 + I.n * I.n :=
  I.toSTCONInstance.length_encode

private theorem getElem?_encUSTCON_n (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.n) :
    (encUSTCON I)[i]? = some (decide (i < I.n)) :=
  I.toSTCONInstance.getElem?_encode_n hi

private theorem getElem?_encUSTCON_s (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.s) :
    (encUSTCON I)[I.n + 1 + i]? = some (decide (i < I.s)) :=
  I.toSTCONInstance.getElem?_encode_s hi

private theorem getElem?_encUSTCON_t (I : USTCONInstance) {i : ℕ} (hi : i ≤ I.t) :
    (encUSTCON I)[I.n + I.s + 2 + i]? = some (decide (i < I.t)) := by
  have h : (encUSTCON I)[I.n + 1 + I.s + 1 + i]? = some (decide (i < I.t)) :=
    I.toSTCONInstance.getElem?_encode_t hi
  rwa [show I.n + 1 + I.s + 1 + i = I.n + I.s + 2 + i by omega] at h

private theorem getElem?_encUSTCON_matrix (I : USTCONInstance) {u v : ℕ}
    (hu : u < I.n) (hv : v < I.n) :
    (encUSTCON I)[I.n + I.s + I.t + 3 + (u * I.n + v)]? = some (I.adj ⟨u, hu⟩ ⟨v, hv⟩) :=
  I.toSTCONInstance.getElem?_encode_matrix hu hv

/-- Phase 2: parsing and range-checking the unary header `(n, s, t)` from label `2`. -/
private theorem reaches_parseHeader (adv x : List Bool) {B : ℕ}
    (hadv_le : adv.length ≤ B) (hx_le : 2 * adv.length + 1 + x.length ≤ B) :
    (∃ n s t, ParsedHeader x n s t ∧ n + s + t + 3 ≤ x.length + 1 ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩
          ⟨12, [adv.length, n, s, t, 0, 0, 0, 2 * adv.length + 1 + (n + s + t + 3)]⟩) ∨
    ((¬ ∃ I : USTCONInstance, x = encUSTCON I) ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨35, regs⟩) := by
  have hb8 (a b c : ℕ) (ha : a ≤ x.length) (hb : b ≤ x.length) (hc : c ≤ x.length) :
      ∀ r ∈ [adv.length, a, b, c, 0, 0, 0, 0], r ≤ B := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases reaches_scanAndCheckField adv x (B := B) (c := 2) (r := 1) (off := 0)
      (P := (0 < ·)) (·.n) rfl rfl rfl (fun k => [adv.length, k, 0, 0, 0, 0, 0, 0])
      (fun _ => by simp) (fun _ => by simp [xOffExpr]) (fun _ => by simp)
      (fun k hk => hb8 k 0 0 hk (Nat.zero_le _) (Nat.zero_le _))
      (fun I hI => hI ▸ ⟨I.n_pos, fun i hi => by simpa using getElem?_encUSTCON_n I hi⟩)
      0 (Nat.zero_le _) (by simp) with
    ⟨n, hn_pos, hn_lt, hn_bits, hIn_eq, hreachN⟩ | hrej
  · simp only [Nat.zero_add] at hn_bits
    rcases reaches_scanAndCheckField adv x (B := B) (c := 5) (r := 2) (off := n + 1)
        (P := (· < n)) (·.s.val) rfl rfl rfl (fun k => [adv.length, n, k, 0, 0, 0, 0, 0])
        (fun _ => by simp) (fun _ => by simp [xOffExpr]; omega) (fun _ => by simp)
        (fun k hk => hb8 n k 0 (by omega) hk (Nat.zero_le _))
        (fun I hI => hI ▸ ⟨hIn_eq I hI ▸ I.s.isLt, fun i hi => by
          simpa [hIn_eq I hI] using getElem?_encUSTCON_s I hi⟩)
        0 (Nat.zero_le _) (by simp) with
      ⟨s, hs_lt, hs_len, hs_bits, hIs_eq, hreachS⟩ | ⟨hnot, regs, hregs, hreachS⟩
    · rcases reaches_scanAndCheckField adv x (B := B) (c := 8) (r := 3) (off := n + s + 2)
          (P := (· < n)) (·.t.val) rfl rfl rfl (fun k => [adv.length, n, s, k, 0, 0, 0, 0])
          (fun _ => by simp) (fun _ => by simp [xOffExpr]; omega) (fun _ => by simp)
          (fun k hk => hb8 n s k (by omega) (by omega) hk)
          (fun I hI => hI ▸ ⟨hIn_eq I hI ▸ I.t.isLt, fun i hi => by
            simpa [hIn_eq I hI, hIs_eq I hI] using getElem?_encUSTCON_t I hi⟩)
          0 (Nat.zero_le _) (by simp) with
        ⟨t, ht_lt, ht_len, ht_bits, hIt_eq, hreachT⟩ | ⟨hnot, regs, hregs, hreachT⟩
      · refine Or.inl ⟨n, s, t,
          ⟨hn_pos, hs_lt, ht_lt, hn_bits, hs_bits, ht_bits,
            fun I hI => ⟨hIn_eq I hI, hIs_eq I hI, hIt_eq I hI⟩⟩,
          by omega, ((hreachN.trans hreachS).trans hreachT).trans ?_⟩
        cp_step [xOffExpr, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · exact Or.inr ⟨hnot, regs, hregs, (hreachN.trans hreachS).trans hreachT⟩
    · exact Or.inr ⟨hnot, regs, hregs, hreachN.trans hreachS⟩
  · exact Or.inr hrej

/-- Phase 3 single-cell check at `(u, w)` from label `14`: advances to `w + 1` iff valid, else
rejects at `35`. -/
private theorem reaches_checkCell (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B)
    {u w : ℕ} (hu : u < n) (hw : w < n) :
    (MatrixCellValid x n s t u w ∧
      utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩
        ⟨14, [adv.length, n, s, t, u, w + 1, 0, hdr]⟩) ∨
    (¬ MatrixCellValid x n s t u w ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨35, regs⟩) := by
  have hb : ∀ r ∈ [adv.length, n, s, t, u, w, 0, hdr], r ≤ B := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h1 : hdr + (u * n + w) = 2 * adv.length + 1 + (n + s + t + 3 + (u * n + w)) := by omega
  have h2 : hdr + (w * n + u) = 2 * adv.length + 1 + (n + s + t + 3 + (w * n + u)) := by omega
  cases hx1 : x[n + s + t + 3 + (u * n + w)]? with
  | none =>
    refine Or.inr ⟨fun ⟨_, h, _⟩ => by simp [hx1] at h, _, hb, ?_⟩
    cp_step
    cp_step [matEntryExpr, h1, getElem?_delimit_append_boundary, hx1]
  | some b =>
    by_cases hdiag : b = true ∧ u = w
    · obtain ⟨rfl, rfl⟩ := hdiag
      refine Or.inr ⟨fun ⟨_, h1', hne, _⟩ => hne (by simp_all) rfl, _, hb, ?_⟩
      cp_step
      cp_step [matEntryExpr, h1, getElem?_delimit_append_boundary, hx1]
      cp_step [eval_eqB, decide_true, Bool.toNat_true]
    · have hne : b = true → u ≠ w := fun hb' huw => hdiag ⟨hb', huw⟩
      have hmid : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩
          ⟨if x[n + s + t + 3 + (w * n + u)]? = some b then 19 else 35,
            [adv.length, n, s, t, u, w, 0, hdr]⟩ := by
        cp_step
        cases b <;> cp_step [matEntryExpr, h1, getElem?_delimit_append_boundary, hx1]
        on_goal 2 => cp_step [eval_eqB, hne rfl, decide_false, Bool.toNat_false]
        all_goals cases hx2 : x[n + s + t + 3 + (w * n + u)]? with
          | none =>
            cp_step [matEntryExpr, h2, getElem?_delimit_append_boundary, hx2, reduceCtorEq]
          | some b2 =>
            cases b2 <;> cp_step [matEntryExpr, h2, getElem?_delimit_append_boundary, hx2,
              Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true]
      by_cases hsym : x[n + s + t + 3 + (w * n + u)]? = some b
      · rw [ite_eq_left hsym] at hmid
        refine Or.inl ⟨⟨b, hx1, hne, hsym⟩, hmid.trans ?_⟩
        cp_step
      · rw [ite_eq_right hsym] at hmid
        exact Or.inr ⟨fun ⟨_, h1', _, h2'⟩ => by simp_all, _, hb, hmid⟩

/-- Phase 3 inner loop: validates row `u` across columns `w, …, n - 1`. -/
private theorem reaches_checkRow (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B) (u : ℕ) (hu : u < n)
    (w : ℕ) (hw : w ≤ n) (hpre : ∀ w' < w, MatrixCellValid x n s t u w') :
    ((∀ w' < n, MatrixCellValid x n s t u w') ∧
      utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩
        ⟨20, [adv.length, n, s, t, u, n, 0, hdr]⟩) ∨
    ((¬ ∀ w' < n, MatrixCellValid x n s t u w') ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨14, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨35, regs⟩) := by
  by_cases hw_lt : w < n
  · rcases reaches_checkCell adv x hhdr hB hu hw_lt with
      ⟨hcell, hstep⟩ | ⟨hncell, regs, hregs, hstep⟩
    · exact (reaches_checkRow adv x hhdr hB u hu (w + 1) hw_lt fun w' hw' =>
          (Nat.lt_succ_iff_lt_or_eq.mp hw').elim (hpre w') (· ▸ hcell)).imp
        (fun ⟨h, hr⟩ => ⟨h, hstep.trans hr⟩)
        (fun ⟨h, r, hb, hr⟩ => ⟨h, r, hb, hstep.trans hr⟩)
    · exact Or.inr ⟨fun hall => hncell (hall w hw_lt), regs, hregs, hstep⟩
  · obtain rfl : w = n := by omega
    refine Or.inl ⟨hpre, ?_⟩
    cp_step
termination_by n - w

/-- Phase 3 outer loop: validates rows `u, …, n - 1` of the adjacency matrix. -/
private theorem reaches_checkMatrix (adv x : List Bool) {n s t hdr B : ℕ}
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B)
    (u w : ℕ) (hu : u ≤ n) (hw : w ≤ n)
    (hpre : ∀ u' < u, ∀ w' < n, MatrixCellValid x n s t u' w') :
    ((∀ u' < n, ∀ w' < n, MatrixCellValid x n s t u' w') ∧
      ∃ w', w' ≤ n ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨12, [adv.length, n, s, t, u, w, 0, hdr]⟩
          ⟨21, [adv.length, n, s, t, n, w', 0, hdr]⟩) ∨
    ((¬ ∀ u' < n, ∀ w' < n, MatrixCellValid x n s t u' w') ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨12, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨35, regs⟩) := by
  by_cases hu_lt : u < n
  · have hstep12 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨12, [adv.length, n, s, t, u, w, 0, hdr]⟩ ⟨14, [adv.length, n, s, t, u, 0, 0, hdr]⟩ := by
      iterate 2 cp_step
    rcases reaches_checkRow adv x hhdr hB u hu_lt 0 (Nat.zero_le _) (by simp) with
      ⟨hrow, hreach_row⟩ | ⟨hnrow, regs, hregs, hreach_row⟩
    · have hstep20 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨20, [adv.length, n, s, t, u, n, 0, hdr]⟩
          ⟨12, [adv.length, n, s, t, u + 1, n, 0, hdr]⟩ := by
        cp_step
      exact (reaches_checkMatrix adv x hhdr hB (u + 1) n hu_lt le_rfl fun u' hu' =>
          (Nat.lt_succ_iff_lt_or_eq.mp hu').elim (hpre u') (· ▸ hrow)).imp
        (fun ⟨h, w', hw', hr⟩ => ⟨h, w', hw', (hstep12.trans hreach_row).trans (hstep20.trans hr)⟩)
        (fun ⟨h, r, hb, hr⟩ => ⟨h, r, hb, (hstep12.trans hreach_row).trans (hstep20.trans hr)⟩)
    · exact Or.inr ⟨fun hall => hnrow (hall u hu_lt), regs, hregs, hstep12.trans hreach_row⟩
  · obtain rfl : u = n := by omega
    refine Or.inl ⟨hpre, w, hw, ?_⟩
    cp_step
termination_by n - u

/-- Reconstructing `I : USTCONInstance` from a bitstring `x` that passed Phases 2–3. -/
private theorem eq_encUSTCON_of_valid {x : List Bool} {n s t : ℕ}
    (hh : ParsedHeader x n s t)
    (hmat : ∀ u < n, ∀ w < n, MatrixCellValid x n s t u w)
    (hend : x[n + s + t + 3 + n * n]? = none) :
    ∃ I : USTCONInstance, x = encUSTCON I ∧ I.n = n ∧ I.s.val = s ∧ I.t.val = t := by
  let adj : Fin n → Fin n → Bool := fun a b => x.getD (n + s + t + 3 + (a.val * n + b.val)) false
  have hadj_get (a b : Fin n) : x[n + s + t + 3 + (a.val * n + b.val)]? = some (adj a b) := by
    obtain ⟨bit, hbit, -⟩ := hmat a.val a.isLt b.val b.isLt
    simp only [adj, List.getD_eq_getElem?_getD, hbit, Option.getD_some]
  have hsymm (a b : Fin n) : adj a b = adj b a := by
    obtain ⟨bit, h1, -, h2⟩ := hmat a.val a.isLt b.val b.isLt
    simp only [adj, List.getD_eq_getElem?_getD, h1, h2]
  have hloop (a : Fin n) : adj a a = false := by
    obtain ⟨bit, h1, hne, -⟩ := hmat a.val a.isLt a.val a.isLt
    simpa only [adj, List.getD_eq_getElem?_getD, h1, Option.getD_some] using
      Bool.eq_false_iff.mpr fun ht => hne ht rfl
  let I : USTCONInstance := ⟨n, adj, hsymm, hloop, ⟨s, hh.s_lt⟩, ⟨t, hh.t_lt⟩⟩
  refine ⟨I, List.ext_getElem? fun i => ?_, rfl, rfl, rfl⟩
  by_cases h1 : i ≤ n
  · rw [hh.n_bits i h1, getElem?_encUSTCON_n I h1]
  · by_cases h2 : i ≤ n + 1 + s
    · rw [show i = n + 1 + (i - (n + 1)) by omega, hh.s_bits _ (by omega),
        getElem?_encUSTCON_s I (by dsimp [I]; omega)]
    · by_cases h3 : i ≤ n + s + 2 + t
      · rw [show i = n + s + 2 + (i - (n + s + 2)) by omega, hh.t_bits _ (by omega),
          getElem?_encUSTCON_t I (by dsimp [I]; omega)]
      · by_cases h4 : i < n + s + t + 3 + n * n
        · set k := i - (n + s + t + 3)
          have hq : k / n < n := Nat.div_lt_of_lt_mul (by omega)
          have hr : k % n < n := Nat.mod_lt _ hh.n_pos
          have := Nat.div_add_mod' k n
          rw [show i = n + s + t + 3 + (k / n * n + k % n) by omega,
            hadj_get ⟨_, hq⟩ ⟨_, hr⟩, getElem?_encUSTCON_matrix I hq hr]
        · have hle := List.getElem?_eq_none_iff.mp hend
          rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none ((length_encUSTCON I).trans_le (le_of_not_gt h4))]

/-- Phase 3 wrapper: validates the matrix and trailing boundary from label `12`, reconstructing `I`
at label `25` or rejecting at label `35`. -/
private theorem reaches_validateBody (adv x : List Bool) {n s t hdr B : ℕ}
    (hh : ParsedHeader x n s t)
    (hhdr : hdr = 2 * adv.length + 1 + (n + s + t + 3))
    (hB : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B) :
    (∃ I : USTCONInstance, x = encUSTCON I ∧ I.n = n ∧ I.s.val = s ∧ I.t.val = t ∧
      utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
        ⟨12, [adv.length, n, s, t, 0, 0, 0, hdr]⟩
        ⟨25, [adv.length, n, s, t, s, 0, 0, hdr]⟩) ∨
    ((¬ ∃ I : USTCONInstance, x = encUSTCON I) ∧
      ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
        utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
          ⟨12, [adv.length, n, s, t, 0, 0, 0, hdr]⟩ ⟨35, regs⟩) := by
  rcases reaches_checkMatrix adv x hhdr hB 0 0 (Nat.zero_le _) (Nat.zero_le _) (by simp) with
    ⟨hmat, w', hw', hreachM⟩ | ⟨hnmat, regs, hregs, hreachM⟩
  · have hb21 : ∀ r ∈ [adv.length, n, s, t, n, w', 0, hdr], r ≤ B := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hend_idx : hdr + n * n = 2 * adv.length + 1 + (n + s + t + 3 + n * n) := by omega
    cases hend : x[n + s + t + 3 + n * n]? with
    | none =>
      obtain ⟨I, hIx, hIn, hIs, hIt⟩ := eq_encUSTCON_of_valid hh hmat hend
      refine Or.inl ⟨I, hIx, hIn, hIs, hIt, hreachM.trans ?_⟩
      cp_step [hend_idx, getElem?_delimit_append_boundary, hend]
      iterate 3 cp_step
    | some bit =>
      refine Or.inr ⟨?_, _, hb21, hreachM.trans ?_⟩
      · rintro ⟨I, rfl⟩
        obtain ⟨hIn, hIs, hIt⟩ := hh.fields_eq I rfl
        have hlen : (encUSTCON I).length = n + s + t + 3 + n * n := by
          simpa only [hIn, hIs, hIt] using length_encUSTCON I
        simp [List.getElem?_eq_none hlen.le] at hend
      · cp_step [hend_idx, getElem?_delimit_append_boundary, hend]
        cases bit <;> exact Reaches.refl _
  · refine Or.inr ⟨?_, regs, hregs, hreachM⟩
    rintro ⟨I, rfl⟩
    obtain ⟨hIn, hIs, hIt⟩ := hh.fields_eq I rfl
    refine hnmat fun u hu v hv => ⟨I.adj ⟨u, by omega⟩ ⟨v, by omega⟩,
      by simpa only [hIn, hIs, hIt] using getElem?_encUSTCON_matrix I (by omega) (by omega),
      fun ht huv => ?_, ?_⟩
    · subst huv
      simp [I.loopless] at ht
    · rw [I.symm]
      simpa only [hIn, hIs, hIt] using getElem?_encUSTCON_matrix I (by omega) (by omega)

/-- Phase 4 single advice-bit transition from label `25` when `v ≠ I.t` and `j < adv.length`. -/
private theorem reaches_walkStep (adv : List Bool) (I : USTCONInstance) {B : ℕ}
    (hB : adv.length ≤ B ∧ I.n ≤ B ∧ (I.s : ℕ) ≤ B ∧ (I.t : ℕ) ≤ B ∧
      2 * adv.length + 1 + (I.n + I.s + I.t + 3) ≤ B)
    {j v p : ℕ} (hj : j < adv.length) (hv : v < I.n) (hp : p ≤ j) (hvt : v ≠ I.t.val) :
    ∃ v' p', v' < I.n ∧ p' ≤ j + 1 ∧
      runAdviceWalk I v p (adv.drop j) = runAdviceWalk I v' p' (adv.drop (j + 1)) ∧
      utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
        ⟨25, [adv.length, I.n, I.s, I.t, v, j, p, 2 * adv.length + 1 + (I.n + I.s + I.t + 3)]⟩
        ⟨25, [adv.length, I.n, I.s, I.t, v', j + 1, p',
          2 * adv.length + 1 + (I.n + I.s + I.t + 3)]⟩ := by
  set hdr := 2 * adv.length + 1 + (I.n + I.s + I.t + 3)
  have hdrop : adv.drop j = adv[j] :: adv.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hstep27 : utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
      ⟨25, [adv.length, I.n, I.s, I.t, v, j, p, hdr]⟩
      ⟨27, [adv.length, I.n, I.s, I.t, v, j, p, hdr]⟩ := by
    cp_step [eval_eqB, hvt]
    cp_step
  cases hbit : adv[j] with
  | true =>
    refine ⟨v, p + 1, hv, by omega, ?_, hstep27.trans ?_⟩
    · conv_lhs => unfold runAdviceWalk
      simp only [hvt, ↓reduceIte, hdrop, hbit]
    · cp_step [(getElem?_delimit_append adv (encUSTCON I) hj).2, hbit]
      iterate 2 cp_step
  | false =>
    let v' := if hpn : p < I.n then if I.adj ⟨v, hv⟩ ⟨p, hpn⟩ then p else v else v
    refine ⟨v', 0, ?_, Nat.zero_le _, ?_, hstep27.trans ?_⟩
    · dsimp only [v']
      split_ifs <;> assumption
    · conv_lhs => unfold runAdviceWalk
      simp only [hvt, ↓reduceIte, hdrop, hbit, hv, ↓reduceDIte, v']
    · cp_step [(getElem?_delimit_append adv (encUSTCON I) hj).2, hbit]
      by_cases hpn : p < I.n
      · have hmat_bit : (delimit adv ++ encUSTCON I)[hdr + (v * I.n + p)]? =
            some (I.adj ⟨v, hv⟩ ⟨p, hpn⟩) := by
          simpa only [show hdr + (v * I.n + p) =
            2 * adv.length + 1 + (I.n + I.s + I.t + 3 + (v * I.n + p)) by omega,
            getElem?_delimit_append_boundary] using getElem?_encUSTCON_matrix I hv hpn
        cp_step
        cases hadj : I.adj ⟨v, hv⟩ ⟨p, hpn⟩ <;>
          simp only [v', hpn, ↓reduceDIte, hadj, Bool.false_eq_true, ↓reduceIte] <;>
          cp_step [matEntryExpr, hmat_bit, hadj] <;>
          repeat cp_step
      · simp only [v', hpn, ↓reduceDIte]
        iterate 3 cp_step

/-- Phase 4: the walk loop from label `25` matches `runAdviceWalk I v p (adv.drop j)` exactly. -/
private theorem reaches_walkLoop (adv : List Bool) (I : USTCONInstance) {B : ℕ}
    (hB : adv.length ≤ B ∧ I.n ≤ B ∧ (I.s : ℕ) ≤ B ∧ (I.t : ℕ) ≤ B ∧
      2 * adv.length + 1 + (I.n + I.s + I.t + 3) ≤ B)
    (j v p : ℕ) (hj : j ≤ adv.length) (hv : v < I.n) (hp : p ≤ j) :
    ∃ regs, (∀ r ∈ regs, r ≤ B) ∧
      utsWalkProgram.Reaches (delimit adv ++ encUSTCON I) (utsWalkProgram.Running B)
        ⟨25, [adv.length, I.n, I.s, I.t, v, j, p, 2 * adv.length + 1 + (I.n + I.s + I.t + 3)]⟩
        ⟨if runAdviceWalk I v p (adv.drop j) then 34 else 35, regs⟩ := by
  set hdr := 2 * adv.length + 1 + (I.n + I.s + I.t + 3)
  by_cases hvt : v = I.t.val
  · refine ⟨[adv.length, I.n, I.s, I.t, v, j, p, hdr],
      by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
    unfold runAdviceWalk
    simp only [hvt, ↓reduceIte]
    cp_step [eval_eqB, hvt, decide_true, Bool.toNat_true]
  · by_cases hlt : j < adv.length
    · obtain ⟨v', p', hv', hp', hrun_eq, hstep⟩ := reaches_walkStep adv I hB hlt hv hp hvt
      obtain ⟨regs, hregs, hnext⟩ := reaches_walkLoop adv I hB (j + 1) v' p' hlt hv' hp'
      exact ⟨regs, hregs, hrun_eq.symm ▸ hstep.trans hnext⟩
    · obtain rfl : j = adv.length := by omega
      refine ⟨[adv.length, I.n, I.s, I.t, v, adv.length, p, hdr],
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
      unfold runAdviceWalk
      simp only [hvt, ↓reduceIte, List.drop_length]
      cp_step [eval_eqB, hvt]
      cp_step [Bool.false_eq_true]
termination_by adv.length - j

/-- Complete correctness proof of `utsWalkProgram`: on every pair `(adv, x)`, it halts with
`encBool (utsDecider (adv, x))`, keeping all 8 registers at most the encoded pair length + 1. -/
private theorem computableInLogSpace_utsDecider :
    ComputableInLogSpace utsDecider (encProd encBits encBits) encBool := by
  refine utsWalkProgram.computableInLogSpace_of_reaches 1 fun ⟨adv, x⟩ => ?_
  have hw_len := length_delimit_append adv x
  set B := ((delimit adv ++ x).length + 1) ^ 1
  have hB_eq : B = (delimit adv ++ x).length + 1 := pow_one _
  have hphase1 : utsWalkProgram.Reaches (delimit adv ++ x) (utsWalkProgram.Running B)
      utsWalkProgram.init ⟨2, [adv.length, 0, 0, 0, 0, 0, 0, 0]⟩ :=
    reaches_scanFrame adv x (by omega) 0 (Nat.zero_le _)
  rcases reaches_parseHeader adv x (B := B) (by omega) (by omega) with
    ⟨n, s, t, hh, hlen_hdr, hphase2⟩ | ⟨hnot, regs, hregs, hphase2⟩
  · set hdr := 2 * adv.length + 1 + (n + s + t + 3)
    have hB5 : adv.length ≤ B ∧ n ≤ B ∧ s ≤ B ∧ t ≤ B ∧ hdr ≤ B :=
      ⟨by omega, by omega, by omega, by omega, by omega⟩
    rcases reaches_validateBody adv x hh (rfl : hdr = _) hB5 with
      ⟨I, rfl, hIn, hIs, hIt, hphase3⟩ | ⟨hnot, regs, hregs, hphase3⟩
    · obtain ⟨regs, hregs, hwalk⟩ := reaches_walkLoop adv I
        ⟨hB5.1, by omega, by omega, by omega, by omega⟩ 0 I.s.val 0
        (Nat.zero_le _) I.s.isLt (Nat.zero_le _)
      simp only [List.drop_zero, hIn, hIs, hIt] at hwalk
      refine ⟨⟨_, regs⟩, (hphase1.trans (hphase2.trans hphase3)).trans hwalk, ?_, hregs⟩
      rw [utsDecider_encUSTCON, hIs]
      cases runAdviceWalk I s 0 adv <;> rfl
    · exact ⟨⟨35, regs⟩, hphase1.trans (hphase2.trans hphase3),
        congrArg (fun b => halt (encBool b)) (utsDecider_of_not_encUSTCON adv x hnot).symm, hregs⟩
  · exact ⟨⟨35, regs⟩, hphase1.trans hphase2,
      congrArg (fun b => halt (encBool b)) (utsDecider_of_not_encUSTCON adv x hnot).symm, hregs⟩

end ProgramVerification

/-! ### Part 3: Direct `USTCON ∈ L/poly` from Universal Traversal Sequences -/

/-- **Undirected `s`–`t` connectivity in `L/utsAdviceLen`** via polynomial-length Universal
Traversal Sequences [AleliunasEtAl1979], proved directly without Reingold's `USTCON ∈ L`. -/
theorem USTCON_mem_LWithAdvice_of_universalTraversal :
    encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen := by
  refine ⟨utsAdvice, length_utsAdvice, {p | utsDecider p = true},
    ⟨utsDecider, computableInLogSpace_utsDecider, fun _ => Iff.rfl⟩, fun x => ?_⟩
  change x ∈ encUSTCON '' USTCON ↔ utsDecider (utsAdvice x.length, x) = true
  by_cases hx : ∃ I : USTCONInstance, x = encUSTCON I
  · obtain ⟨I, rfl⟩ := hx
    rw [utsDecider_encUSTCON, encUSTCON.injective.mem_set_image]
    exact mem_USTCON_iff_runAdviceWalk_utsAdvice I
  · rw [utsDecider_of_not_encUSTCON _ _ hx]
    exact iff_of_false (fun ⟨I, _, h⟩ => hx ⟨I, h.symm⟩) (by decide)

/-- **Aleliunas–Karp–Lipton–Lovász–Rackoff Theorem (`USTCON ∈ L/poly`)** [AleliunasEtAl1979]:
the encoded undirected `s`–`t` connectivity language belongs to `L/poly`, proved directly from
polynomial-length Universal Traversal Sequences and a deterministic log-space traversal verifier
(independent of Reingold's `USTCON ∈ L`; general randomized log-space inclusions for `RL` and
`BPL` are tracked in #459). -/
theorem USTCON_image_mem_LPoly_of_universalTraversal :
    encUSTCON '' USTCON ∈ LPoly :=
  WithAdvice_subset_WithPolyAdvice polynomiallyBounded_utsAdviceLen
    USTCON_mem_LWithAdvice_of_universalTraversal

end Cslib.Complexity
