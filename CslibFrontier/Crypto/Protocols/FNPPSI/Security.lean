/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.FNPPSI
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Certified word-level client-message privacy for FNP private set intersection

Word-encoded client-message encryption for the Freedman–Nissim–Pinkas private set intersection
protocol ([FreedmanNissimPinkas2004]) instantiated with the strict-PPT Paillier encryption scheme
of `CslibFrontier.Crypto.Computational.Paillier` ([KatzLindell2020], Construction 15.11), together
with its uniform strict-PPT coefficient-hybrid reduction to single-message Paillier IND-CPA
([BonehShoup2023], Section 11.2, Attack Game 11.1 and Definition 11.2, pp. 436–437) and its
asymptotic client-message privacy theorem under Paillier IND-CPA and `DCR`
([KatzLindell2020], Theorem 15.13).

Given a polynomial client-set size bound `nX : ℕ → ℕ`, public key `pk` decoding to `N = ofBits pk`,
and a list of natural client elements `xs`, `fnpRootCoeffs N (nX n) xs` expands the root polynomial
`∏_{x ∈ xs} (T - x)` modulo `N` to a fixed-length list of `nX n + 1` residues below `N`.
`fnpWordClientMsg nX n pk xs` encrypts each coefficient independently using `Paillier.encrypt n pk`
and frames the resulting ciphertext list with `encList encBits`.

The word-level hybrid adversary `fnpWordHybridAdversary nX adv` samples a slot index uniformly from
`Fin (dyadicSize (nX n + 1))` using `ProbComp.sampleDyadicIndex (nX n + 1)` so that its random tape
is strictly bounded with zero approximation error, queries the single-message Paillier challenge
oracle on the pair of `slot`-th coefficients, encrypts the prefix from `xs₁` and suffix from `xs₀`
using `Paillier.encrypt`, splices in the challenge ciphertext, and forwards the framed list to
`adv.guess`. On every key pair and challenge bit, its IND-CPA experiment equals the fixed-modulus
typed reduction `fnpHybridAdversary` of `CslibFrontier.Crypto.Protocols.FNPPSI` instantiated with
the word Paillier encryption law and padding capacity `dyadicSize (nX n + 1)`, yielding the exact
advantage identity `advantage_fnpWordClientGame_eq`.

## Main definitions

* `Cslib.Crypto.Protocols.FNPPSI.fnpRootCoeffs`: polynomial-time expansion of the `nX + 1`
  coefficients of `∏_{x ∈ xs} (T - x)` modulo `N`.
* `Cslib.Crypto.Protocols.FNPPSI.fnpValidClientSets`: admissibility predicate for pairs of client
  sets of length at most `nX n` under a positive modulus.
* `Cslib.Crypto.Protocols.FNPPSI.fnpWordClientMsg`: word-encoded strict-PPT FNP client message.
* `Cslib.Crypto.Protocols.FNPPSI.fnpWordHybridAdversary`: uniform strict-PPT coefficient-hybrid
  reduction from FNP client-message privacy to single-message Paillier IND-CPA.

## Main results

* `Cslib.Crypto.Protocols.FNPPSI.fnpRootCoeffs_getElem_cast`: agreement of `fnpRootCoeffs` with the
  coefficients of `fnpRootPoly` over `ZMod N`.
* `Cslib.Crypto.Protocols.FNPPSI.computableInPolyTime_fnpRootCoeffs`,
  `Cslib.Crypto.Protocols.FNPPSI.isPPTOn_fnpWordClientMsg`,
  `Cslib.Crypto.Protocols.FNPPSI.isPPT_fnpWordHybridAdversary`: uniform polynomial-time and
  strict-PPT certificates.
* `Cslib.Crypto.Protocols.FNPPSI.decrypt_fnpWordClientMsg`: decrypting every coordinate of a
  supported word client message recovers the encoded root-polynomial coefficients.
* `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpWordClientGame_eq`: exact concrete hybrid identity
  with factor `dyadicSize (nX n + 1)`.
* `Cslib.Crypto.Protocols.FNPPSI.INDCPAOn.fnpWordClientPrivate`,
  `Cslib.Crypto.Protocols.FNPPSI.DCR.fnpWordClientPrivate`: asymptotic semi-honest client-message
  IND-CPA security under Paillier IND-CPA and under `DCR`.
* `Cslib.Crypto.Protocols.FNPPSI.exists_fnpWordHybridAdversary_choose_decomp`,
  `Cslib.Crypto.Protocols.FNPPSI.exists_fnpWordHybridAdversary_guess_decomp`: polynomial-time and
  strict-PPT distributional stage decompositions for `fnpWordHybridAdversary` (used for
  finite-control lifting).

## Scope and limitations

* These theorems formalize semi-honest client-message privacy (indistinguishability of the client's
  only message, which is the server's entire view) for the word-encoded FNP client algorithm. They
  do not establish full two-party semi-honest protocol security of [FreedmanNissimPinkas2004]:
  word-level server-response evaluation, certified simulator efficiency for server privacy,
  malicious-party security, and hashing-based balanced allocation remain open (#5293).
* `DCR.fnpWordClientPrivate` inherits the prime-size hypothesis `hsize` of
  `Cslib.Crypto.Paillier.DCR.indcpaOn_paillier` because `Paillier.encrypt` draws dyadic randomness
  with `unitOrOne` rather than exact uniform units.

## References

* [M. J. Freedman, K. Nissim, B. Pinkas, *Efficient Private Matching and Set
  Intersection*][FreedmanNissimPinkas2004].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Construction 15.11 and Theorem 15.13.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2, Attack Game 11.1 and Definition 11.2 (pp. 436–437).
-/

public section

namespace Cslib.Crypto.Protocols.FNPPSI

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Encryption

/-! ### Modular root-polynomial coefficients -/

/-- Expand `∏_{x ∈ xs} (T - x)` modulo `N` to its first `nX + 1` coefficients (constant term first),
reduced below `N`. When `N = 0`, return `nX + 1` zeros. -/
@[expose] def fnpRootCoeffs (N nX : ℕ) (xs : List ℕ) : List ℕ :=
  if N = 0 then
    List.replicate (nX + 1) 0
  else
    xs.foldl (fun cs x =>
      ((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N)
      ((1 % N) :: List.replicate nX 0)

private theorem fnpRootCoeffs_foldl_length (N : ℕ) (xs cs : List ℕ) :
    (xs.foldl (fun cs x =>
      ((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N) cs).length =
      cs.length := by
  induction xs generalizing cs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.length_map, List.length_zip, List.length_cons]
    omega

/-- `fnpRootCoeffs N nX xs` always returns exactly `nX + 1` coefficients. -/
@[simp] theorem fnpRootCoeffs_length (N nX : ℕ) (xs : List ℕ) :
    (fnpRootCoeffs N nX xs).length = nX + 1 := by
  unfold fnpRootCoeffs
  split_ifs
  · simp
  · rw [fnpRootCoeffs_foldl_length]
    simp

private theorem fnpRootCoeffs_foldl_lt {N : ℕ} (hN : 0 < N) (xs cs : List ℕ)
    (hcs : ∀ c ∈ cs, c < N) :
    ∀ c ∈ xs.foldl (fun cs x =>
      ((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N) cs, c < N := by
  induction xs generalizing cs with
  | nil => exact hcs
  | cons x xs ih =>
    refine ih _ fun c hc => ?_
    simp only [List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact Nat.mod_lt _ hN

/-- For every positive modulus `N`, every coefficient returned by `fnpRootCoeffs N nX xs` is
strictly below `N`. -/
theorem fnpRootCoeffs_lt {N : ℕ} (hN : 0 < N) (nX : ℕ) (xs : List ℕ) {c : ℕ}
    (hc : c ∈ fnpRootCoeffs N nX xs) : c < N := by
  simp only [fnpRootCoeffs, hN.ne', ↓reduceIte] at hc
  refine fnpRootCoeffs_foldl_lt hN xs _ (fun a ha => ?_) c hc
  simp only [List.mem_cons, List.mem_replicate] at ha
  rcases ha with rfl | ⟨_, rfl⟩
  · exact Nat.mod_lt 1 hN
  · exact hN

private theorem fnpRootCoeffs_step_cast {N : ℕ} [NeZero N] (cs : List ℕ)
    (P : Polynomial (ZMod N))
    (hP : ∀ i (hi : i < cs.length), (cs[i] : ZMod N) = P.coeff i) (x : ℕ)
    (i : ℕ) (hi : i < (((0 :: cs).zip cs).map fun p =>
      (p.1 + (N - x % N) % N * p.2) % N).length) :
    ((((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N)[i] : ZMod N) =
      (P * (Polynomial.X - Polynomial.C (x : ZMod N))).coeff i := by
  have hi' : i < cs.length := by
    simp only [List.length_map, List.length_zip, List.length_cons] at hi
    omega
  simp only [List.getElem_map, List.getElem_zip, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_sub_mod_eq_neg, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, Nat.cast_zero, zero_add, hP 0 hi',
      Polynomial.coeff_mul_X_zero, zero_sub]
    ring
  | succ j =>
    simp only [List.getElem_cons_succ, hP j (Nat.lt_of_succ_lt hi'), hP (j + 1) hi',
      Polynomial.coeff_mul_X]
    ring

private theorem fnpRootCoeffs_foldl_cast {N : ℕ} [NeZero N] (xs cs : List ℕ)
    (P : Polynomial (ZMod N))
    (hP : ∀ i (hi : i < cs.length), (cs[i] : ZMod N) = P.coeff i) (i : ℕ)
    (hi : i < (xs.foldl (fun cs x =>
      ((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N) cs).length) :
    ((xs.foldl (fun cs x =>
      ((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N) cs)[i] : ZMod N) =
      (P * ((xs.map (Nat.cast : ℕ → ZMod N)).map fun y => Polynomial.X - Polynomial.C y).prod).coeff
        i := by
  induction xs generalizing cs P with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
    exact hP i hi
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc] at hi ⊢
    exact ih _ (P * (Polynomial.X - Polynomial.C (x : ZMod N)))
      (fun j hj => fnpRootCoeffs_step_cast cs P hP x j hj) hi

/-- When the elements of `xs` represent distinct residues in `ZMod N`, the `nX + 1` coefficients
produced by `fnpRootCoeffs N nX xs` agree modulo `N` with the coefficients of `fnpRootPoly`. -/
theorem fnpRootCoeffs_getElem_cast {N : ℕ} [NeZero N] (nX : ℕ) (xs : List ℕ)
    (hnd : (xs.map (Nat.cast : ℕ → ZMod N)).Nodup) (i : ℕ) (hi : i < nX + 1) :
    ((fnpRootCoeffs N nX xs)[i]'(by rw [fnpRootCoeffs_length]; exact hi) : ZMod N) =
      (fnpRootPoly (xs.map (Nat.cast : ℕ → ZMod N)).toFinset).coeff i := by
  have hfold : ∀ j (hj : j < ((1 % N) :: List.replicate nX 0).length),
      ((((1 % N) :: List.replicate nX 0)[j] : ℕ) : ZMod N) = (1 : Polynomial (ZMod N)).coeff j := by
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, ZMod.natCast_mod, Nat.cast_one, Polynomial.coeff_one,
        ↓reduceIte]
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_replicate, Nat.cast_zero,
        Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
  have hprod : ((xs.map (Nat.cast : ℕ → ZMod N)).map fun y => Polynomial.X - Polynomial.C y).prod =
      fnpRootPoly (xs.map (Nat.cast : ℕ → ZMod N)).toFinset := by
    rw [fnpRootPoly, ← List.prod_toFinset _ hnd]
  have hne : N ≠ 0 := NeZero.ne N
  have hi' : i < (xs.foldl (fun cs x =>
      ((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N)
      ((1 % N) :: List.replicate nX 0)).length := by
    rw [fnpRootCoeffs_foldl_length, List.length_cons, List.length_replicate]
    exact hi
  have heq : (fnpRootCoeffs N nX xs)[i]'(by rw [fnpRootCoeffs_length]; exact hi) =
      (xs.foldl (fun cs x =>
        ((0 :: cs).zip cs).map fun p => (p.1 + (N - x % N) % N * p.2) % N)
        ((1 % N) :: List.replicate nX 0))[i]'hi' := by
    simp only [fnpRootCoeffs, hne, ↓reduceIte]
  rw [heq, fnpRootCoeffs_foldl_cast xs _ 1 hfold i hi', one_mul, hprod]

/-- Expanding the `nX + 1` root-polynomial coefficients modulo `N` is computable in polynomial
time in the binary modulus, the unary degree bound, and the binary client elements. -/
@[fun_prop] theorem computableInPolyTime_fnpRootCoeffs {α : Type} {enc : α ↪ List Bool}
    {N nX : α → ℕ} {xs : α → List ℕ}
    (hN : ComputableInPolyTime N enc encNat)
    (hnX : ComputableInPolyTime nX enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => fnpRootCoeffs (N a) (nX a) (xs a)) enc (encList encNat) := by
  have hmod : ComputableInPolyTime (fun a => if N a = 0 then 1 else N a) enc encNat := by
    realize_ppt
  have hinit : ComputableInPolyTime
      (fun a => (1 % (if N a = 0 then 1 else N a)) :: List.replicate (nX a) 0) enc
      (encList encNat) := by
    realize_ppt
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ =>
        ((0 :: q.1.2).zip q.1.2).map fun p =>
          (p.1 + (q.1.1 - q.2 % q.1.1) % q.1.1 * p.2) % q.1.1)
      (encProd (encProd encNat (encList encNat)) encNat) (encList encNat) := by
    realize_ppt
  have hfold := ComputableInPolyTime.foldlWith_inv (encA := encNat) (encB := encList encNat)
    (encL := encList encNat) (encP := encNat) (par := fun a => if N a = 0 then 1 else N a)
    (list := xs)
    (init := fun a => (1 % (if N a = 0 then 1 else N a)) :: List.replicate (nX a) 0)
    (step := fun M cs x => ((0 :: cs).zip cs).map fun p => (p.1 + (M - x % M) % M * p.2) % M)
    hmod hxs hinit hstep
    (fun a acc => acc.length = nX a + 1 ∧ ∀ c ∈ acc, c < if N a = 0 then 1 else N a)
    (fun a => ⟨by simp, fun c hc => by
      have hpos : 0 < if N a = 0 then 1 else N a := by split_ifs <;> omega
      simp only [List.mem_cons, List.mem_replicate] at hc
      rcases hc with rfl | ⟨_, rfl⟩
      · exact Nat.mod_lt 1 hpos
      · exact hpos⟩)
    (fun a acc x _ hinv => ⟨by simp [hinv.1], fun c hc => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
      exact Nat.mod_lt _ (by split_ifs <;> omega)⟩)
    (size := fun a => (nX a + 1) * (2 * (encNat (if N a = 0 then 1 else N a)).length + 1))
    (by growth_poly)
    (fun a acc hinv => length_encList_le_mul encNat hinv.1.le fun c hc =>
      length_encNat_mono (hinv.2 c hc).le)
  have hbranch : ComputableInPolyTime
      (fun a => if N a = 0 then List.replicate (nX a + 1) 0 else
        (xs a).foldl (fun cs x =>
          ((0 :: cs).zip cs).map fun p =>
            (p.1 + ((if N a = 0 then 1 else N a) - x % (if N a = 0 then 1 else N a)) %
              (if N a = 0 then 1 else N a) * p.2) % (if N a = 0 then 1 else N a))
          ((1 % (if N a = 0 then 1 else N a)) :: List.replicate (nX a) 0)) enc
      (encList encNat) := by
    realize_ppt
  refine hbranch.of_enc_eq fun a => congrArg (encList encNat) ?_
  by_cases h : N a = 0 <;> simp [fnpRootCoeffs, h]

/-! ### Word-encoded client message -/

/-- Admissibility predicate for the word-encoded FNP client-message game: both client sets have at
most `nX n` elements and the public key decodes to a positive modulus. -/
@[expose] def fnpValidClientSets (nX : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (xs₀ xs₁ : List ℕ) : Bool :=
  decide (xs₀.length ≤ nX n ∧ xs₁.length ≤ nX n ∧ 0 < ofBits pk)

/-- Word-encoded FNP client message: compute the `nX n + 1` coefficients of `∏_{x ∈ xs} (T - x)`
modulo `ofBits pk`, encrypt each independently with `Paillier.encrypt n pk`, and frame the
resulting list of ciphertexts with `encList encBits`. -/
@[expose] noncomputable def fnpWordClientMsg (nX : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (xs : List ℕ) : ProbComp (List Bool) :=
  encList encBits <$> (fnpRootCoeffs (ofBits pk) (nX n) xs).mapM (Paillier.encrypt n pk)

/-- Framing a list of bit words as a single bit word is the identity on encoded words. -/
@[local fun_prop]
private theorem computableInPolyTime_encList_bits :
    ComputableInPolyTime (encList encBits) (encList encBits) encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local program_certificate]
private theorem isPPTOn_mapM_paillierEncrypt {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {pk : α → List Bool} {ms : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hms : ComputableInPolyTime ms input (encList encNat)) :
    IsPPTOn input (encList encBits) (fun a => (ms a).mapM (Paillier.encrypt (n a) (pk a))) := by
  have hpre : ComputableInPolyTime (fun p : α × ℕ => (n p.1, pk p.1, p.2))
      (encProd input encNat) (encProd encUnary (encProd encBits encNat)) := by
    realize_ppt
  exact (Paillier.isPPTOn_encrypt.preprocess hpre).mapMWith hms

/-- The word-encoded FNP client message algorithm is uniformly strict PPT whenever the client-set
size schedule `nX` is computable in polynomial time in unary. -/
theorem isPPTOn_fnpWordClientMsg {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    IsPPTOn (encKeyedInput (encList encNat)) encBits
      (fun ⟨n, pk, xs⟩ => fnpWordClientMsg nX n pk xs) := by
  realize_ppt [fnpWordClientMsg]

/-- **Correctness of the word-encoded client message**: for every key pair in the support of
`Paillier.keyGen gen n`, decrypting each coordinate of a supported `fnpWordClientMsg` recovers the
exact encoded coefficients produced by `fnpRootCoeffs`. -/
theorem decrypt_fnpWordClientMsg {gen : ℕ → ProbComp BalancedModulus.Desc} {nX : ℕ → ℕ} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support)
    (xs : List ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (fnpWordClientMsg nX n keys.1 xs)).support) :
    ((Decoder.list Decoder.bits).decode ct).map (Paillier.decrypt keys.2) =
      (fnpRootCoeffs (ofBits keys.1) (nX n) xs).map (fun m => some (encNat m)) := by
  obtain ⟨d, hd⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  have hNpos : 0 < ofBits keys.1 := by
    rw [hd, ofBits_encNat]
    exact NeZero.pos d.modulus
  simp only [fnpWordClientMsg, ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨cts, hcts, rfl⟩ := hct
  rw [ProbComp.mem_support_mapM_iff] at hcts
  rw [(Decoder.list Decoder.bits).decode_enc]
  have hlt : ∀ c ∈ fnpRootCoeffs (ofBits keys.1) (nX n) xs, c < ofBits keys.1 :=
    fun _ hc => fnpRootCoeffs_lt hNpos (nX n) xs hc
  clear hNpos hd
  generalize fnpRootCoeffs (ofBits keys.1) (nX n) xs = cs at hcts hlt ⊢
  induction hcts with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    simp only [List.map_cons]
    congr 1
    · exact Paillier.decrypt_encrypt hkeys (hlt a (List.mem_cons_self ..)) hab
    · exact ih fun c hc => hlt c (List.mem_cons_of_mem _ hc)

/-! ### Uniform strict-PPT word-level hybrid reduction -/

/-- Saved state passed from `choose` to `guess` in `fnpWordHybridAdversary`. -/
private structure FNPHybridState where
  /-- Whether the client set pair was valid and the sampled slot was strictly below `nX n + 1`. -/
  active : Bool
  /-- Public key forwarded to `guess` for encrypting the non-challenge slots. -/
  pk : List Bool
  /-- Embedded challenge coordinate (`0`-based, encoded in unary). -/
  slot : ℕ
  /-- Modular root-polynomial coefficients of the first client set. -/
  a₀ : List ℕ
  /-- Modular root-polynomial coefficients of the second client set. -/
  a₁ : List ℕ
  /-- Saved state of the underlying client-message adversary. -/
  stateA : List Bool

private dec_structure encFNPHybridState fnpHybridStateDecoder : FNPHybridState where
  active : Decoder.bool, pk : Decoder.bits, slot : Decoder.unary,
  a₀ : (Decoder.list Decoder.nat), a₁ : (Decoder.list Decoder.nat), stateA : Decoder.bits

private def rejectFNPHybridState : List Bool :=
  encFNPHybridState ⟨false, [], 0, [], [], []⟩

@[simp] private theorem decode_rejectFNPHybridState :
    fnpHybridStateDecoder.decode rejectFNPHybridState = ⟨false, [], 0, [], [], []⟩ :=
  fnpHybridStateDecoder.decode_enc ⟨false, [], 0, [], [], []⟩

/-- The word Paillier encryption law viewed as a distribution over units in `(ZMod (N ^ 2))ˣ`. -/
private noncomputable def paillierWordEncUnit (N : ℕ) [NeZero N] (n : ℕ) (m : ZMod N) :
    ProbComp (ZMod (N ^ 2))ˣ := do
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return Paillier.oneAddPowHom N (.ofAdd m) *
    Paillier.powSelfHom N (ZMod.unitOfCoprime (unitOrOne N r) (coprime_unitOrOne N r))

private theorem val_paillierWordEncUnit_eq_ciphertext (N : ℕ) [NeZero N] (m r : ℕ) :
    ((Paillier.oneAddPowHom N (.ofAdd (m : ZMod N)) *
      Paillier.powSelfHom N (ZMod.unitOfCoprime (unitOrOne N r) (coprime_unitOrOne N r)) :
      (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val = Paillier.ciphertext N m (unitOrOne N r) := by
  have hlt : Paillier.ciphertext N m (unitOrOne N r) < N ^ 2 :=
    Nat.mod_lt _ (pow_pos (NeZero.pos N) 2)
  rw [← ZMod.val_natCast_of_lt hlt]
  congr 1
  rw [Paillier.natCast_ciphertext (NeZero.ne N), Units.val_mul, Paillier.oneAddPowHom_apply,
    Paillier.powSelfHom_apply, toAdd_ofAdd, ZMod.val_natCast,
    ← Paillier.oneAddUnit_pow_mod, Units.val_pow_eq_pow_val, Paillier.coe_oneAddUnit,
    Units.val_pow_eq_pow_val, Paillier.coe_liftUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
    ← ZMod.natCast_pow_self_mod]

private theorem eval_paillierEncrypt_eq_map (n : ℕ) (pk : List Bool) [NeZero (ofBits pk)]
    (m : ℕ) :
    ProbComp.eval (Paillier.encrypt n pk m) =
      (ProbComp.eval (paillierWordEncUnit (ofBits pk) n (m : ZMod (ofBits pk)))).map
        fun c : (ZMod (ofBits pk ^ 2))ˣ => encNat (c : ZMod (ofBits pk ^ 2)).val := by
  simp only [Paillier.encrypt, paillierWordEncUnit, pmf_norm, val_paillierWordEncUnit_eq_ciphertext]

private theorem eval_mapM_paillierEncrypt_eq_pi (n : ℕ) (pk : List Bool) [NeZero (ofBits pk)]
    {k : ℕ} (L : List ℕ) (hL : L.length = k) :
    ProbComp.eval (L.mapM (Paillier.encrypt n pk)) =
      (ProbComp.eval (OracleComp.pi fun i : Fin k =>
        paillierWordEncUnit (ofBits pk) n (L[i.val]'(by omega) : ZMod (ofBits pk)))).map
        fun v => List.ofFn fun i : Fin k => encNat (v i : ZMod (ofBits pk ^ 2)).val := by
  have hlist : L = (List.range k).map fun i => L.getD i 0 :=
    List.ext_getElem (by simp [hL]) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem L 0 hi]
  conv_lhs => rw [hlist, List.mapM_map]
  rw [ProbComp.eval_pi]
  refine (ProbComp.eval_mapM_range_map k
    (fun i : Fin k => ProbComp.eval (paillierWordEncUnit (ofBits pk) n
      (L[i.val]'(by omega) : ZMod (ofBits pk))))
    (fun i => Paillier.encrypt n pk (L.getD i 0))
    (fun _ c => encNat (c : ZMod (ofBits pk ^ 2)).val) fun i => ?_)
  rw [List.getD_eq_getElem L 0 (by omega)]
  exact eval_paillierEncrypt_eq_map n pk (L[i.val]'(by omega))

/-- View the `nX + 1` coefficients from `fnpRootCoeffs` as a vector `Fin (nX + 1) → ZMod N`. -/
private def coeffVec (N nX : ℕ) (xs : List ℕ) : Fin (nX + 1) → ZMod N :=
  fun i => ((fnpRootCoeffs N nX xs)[i.val]'(by rw [fnpRootCoeffs_length]; exact i.isLt) : ZMod N)

/-- The typed distinguisher played by `adv.guess n stateA` on unit ciphertexts modulo `N ^ 2`. -/
private noncomputable def typedDistinguisher (adv : AdversaryOf (List ℕ)) (n : ℕ)
    (stateA : List Bool) {N k : ℕ} (v : Fin k → (ZMod (N ^ 2))ˣ) : ProbComp Bool :=
  adv.guess n stateA (encList encBits (List.ofFn fun i : Fin k => encNat (v i : ZMod (N ^ 2)).val))

/-- Poly-time validity guard checked by `fnpWordHybridAdversary.guess` before invoking
`fnpHybridAdversary.guess`: the decoded state is active with a positive modulus, equal-length
coefficient lists, an in-bounds challenge slot, and a canonical unit ciphertext word. -/
private def validGuessState (state ct : List Bool) : Bool :=
  let decoded := fnpHybridStateDecoder.decode state
  decoded.active &&
    decide (0 < ofBits decoded.pk) &&
    decide (decoded.a₀.length = decoded.a₁.length) &&
    decide (decoded.slot < decoded.a₀.length) &&
    decide (Nat.gcd (ofBits ct) (ofBits decoded.pk) = 1) &&
    decide (ofBits ct < ofBits decoded.pk ^ 2) &&
    decide (encNat (ofBits ct) = ct)

private theorem computableInPolyTime_validGuessState {α : Type} {enc : α ↪ List Bool}
    {state ct : α → List Bool}
    (hstate : ComputableInPolyTime state enc encBits)
    (hct : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime (fun a => validGuessState (state a) (ct a)) enc encBool := by
  have hdec : ComputableInPolyTime (fun a => fnpHybridStateDecoder.decode (state a)) enc
      encFNPHybridState := by
    realize_ppt
  have hpk : ComputableInPolyTime (fun a => ofBits (fnpHybridStateDecoder.decode (state a)).pk)
      enc encNat := by
    realize_ppt
  have hctNat : ComputableInPolyTime (fun a => ofBits (ct a)) enc encNat := by
    realize_ppt
  have hlen0 : ComputableInPolyTime (fun a => (fnpHybridStateDecoder.decode (state a)).a₀.length)
      enc encNat := by
    realize_ppt
  have hlen1 : ComputableInPolyTime (fun a => (fnpHybridStateDecoder.decode (state a)).a₁.length)
      enc encNat := by
    realize_ppt
  have hslot : ComputableInPolyTime (fun a => (fnpHybridStateDecoder.decode (state a)).slot)
      enc encNat := by
    realize_ppt
  have h1 : ComputableInPolyTime
      (fun a => decide (0 < ofBits (fnpHybridStateDecoder.decode (state a)).pk))
      enc encBool := by realize_ppt
  have h2 : ComputableInPolyTime
      (fun a => decide ((fnpHybridStateDecoder.decode (state a)).a₀.length =
        (fnpHybridStateDecoder.decode (state a)).a₁.length)) enc encBool := by realize_ppt
  have h3 : ComputableInPolyTime (fun a => decide ((fnpHybridStateDecoder.decode (state a)).slot <
      (fnpHybridStateDecoder.decode (state a)).a₀.length)) enc encBool := by realize_ppt
  have h4 : ComputableInPolyTime (fun a => decide (Nat.gcd (ofBits (ct a))
      (ofBits (fnpHybridStateDecoder.decode (state a)).pk) = 1)) enc encBool := by realize_ppt
  have h5 : ComputableInPolyTime (fun a => decide (ofBits (ct a) <
      ofBits (fnpHybridStateDecoder.decode (state a)).pk ^ 2)) enc encBool := by realize_ppt
  have hctCanon : ComputableInPolyTime (fun a => encNat (ofBits (ct a))) enc encBits :=
    (ComputableInPolyTime.of_eq (f := fun m : ℕ => encNat m) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hctNat
  have h6 : ComputableInPolyTime (fun a => decide (encNat (ofBits (ct a)) = ct a))
      enc encBool := by realize_ppt
  realize_ppt [validGuessState]

/-- Uniform strict-PPT coefficient-hybrid reduction from word-encoded FNP client-message privacy to
single-message Paillier IND-CPA, wrapping the fixed-modulus typed reduction `fnpHybridAdversary`
in both stages. In `choose`, it expands both client sets with `fnpRootCoeffs` and runs
`fnpHybridAdversary.choose` with dyadic capacity `dyadicSize (nX n + 1)`. In `guess`, on a valid
state and canonical unit ciphertext word, it runs `fnpHybridAdversary.guess` to encrypt the prefix
and suffix with `Paillier.encrypt`, splice in the challenge ciphertext, and call `adv.guess`. -/
noncomputable def fnpWordHybridAdversary (nX : ℕ → ℕ)
    (adv : AdversaryOf (List ℕ)) : AdversaryOf ℕ where
  choose n pk := do
    let choice ← adv.choose n pk
    if hv : fnpValidClientSets nX n pk choice.msg₀ choice.msg₁ then
      have hpk : 0 < ofBits pk := (of_decide_eq_true hv).2.2
      let : NeZero (ofBits pk) := ⟨Nat.ne_of_gt hpk⟩
      let a₀ := fnpRootCoeffs (ofBits pk) (nX n) choice.msg₀
      let a₁ := fnpRootCoeffs (ofBits pk) (nX n) choice.msg₁
      let ⟨pair, slot⟩ ←
        (fnpHybridAdversary
          (coeffVec (ofBits pk) (nX n) choice.msg₀)
          (coeffVec (ofBits pk) (nX n) choice.msg₁)
          (typedDistinguisher adv n choice.state)
          (paillierWordEncUnit (ofBits pk) n)
          (dyadicSize (nX n + 1))).choose (ofBits pk)
      if decide (slot.val < nX n + 1) then
        return ({
          msg₀ := pair.msg₀.val, msg₁ := pair.msg₁.val,
          state := encFNPHybridState ⟨true, pk, slot.val, a₀, a₁, choice.state⟩ })
      else
        return { msg₀ := 0, msg₁ := 0, state := rejectFNPHybridState }
    else
      return { msg₀ := 0, msg₁ := 0, state := rejectFNPHybridState }
  guess n state ct :=
    if hv : validGuessState state ct then
      let decoded := fnpHybridStateDecoder.decode state
      have h : 0 < ofBits decoded.pk ∧ Nat.gcd (ofBits ct) (ofBits decoded.pk) = 1 := by
        simp only [validGuessState, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact ⟨hv.1.1.1.1.1.2, hv.1.1.2⟩
      let : NeZero (ofBits decoded.pk) := ⟨Nat.ne_of_gt h.1⟩
      let vecOf (L : List ℕ) : Fin decoded.a₀.length → ZMod (ofBits decoded.pk) :=
        fun i => (L.getD i.val 0 : ZMod (ofBits decoded.pk))
      (fnpHybridAdversary
        (vecOf decoded.a₀) (vecOf decoded.a₁)
        (typedDistinguisher adv n decoded.stateA)
        (paillierWordEncUnit (ofBits decoded.pk) n)
        (decoded.slot + 1)).guess ⟨decoded.slot, Nat.lt_succ_self _⟩
        (ZMod.unitOfCoprime (ofBits ct) (Nat.Coprime.pow_right 2 h.2))
    else
      pure false

private theorem eval_fnpWordHybridAdversary_choose (nX : ℕ → ℕ)
    (adv : AdversaryOf (List ℕ)) (n : ℕ) (pk : List Bool) :
    ProbComp.eval ((fnpWordHybridAdversary nX adv).choose n pk) =
      ProbComp.eval (do
        let choice ← adv.choose n pk
        if fnpValidClientSets nX n pk choice.msg₀ choice.msg₁ then
          let a₀ := fnpRootCoeffs (ofBits pk) (nX n) choice.msg₀
          let a₁ := fnpRootCoeffs (ofBits pk) (nX n) choice.msg₁
          let slot ← ProbComp.sampleDyadicIndex (nX n + 1)
          if decide (slot < nX n + 1) then
            return ({
              msg₀ := a₀.getD slot 0, msg₁ := a₁.getD slot 0,
              state := encFNPHybridState ⟨true, pk, slot, a₀, a₁, choice.state⟩ })
          else
            return { msg₀ := 0, msg₁ := 0, state := rejectFNPHybridState }
        else
          return { msg₀ := 0, msg₁ := 0, state := rejectFNPHybridState }) := by
  simp only [fnpWordHybridAdversary, ProbComp.eval_bind]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : fnpValidClientSets nX n pk choice.msg₀ choice.msg₁ = true
  · have hpk : 0 < ofBits pk := (of_decide_eq_true hv).2.2
    have : NeZero (ofBits pk) := ⟨Nat.ne_of_gt hpk⟩
    simp only [hv, ↓reduceDIte, ↓reduceIte, fnpHybridAdversary, ProbComp.eval_sampleDyadicIndex,
      ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm, Function.comp_def]
    refine congrArg _ (funext fun slot => ?_)
    by_cases hs : slot.val < nX n + 1
    · have hval (xs : List ℕ) :
          (coeffVec (ofBits pk) (nX n) xs ⟨slot.val, hs⟩).val =
            (fnpRootCoeffs (ofBits pk) (nX n) xs).getD slot.val 0 := by
        rw [coeffVec, ZMod.val_natCast_of_lt (fnpRootCoeffs_lt hpk _ _ (List.getElem_mem _)),
          List.getD_eq_getElem _ 0 (by simp [hs])]
      simp only [hs, ↓reduceDIte, decide_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, hval]
    · simp only [hs, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.pure_bind]
  · simp only [hv, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

private theorem eval_fnpWordHybridAdversary_guess (nX : ℕ → ℕ)
    (adv : AdversaryOf (List ℕ)) (n : ℕ) (state ct : List Bool) :
    ProbComp.eval ((fnpWordHybridAdversary nX adv).guess n state ct) =
      ProbComp.eval (
        if validGuessState state ct then
          let decoded := fnpHybridStateDecoder.decode state
          do
            let front ← (decoded.a₁.take decoded.slot).mapM (Paillier.encrypt n decoded.pk)
            let back ← (decoded.a₀.drop (decoded.slot + 1)).mapM (Paillier.encrypt n decoded.pk)
            adv.guess n decoded.stateA (encList encBits (front ++ ct :: back))
        else
          pure false) := by
  dsimp only [fnpWordHybridAdversary]
  by_cases hv : validGuessState state ct = true
  · simp only [hv, ↓reduceDIte, ↓reduceIte]
    set decoded := fnpHybridStateDecoder.decode state with hdec_eq
    have hvalid := hv
    simp only [validGuessState, ← hdec_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨⟨⟨⟨⟨⟨_, hpk⟩, hlen⟩, hslot⟩, hcop⟩, hct_lt⟩, hct_enc⟩
    have : NeZero (ofBits decoded.pk) := ⟨Nat.ne_of_gt hpk⟩
    set vecOf : List ℕ → Fin decoded.a₀.length → ZMod (ofBits decoded.pk) :=
      fun L i => (L.getD i.val 0 : ZMod (ofBits decoded.pk))
    set u : (ZMod (ofBits decoded.pk ^ 2))ˣ :=
      ZMod.unitOfCoprime (ofBits ct) (Nat.Coprime.pow_right 2 hcop)
    have hu_enc : encNat (u : ZMod (ofBits decoded.pk ^ 2)).val = ct := by
      simp only [u, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hct_lt, hct_enc]
    let step : ℕ → ProbComp (List Bool) := fun i =>
      if i = decoded.slot then pure ct
      else if i < decoded.slot then Paillier.encrypt n decoded.pk (decoded.a₁.getD i 0)
      else Paillier.encrypt n decoded.pk (decoded.a₀.getD i 0)
    have hrange : List.range decoded.a₀.length =
        List.range decoded.slot ++ decoded.slot ::
          (List.range (decoded.a₀.length - (decoded.slot + 1))).map (decoded.slot + 1 + ·) := by
      have hsplit : decoded.a₀.length =
          decoded.slot + 1 + (decoded.a₀.length - (decoded.slot + 1)) := by
        omega
      conv_lhs =>
        rw [hsplit, List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
    have hfront : (List.range decoded.slot).mapM step =
        (decoded.a₁.take decoded.slot).mapM (Paillier.encrypt n decoded.pk) := by
      have htake : decoded.a₁.take decoded.slot =
          (List.range decoded.slot).map fun i => decoded.a₁.getD i 0 :=
        List.ext_getElem (by simp; omega) fun i hi _ => by
          have hi' : i < decoded.a₁.length := by simp at hi; omega
          simp [hi']
      rw [htake, List.mapM_map]
      refine List.mapM_congr_left fun i hi => ?_
      have hilt : i < decoded.slot := List.mem_range.mp hi
      simp [step, hilt.ne, hilt]
    have hback : ((List.range (decoded.a₀.length - (decoded.slot + 1))).map
          (decoded.slot + 1 + ·)).mapM step =
        (decoded.a₀.drop (decoded.slot + 1)).mapM (Paillier.encrypt n decoded.pk) := by
      have hdrop : decoded.a₀.drop (decoded.slot + 1) =
          (List.range (decoded.a₀.length - (decoded.slot + 1))).map fun i =>
            decoded.a₀.getD (decoded.slot + 1 + i) 0 :=
        List.ext_getElem (by simp) fun i hi _ => by
          have hi' : decoded.slot + 1 + i < decoded.a₀.length := by simp at hi; omega
          simp [hi']
      rw [hdrop, List.mapM_map, List.mapM_map]
      refine List.mapM_congr_left fun i _ => ?_
      have hne : decoded.slot + 1 + i ≠ decoded.slot := by omega
      have hnotlt : ¬ (decoded.slot + 1 + i < decoded.slot) := by omega
      simp [step, hne, hnotlt]
    have hword : ProbComp.eval ((List.range decoded.a₀.length).mapM step) =
        ProbComp.eval (do
          let front ← (decoded.a₁.take decoded.slot).mapM (Paillier.encrypt n decoded.pk)
          let back ← (decoded.a₀.drop (decoded.slot + 1)).mapM (Paillier.encrypt n decoded.pk)
          pure (front ++ ct :: back)) := by
      rw [hrange, List.mapM_append, List.mapM_cons, hfront, hback]
      simp [step, pmf_norm]
    have hpi := ProbComp.eval_mapM_range_map decoded.a₀.length
      (Function.update
        (fun i : Fin decoded.a₀.length =>
          ProbComp.eval (paillierWordEncUnit (ofBits decoded.pk) n
            (Game.hybridFamily (vecOf decoded.a₀) (vecOf decoded.a₁) decoded.slot i)))
        ⟨decoded.slot, hslot⟩ (PMF.pure u))
      step (fun _ c => encNat (c : ZMod (ofBits decoded.pk ^ 2)).val) fun i => by
      by_cases hi : i = ⟨decoded.slot, hslot⟩
      · subst hi
        simp only [step, ↓reduceIte, Function.update_self, ProbComp.eval_pure, PMF.pure_map, hu_enc]
      · have hvalne : i.val ≠ decoded.slot := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi]
        by_cases hilt : i.val < decoded.slot
        · simp only [step, hvalne, hilt, ↓reduceIte, Game.hybridFamily, vecOf]
          exact eval_paillierEncrypt_eq_map n decoded.pk (decoded.a₁.getD i.val 0)
        · simp only [step, hvalne, hilt, ↓reduceIte, Game.hybridFamily, vecOf]
          exact eval_paillierEncrypt_eq_map n decoded.pk (decoded.a₀.getD i.val 0)
    have hrhs : ProbComp.eval (do
          let front ← (decoded.a₁.take decoded.slot).mapM (Paillier.encrypt n decoded.pk)
          let back ← (decoded.a₀.drop (decoded.slot + 1)).mapM (Paillier.encrypt n decoded.pk)
          adv.guess n decoded.stateA (encList encBits (front ++ ct :: back))) =
        (ProbComp.eval ((List.range decoded.a₀.length).mapM step)).bind fun cts =>
          ProbComp.eval (adv.guess n decoded.stateA (encList encBits cts)) := by
      rw [hword]
      simp [pmf_norm]
    rw [hrhs, hpi, PMF.bind_map]
    change ProbComp.eval ((fnpHybridAdversary (vecOf decoded.a₀) (vecOf decoded.a₁)
      (typedDistinguisher adv n decoded.stateA) (paillierWordEncUnit (ofBits decoded.pk) n)
      (decoded.slot + 1)).guess ⟨decoded.slot, Nat.lt_succ_self _⟩ u) = _
    simp only [fnpHybridAdversary, hslot, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pi,
      typedDistinguisher]
    rw [PMF.pi_update_pure, PMF.bind_map]
    rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

/-- `fnpWordHybridAdversary` is uniformly strict PPT whenever `nX` is computable in polynomial time
in unary and `adv` is uniformly strict PPT. -/
theorem isPPT_fnpWordHybridAdversary {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary)
    {adv : AdversaryOf (List ℕ)} (hA : adv.IsPPT (encList encNat)) :
    (fnpWordHybridAdversary nX adv).IsPPT encNat := by
  have hchooseA := hA.choose
  have hguessA := hA.guess
  constructor
  · exact IsPPTOn.congr (by realize_ppt [fnpValidClientSets, rejectFNPHybridState]) fun x =>
      (eval_fnpWordHybridAdversary_choose nX adv x.1 x.2).symm
  · have hvalid : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => validGuessState x.2.1 x.2.2)
        (encProd encUnary (encProd encBits encBits)) encBool :=
      computableInPolyTime_validGuessState (by realize_ppt) (by realize_ppt)
    exact IsPPTOn.congr (by realize_ppt) fun x =>
      (eval_fnpWordHybridAdversary_guess nX adv x.1 x.2.1 x.2.2).symm

/-! ### Exact bridge to `fnpHybridAdversary` and asymptotic client privacy -/

private theorem eval_wordHybrid_slot_eq (nX : ℕ → ℕ) (adv : AdversaryOf (List ℕ)) (n : ℕ)
    (pk : List Bool) [NeZero (ofBits pk)] (xs₀ xs₁ : List ℕ) (stateA : List Bool)
    {slot : ℕ} (hslot : slot < nX n + 1) (bit : Bool) :
    ProbComp.eval (do
      let ct ← Paillier.encrypt n pk
        (if bit then (fnpRootCoeffs (ofBits pk) (nX n) xs₁).getD slot 0
          else (fnpRootCoeffs (ofBits pk) (nX n) xs₀).getD slot 0)
      let front ← ((fnpRootCoeffs (ofBits pk) (nX n) xs₁).take slot).mapM (Paillier.encrypt n pk)
      let back ←
        ((fnpRootCoeffs (ofBits pk) (nX n) xs₀).drop (slot + 1)).mapM (Paillier.encrypt n pk)
      adv.guess n stateA (encList encBits (front ++ ct :: back))) =
      ProbComp.eval ((OracleComp.pi fun i : Fin (nX n + 1) =>
        paillierWordEncUnit (ofBits pk) n
          (Game.hybridFamily (coeffVec (ofBits pk) (nX n) xs₀)
            (coeffVec (ofBits pk) (nX n) xs₁) (slot + if bit then 1 else 0) i)) >>=
        typedDistinguisher adv n stateA) := by
  set a₀ := fnpRootCoeffs (ofBits pk) (nX n) xs₀
  set a₁ := fnpRootCoeffs (ofBits pk) (nX n) xs₁
  set k := slot + if bit then 1 else 0
  have hk : k ≤ nX n + 1 := by cases bit <;> simp [k] <;> omega
  have hlen (xs : List ℕ) : slot < (fnpRootCoeffs (ofBits pk) (nX n) xs).length := by simp [hslot]
  have hL : a₁.take slot ++ (if bit then a₁.getD slot 0 else a₀.getD slot 0) :: a₀.drop (slot + 1) =
      a₁.take k ++ a₀.drop k := by
    cases bit
    · simp only [k, Bool.false_eq_true, ↓reduceIte, add_zero,
        List.getD_eq_getElem a₀ 0 (hlen xs₀), List.cons_getElem_drop_succ]
    · simp only [k, ↓reduceIte, List.getD_eq_getElem a₁ 0 (hlen xs₁), List.take_add_one,
        List.getElem?_eq_getElem (l := a₁) (hlen xs₁), Option.toList_some, List.append_assoc,
        List.singleton_append]
  have hlenL : (a₁.take k ++ a₀.drop k).length = nX n + 1 := by
    simp only [List.length_append, List.length_take, List.length_drop, fnpRootCoeffs_length, a₀, a₁]
    omega
  have hsplice := congrArg
    (·.bind fun cts => ProbComp.eval (adv.guess n stateA (encList encBits cts)))
    (ProbComp.eval_mapM_splice (Paillier.encrypt n pk) (a₁.take slot)
      (if bit then a₁.getD slot 0 else a₀.getD slot 0) (a₀.drop (slot + 1)))
  simp only [pmf_norm, hL] at hsplice ⊢
  rw [hsplice, eval_mapM_paillierEncrypt_eq_pi n pk _ hlenL]
  simp only [pmf_norm]
  refine congrArg (PMF.bind · fun x => ProbComp.eval (typedDistinguisher adv n stateA x))
    (congrArg ProbComp.eval (congrArg OracleComp.pi (funext fun i =>
      congrArg (paillierWordEncUnit (ofBits pk) n) ?_)))
  have htake : (a₁.take k).length = k := by simp [a₁, hk]
  by_cases hlt : i.val < k
  · simp [List.getElem_append_left (htake.symm ▸ hlt), Game.hybridFamily, hlt, coeffVec, a₁]
  · simp [List.getElem_append_right (by omega : (a₁.take k).length ≤ i.val), htake,
      Nat.add_sub_of_le (by omega : k ≤ i.val), Game.hybridFamily, hlt, coeffVec, a₀]

/-- **The certified word hybrid runs the typed reduction.** For every set-size schedule `nX`,
key generator `keyGen`, word adversary `adv`, challenge bit `bit`, and security parameter `n`,
the single-message Paillier IND-CPA game of `fnpWordHybridAdversary nX adv` has the exact same
output distribution as running `fnpHybridAdversary` (instantiated with the word Paillier encryption
law and dyadic padding capacity `dyadicSize (nX n + 1)`) on the adversary's chosen valid client
sets, and returning `false` on invalid keys or client sets. -/
private theorem eval_gameOn_fnpWordHybridAdversary_eq
    (nX : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (adv : AdversaryOf (List ℕ)) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (gameOn Paillier.validMessages keyGen Paillier.encrypt
        (fnpWordHybridAdversary nX adv) bit n) =
      (ProbComp.eval (keyGen n)).bind fun keys =>
        if hpk : 0 < ofBits keys.1 then
          let : NeZero (ofBits keys.1) := ⟨Nat.ne_of_gt hpk⟩
          (ProbComp.eval (adv.choose n keys.1)).bind fun choice =>
            if fnpValidClientSets nX n keys.1 choice.msg₀ choice.msg₁ then
              ProbComp.eval (lrExperiment (fun _ _ _ => true)
                (fun _ m => paillierWordEncUnit (ofBits keys.1) n m)
                (fnpHybridAdversary
                  (coeffVec (ofBits keys.1) (nX n) choice.msg₀)
                  (coeffVec (ofBits keys.1) (nX n) choice.msg₁)
                  (typedDistinguisher adv n choice.state)
                  (paillierWordEncUnit (ofBits keys.1) n)
                  (dyadicSize (nX n + 1))) bit (ofBits keys.1))
            else
              PMF.pure false
        else
          PMF.pure false := by
  simp only [gameOn, ProbComp.eval_bind, eval_fnpWordHybridAdversary_choose]
  refine congrArg _ (funext fun keys => ?_)
  by_cases hpk : 0 < ofBits keys.1
  · let : NeZero (ofBits keys.1) := ⟨Nat.ne_of_gt hpk⟩
    simp only [hpk, ↓reduceDIte, pmf_norm]
    refine congrArg _ (funext fun choice => ?_)
    by_cases hv : fnpValidClientSets nX n keys.1 choice.msg₀ choice.msg₁
    · simp only [hv, ↓reduceIte, eval_lrExperiment_fnpHybridAdversary,
        ProbComp.eval_sampleDyadicIndex, pmf_norm]
      refine congrArg _ (funext fun k => ?_)
      by_cases hk : k.val < nX n + 1
      · have ha (xs : List ℕ) : (fnpRootCoeffs (ofBits keys.1) (nX n) xs).getD k.val 0 <
            ofBits keys.1 := by
          rw [List.getD_eq_getElem _ 0 (by simp [hk])]
          exact fnpRootCoeffs_lt hpk _ _ (List.getElem_mem _)
        simp only [hk, decide_true, ↓reduceIte, Paillier.validMessages, ha, and_self, pmf_norm]
        have hvalid_ct : ∀ ct ∈ (ProbComp.eval (Paillier.encrypt n keys.1
            (if bit = true then (fnpRootCoeffs (ofBits keys.1) (nX n) choice.msg₁).getD k.val 0
              else (fnpRootCoeffs (ofBits keys.1) (nX n) choice.msg₀).getD k.val 0))).support,
            validGuessState (encFNPHybridState ⟨true, keys.1, k.val,
              fnpRootCoeffs (ofBits keys.1) (nX n) choice.msg₀,
              fnpRootCoeffs (ofBits keys.1) (nX n) choice.msg₁, choice.state⟩) ct = true := by
          intro ct hct
          rw [eval_paillierEncrypt_eq_map, PMF.mem_support_map_iff] at hct
          obtain ⟨u, _, rfl⟩ := hct
          have hcop : (u : ZMod (ofBits keys.1 ^ 2)).val.Coprime (ofBits keys.1) :=
            (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_pow_self _ two_ne_zero)
          simp only [validGuessState, fnpHybridStateDecoder.decode_enc, fnpRootCoeffs_length,
            ofBits_encNat, hpk, hk, hcop.gcd_eq_one, ZMod.val_lt, decide_true, Bool.and_self]
        conv_rhs =>
          rw [← ProbComp.eval_bind,
            ← eval_wordHybrid_slot_eq nX adv n keys.1 choice.msg₀ choice.msg₁ choice.state hk bit]
        simp only [ProbComp.eval_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
        rw [eval_fnpWordHybridAdversary_guess, hvalid_ct ct hct]
        simp only [↓reduceIte, fnpHybridStateDecoder.decode_enc, ProbComp.eval_bind]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, Paillier.validMessages,
          hpk, and_self, decide_true, eval_fnpWordHybridAdversary_guess, validGuessState,
          decode_rejectFNPHybridState, Bool.false_and, pmf_norm, PMF.bind_const]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Paillier.validMessages, hpk, and_self,
        decide_true, eval_fnpWordHybridAdversary_guess, validGuessState,
        decode_rejectFNPHybridState, Bool.false_and, pmf_norm, PMF.bind_const]
  · have hzero : ofBits keys.1 = 0 := by omega
    simp only [↓reduceDIte, fnpValidClientSets, Paillier.validMessages, hzero,
      lt_self_iff_false, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      PMF.bind_const]

/-- **Exact concrete word-level client-privacy hybrid identity**: the FNP client-message
distinguishing advantage of `adv` is exactly `dyadicSize (nX n + 1)` times the single-message
Paillier IND-CPA advantage of the certified reduction `fnpWordHybridAdversary nX adv`. -/
theorem advantage_fnpWordClientGame_eq (nX : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (adv : AdversaryOf (List ℕ)) (n : ℕ) :
    Encryption.advantage
        (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) adv) n =
      dyadicSize (nX n + 1) *
        Encryption.advantage
          (gameOn Paillier.validMessages keyGen Paillier.encrypt
            (fnpWordHybridAdversary nX adv)) n := by
  refine Game.advantage_eq_mul_of_sub_eq ?_
  rw [eval_gameOn_fnpWordHybridAdversary_eq nX keyGen adv false n,
    eval_gameOn_fnpWordHybridAdversary_eq nX keyGen adv true n]
  simp only [gameOn, ProbComp.eval_bind]
  refine Game.succProbability_bind_gap (ProbComp.eval (keyGen n)) _ _ _ _
    (dyadicSize (nX n + 1) : ℝ) fun keys _ => ?_
  by_cases hpk : 0 < ofBits keys.1
  · let : NeZero (ofBits keys.1) := ⟨Nat.ne_of_gt hpk⟩
    simp only [hpk, ↓reduceDIte]
    refine Game.succProbability_bind_gap (ProbComp.eval (adv.choose n keys.1)) _ _ _ _
      (dyadicSize (nX n + 1) : ℝ) fun choice _ => ?_
    by_cases hv : fnpValidClientSets nX n keys.1 choice.msg₀ choice.msg₁
    · simp only [hv, ↓reduceIte, Bool.false_eq_true]
      have hmsg (xs : List ℕ) :
          ProbComp.eval (fnpWordClientMsg nX n keys.1 xs >>= adv.guess n choice.state) =
            ProbComp.eval
              ((OracleComp.pi fun i : Fin (nX n + 1) =>
                paillierWordEncUnit (ofBits keys.1) n (coeffVec (ofBits keys.1) (nX n) xs i)) >>=
                typedDistinguisher adv n choice.state) := by
        simp only [fnpWordClientMsg, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
          eval_mapM_paillierEncrypt_eq_pi n keys.1 _ (fnpRootCoeffs_length _ _ _)]
        rfl
      rw [hmsg choice.msg₀, hmsg choice.msg₁]
      exact succProbability_encryptVec_sub_eq
        (coeffVec (ofBits keys.1) (nX n) choice.msg₀)
        (coeffVec (ofBits keys.1) (nX n) choice.msg₁)
        (typedDistinguisher adv n choice.state)
        (paillierWordEncUnit (ofBits keys.1) n)
        (dyadicSize (nX n + 1))
        (lt_dyadicSize (nX n + 1)).le
    · simp [hv]
  · have hzero : ofBits keys.1 = 0 := by omega
    have hvfalse : ∀ choice : ChoiceOut (List ℕ),
        fnpValidClientSets nX n keys.1 choice.msg₀ choice.msg₁ = false := fun _ => by
      simp [fnpValidClientSets, hzero]
    simp [hpk, hvfalse, PMF.bind_const]

/-- **Semi-honest FNP client-message privacy from Paillier IND-CPA** (client-privacy half of
[FreedmanNissimPinkas2004]; full two-party protocol security including server-privacy simulator
efficiency remains open in #5293): if `(keyGen, Paillier.encrypt)` is IND-CPA secure and the
client-set size schedule `nX` is computable in polynomial time in unary, then the word-encoded
FNP client message hides the client's set against uniform strict-PPT servers. -/
theorem INDCPAOn.fnpWordClientPrivate {nX : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hnX : ComputableInPolyTime nX encUnary encUnary)
    (hCPA : INDCPAOn Paillier.validMessages encNat keyGen Paillier.encrypt) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) keyGen (fnpWordClientMsg nX) := by
  intro adv hA
  have hred := hCPA (fnpWordHybridAdversary nX adv) (isPPT_fnpWordHybridAdversary hnX hA)
  have hpoly : PolynomiallyBounded (fun n => dyadicSize (nX n + 1)) := by
    have hnX_pb : PolynomiallyBounded nX := by
      have hlen : PolyBounded (fun n => n) nX := by
        simpa only [encUnary_apply, List.length_replicate] using hnX.polyBounded_length
      exact PolyBounded.polynomiallyBounded hlen
    exact dyadicSize_polynomiallyBounded.comp (hnX_pb.add (PolynomiallyBounded.const 1))
  negligible using fun n => (advantage_fnpWordClientGame_eq nX keyGen adv n).le

/-- **Semi-honest FNP client-message privacy under DCR** (client-privacy half of
[FreedmanNissimPinkas2004] combined with [KatzLindell2020], Theorem 15.13; full two-party protocol
security remains open in #5293): if `DCR` is hard relative to a modulus generator `gen` whose
primes at security parameter `n` have at least `n` bits, and `nX` is computable in polynomial time
in unary, then the word-encoded FNP client message is IND-CPA secure under `Paillier.keyGen gen`. -/
theorem DCR.fnpWordClientPrivate {nX : ℕ → ℕ} {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hnX : ComputableInPolyTime nX encUnary encUnary)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) (Paillier.keyGen gen)
      (fnpWordClientMsg nX) :=
  INDCPAOn.fnpWordClientPrivate hnX (Paillier.DCR.indcpaOn_paillier hsize hDCR)

/-- Polynomial-time distributional stage decomposition for `(fnpWordHybridAdversary nX adv).choose`
(used for finite-control lifting): samples the hybrid index `slot` up front via
`ProbComp.sampleDyadicIndex (nX n + 1)` and post-processes `adv.choose n pk` deterministically in
polynomial time. -/
theorem exists_fnpWordHybridAdversary_choose_decomp {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ post : ((ℕ × List Bool) × ℕ) × ChoiceOut (List ℕ) → ChoiceOut ℕ,
      ComputableInPolyTime post
        (encProd (encProd (encProd encUnary encBits) encUnary)
          (encChoiceOut (encList encNat)))
        (encChoiceOut encNat) ∧
      ∀ (adv : AdversaryOf (List ℕ)) (n : ℕ) (pk : List Bool),
        ProbComp.eval ((fnpWordHybridAdversary nX adv).choose n pk) =
          ProbComp.eval (do
            let slot ← ProbComp.sampleDyadicIndex (nX n + 1)
            let choice ← adv.choose n pk
            return post (((n, pk), slot), choice)) := by
  let post : ((ℕ × List Bool) × ℕ) × ChoiceOut (List ℕ) → ChoiceOut ℕ :=
    fun ⟨⟨⟨n, pk⟩, slot⟩, choice⟩ =>
      if fnpValidClientSets nX n pk choice.msg₀ choice.msg₁ && decide (slot < nX n + 1) then
        let a₀ := fnpRootCoeffs (ofBits pk) (nX n) choice.msg₀
        let a₁ := fnpRootCoeffs (ofBits pk) (nX n) choice.msg₁
        { msg₀ := a₀.getD slot 0
          msg₁ := a₁.getD slot 0
          state := encFNPHybridState
            { active := true, pk := pk, slot := slot, a₀ := a₀, a₁ := a₁,
              stateA := choice.state } }
      else
        { msg₀ := 0, msg₁ := 0, state := rejectFNPHybridState }
  refine ⟨post, by realize_ppt [post, fnpValidClientSets, rejectFNPHybridState],
    fun adv n pk => ?_⟩
  rw [eval_fnpWordHybridAdversary_choose]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  pmf_swap
  rename_i choice
  by_cases hv : fnpValidClientSets nX n pk choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun slot => ?_)
    by_cases hs : slot < nX n + 1
    · simp only [post, hv, hs, decide_true, Bool.and_true, ↓reduceIte, ProbComp.eval_pure]
    · simp only [post, hv, hs, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, post, Bool.false_and, ProbComp.eval_pure,
      PMF.bind_const]

/-- Strict-PPT / polynomial-time distributional stage decomposition for
`(fnpWordHybridAdversary nX adv).guess` (used for finite-control lifting): draws the prefix/suffix
Paillier ciphertexts in `samp`, assembles the inner ciphertext list in `prep`, and masks inactive
hybrid states to `false` in `post`. -/
theorem exists_fnpWordHybridAdversary_guess_decomp :
    ∃ (samp : ℕ × List Bool × List Bool → ProbComp (List (List Bool) × List (List Bool)))
      (prep : (ℕ × List Bool × List Bool) × (List (List Bool) × List (List Bool)) →
        ℕ × List Bool × List Bool)
      (post : ((ℕ × List Bool × List Bool) × (List (List Bool) × List (List Bool))) ×
        Bool → Bool),
      IsPPTOn Encryption.encGuessInput (encProd (encList encBits) (encList encBits)) samp ∧
      ComputableInPolyTime prep
        (encProd Encryption.encGuessInput (encProd (encList encBits) (encList encBits)))
        Encryption.encGuessInput ∧
      ComputableInPolyTime post
        (encProd (encProd Encryption.encGuessInput
          (encProd (encList encBits) (encList encBits))) encBool) encBool ∧
      ∀ (nX : ℕ → ℕ) (adv : AdversaryOf (List ℕ)) (n : ℕ)
        (state ct : List Bool),
        ProbComp.eval ((fnpWordHybridAdversary nX adv).guess n state ct) =
          ProbComp.eval (do
            let pair ← samp (n, state, ct)
            let ⟨n', st', ct'⟩ := prep ((n, state, ct), pair)
            let b ← adv.guess n' st' ct'
            return post (((n, state, ct), pair), b)) := by
  let samp : ℕ × List Bool × List Bool → ProbComp (List (List Bool) × List (List Bool)) :=
    fun ⟨n, state, ct⟩ =>
      if validGuessState state ct then
        let decoded := fnpHybridStateDecoder.decode state
        do
          let front ← List.mapM (Paillier.encrypt n decoded.pk) (decoded.a₁.take decoded.slot)
          let back ← List.mapM (Paillier.encrypt n decoded.pk) (decoded.a₀.drop (decoded.slot + 1))
          return (front, back)
      else
        return ([], [])
  let prep : (ℕ × List Bool × List Bool) × (List (List Bool) × List (List Bool)) →
      ℕ × List Bool × List Bool :=
    fun ⟨⟨n, state, ct⟩, ⟨front, back⟩⟩ =>
      let decoded := fnpHybridStateDecoder.decode state
      (n, decoded.stateA, encList encBits (front ++ ct :: back))
  let post : ((ℕ × List Bool × List Bool) × (List (List Bool) × List (List Bool))) ×
      Bool → Bool :=
    fun ⟨⟨⟨_, state, ct⟩, _⟩, b⟩ => validGuessState state ct && b
  have hvalid1 : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => validGuessState x.2.1 x.2.2)
      encGuessInput encBool :=
    computableInPolyTime_validGuessState (by realize_ppt) (by realize_ppt)
  have hvalid2 : ComputableInPolyTime
      (fun x : ((ℕ × List Bool × List Bool) × (List (List Bool) × List (List Bool))) × Bool =>
        validGuessState x.1.1.2.1 x.1.1.2.2)
      (encProd (encProd encGuessInput (encProd (encList encBits) (encList encBits))) encBool)
      encBool :=
    computableInPolyTime_validGuessState (by realize_ppt) (by realize_ppt)
  refine ⟨samp, prep, post, by realize_ppt [samp],
    by realize_ppt [prep, encGuessInput], by realize_ppt [post],
    fun nX adv n state ct => ?_⟩
  rw [eval_fnpWordHybridAdversary_guess]
  dsimp only [samp, prep, post]
  by_cases ha : validGuessState state ct = true
  · simp [ha, ProbComp.eval_bind]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

end Cslib.Crypto.Protocols.FNPPSI
