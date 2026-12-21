/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.Polynomial.BigOperators

import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Resample

/-!
# FNP private set intersection from oblivious polynomial evaluation over Paillier

Freedman, Nissim and Pinkas ([FreedmanNissimPinkas2004]) compute the intersection of a client set
`X` and a server set `Y` with additively homomorphic encryption. The client encrypts the
coefficients of the root polynomial `P_X(T) = ∏_{x ∈ X} (T - x)`. For each `y ∈ Y` the server
evaluates `P_X(y)` homomorphically and returns `Enc(r · P_X(y) + y)` for a fresh uniform `r`, in
random order. The client decrypts and keeps the plaintexts that lie in `X`.

The scheme is instantiated with the fixed-modulus Paillier encryption of
`CslibFrontier.Crypto.Computational.Paillier.Finite` ([KatzLindell2020], Construction 15.11) at a
modulus `N` with `gcd(N, φ(N)) = 1`, padding `P_X` to `nX + 1` coefficients for `|X| ≤ nX`. Over the
composite ring `ZMod N` a nonzero `P_X(y)` may be a zero divisor, and then `r · P_X(y) + y` is not
uniform. The guarantees for `y ∉ X` therefore assume the domain guard `fnpUnitGuard X y` (`P_X(y)`
is a unit), which holds whenever all elements are below the smallest prime factor of `N`
(`fnpUnitGuard_of_lt_min_prime`). The test module `CslibFrontierTests.Crypto.FNPPSI` checks at
`N = 15` that the guard cannot be dropped.

## Main definitions

* `Cslib.Crypto.Protocols.FNPPSI.fnpRootPoly`, `Cslib.Crypto.Protocols.FNPPSI.fnpUnitGuard`: the
  root polynomial and the composite-modulus domain guard.
* `Cslib.Crypto.Protocols.FNPPSI.paillierEncryptVec`: coordinatewise independent encryption.
* `Cslib.Crypto.Protocols.FNPPSI.fnpClientMsg`, `Cslib.Crypto.Protocols.FNPPSI.fnpHomEval`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpServerRespOne`, `Cslib.Crypto.Protocols.FNPPSI.fnpServerResp`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpClientOutput`, `Cslib.Crypto.Protocols.FNPPSI.fnpRun`: the
  protocol.
* `Cslib.Crypto.Protocols.FNPPSI.fnpSim`: the simulator of the client's view from `X ∩ Y` and
  `|Y|`.
* `Cslib.Crypto.Protocols.FNPPSI.fnpHybridAdversary`: the chosen-plaintext reduction of the
  coefficient hybrid; `Cslib.Crypto.Protocols.FNPPSI.fnpClientAdvantage`: the advantage of a
  server distinguishing the client messages of two sets.

## Main results

* `Cslib.Crypto.Protocols.FNPPSI.paillierDecrypt_fnpHomEval`: homomorphic evaluation decrypts to
  `P_X(y)`.
* `Cslib.Crypto.Protocols.FNPPSI.inter_image_subset_of_mem_support_fnpRun`: every run outputs a
  superset of `X ∩ Y`.
* `Cslib.Crypto.Protocols.FNPPSI.toOuterMeasure_map_paillierDecrypt_fnpServerRespOne`: under the
  guard, the response to `y ∉ X` decrypts into `X` with probability exactly `|X| / N`.
* `Cslib.Crypto.Protocols.FNPPSI.toOuterMeasure_fnpRun_ne_inter_le`: the output differs from
  `X ∩ Y` with probability at most `|X| · #{j | yⱼ ∉ X} / N`.
* `Cslib.Crypto.Protocols.FNPPSI.eval_fnpServerResp_eq_eval_fnpSim`: for distinct server elements
  satisfying the guard, the client's view of the response is exactly the simulator's output.
* `Cslib.Crypto.Protocols.FNPPSI.eval_lrExperiment_fnpHybridAdversary`,
  `Cslib.Crypto.Protocols.FNPPSI.succProbability_encryptVec_sub_eq`: expansion of
  `fnpHybridAdversary` and its signed hybrid identity for arbitrary encryption laws and padding
  capacities `capacity ≥ n`.
* `Cslib.Crypto.Protocols.FNPPSI.fnpClientAdvantage_eq`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpClientAdvantage_le_dcrAdvantage`: the client-message advantage
  is exactly `nX + 1` times the chosen-plaintext advantage of `fnpHybridAdversary`, hence at most
  `nX + 1` times the sum of two DCR advantages.

## Scope

* Everything in this module is at one fixed modulus `N`, in the semi-honest model of
  [FreedmanNissimPinkas2004]: `eval_fnpServerResp_eq_eval_fnpSim` simulates the view of an honest
  client from the ideal output, and `fnpClientAdvantage_eq` bounds what the server learns from the
  client message alone (a distinguisher of two client messages, which is the server's entire view).
  These are concrete fixed-modulus steps toward the semi-honest security of the protocol, not a
  statement of the cited security theorem; no efficiency claim is made here for the simulator
  (#5293). The word-encoded strict-PPT client-message encryption, certified hybrid reduction, and
  asymptotic client-message IND-CPA security under Paillier IND-CPA and `DCR` live in
  `CslibFrontier.Crypto.Protocols.FNPPSI.Security`.
* The client-privacy reduction is to Paillier IND-CPA (`paillierCPAAdvantage`) and through
  `paillierCPAAdvantage_le_dcrAdvantage` to the decisional composite residuosity advantage of two
  constructed distinguishers; no new hardness assumption is introduced.
* Malicious-party variants, the hashing-based balanced allocation and the multi-party extensions of
  [FreedmanNissimPinkas2004] are out of scope.

## References

* [M. J. Freedman, K. Nissim, B. Pinkas, *Efficient Private Matching and Set
  Intersection*][FreedmanNissimPinkas2004].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15.
-/

public section

namespace Cslib.Crypto.Protocols.FNPPSI

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_map_univ_eq)
open scoped ENNReal NNReal

variable {N : ℕ}

/-! ### The root polynomial -/

/-- The FNP root polynomial `P_X(T) = ∏_{x ∈ X} (T - x)` of a client set `X`. -/
@[expose] noncomputable def fnpRootPoly (X : Finset (ZMod N)) : Polynomial (ZMod N) :=
  ∏ x ∈ X, (Polynomial.X - Polynomial.C x)

/-- `P_X(y) = ∏_{x ∈ X} (y - x)`. -/
theorem fnpRootPoly_eval (X : Finset (ZMod N)) (y : ZMod N) :
    (fnpRootPoly X).eval y = ∏ x ∈ X, (y - x) := by
  simp [fnpRootPoly, Polynomial.eval_prod]

/-- Every client element is a root of `P_X`. -/
theorem fnpRootPoly_eval_eq_zero_of_mem {X : Finset (ZMod N)} {y : ZMod N} (hy : y ∈ X) :
    (fnpRootPoly X).eval y = 0 := by
  rw [fnpRootPoly_eval]
  exact Finset.prod_eq_zero hy (sub_self y)

/-- `P_X` has degree at most `|X|`. -/
theorem natDegree_fnpRootPoly_le (X : Finset (ZMod N)) : (fnpRootPoly X).natDegree ≤ X.card := by
  calc (fnpRootPoly X).natDegree
        ≤ ∑ x ∈ X, (Polynomial.X - Polynomial.C x : Polynomial (ZMod N)).natDegree :=
          Polynomial.natDegree_prod_le X fun x => Polynomial.X - Polynomial.C x
    _ ≤ ∑ _x ∈ X, (1 : ℕ) :=
          Finset.sum_le_sum fun x _ => Polynomial.natDegree_X_sub_C_le (R := ZMod N) x
    _ = X.card := by simp

/-- The padded coefficient vector of `P_X` evaluates `P_X`. -/
theorem sum_coeff_fnpRootPoly {X : Finset (ZMod N)} {nX : ℕ} (hX : X.card ≤ nX) (y : ZMod N) :
    ∑ i : Fin (nX + 1), (fnpRootPoly X).coeff i * y ^ (i : ℕ) = (fnpRootPoly X).eval y := by
  rw [Polynomial.eval_eq_sum_range' (n := nX + 1)
      (by have := natDegree_fnpRootPoly_le X; omega),
    Fin.sum_univ_eq_sum_range (fun i => (fnpRootPoly X).coeff i * y ^ i)]

/-- The composite-modulus domain guard: `P_X(y)` is a unit of `ZMod N`. -/
@[expose] def fnpUnitGuard (X : Finset (ZMod N)) (y : ZMod N) : Prop :=
  IsUnit ((fnpRootPoly X).eval y)

private theorem isUnit_natCast_of_lt_min {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) (h0 : 0 < d) (hd : d < min p q) : IsUnit (d : ZMod N) := by
  have cop : ∀ {r : ℕ}, r.Prime → d < r → d.Coprime r := fun hr hdr =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).2 fun hdvd => by
      have := Nat.le_of_dvd h0 hdvd; omega)
  subst hN
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.mul_right (cop hp (lt_of_lt_of_le hd (min_le_left _ _)))
    (cop hq (lt_of_lt_of_le hd (min_le_right _ _)))

private theorem isUnit_sub_of_lt_min {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) {a b : ZMod N} (ha : a.val < min p q) (hb : b.val < min p q)
    (hab : a ≠ b) : IsUnit (a - b) := by
  have : NeZero N := ⟨hN ▸ mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hval : a.val ≠ b.val := fun h => hab (ZMod.val_injective N h)
  rcases le_or_gt b.val a.val with h | h
  · have : a - b = ((a.val - b.val : ℕ) : ZMod N) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [this]
    exact isUnit_natCast_of_lt_min hp hq hN (by omega) (by omega)
  · have : a - b = -((b.val - a.val : ℕ) : ZMod N) := by
      rw [Nat.cast_sub h.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_sub]
    rw [this]
    exact (isUnit_natCast_of_lt_min hp hq hN (by omega) (by omega)).neg

/-- The domain guard holds for small elements. For `N = p * q` with `p, q` prime, if every
element of `insert y X` has least representative below `min p q` and `y ∉ X`, then `P_X(y)` is a
unit of `ZMod N`. -/
theorem fnpUnitGuard_of_lt_min_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N = p * q) {X : Finset (ZMod N)} {y : ZMod N}
    (hlt : ∀ z ∈ insert y X, z.val < min p q) (hy : y ∉ X) : fnpUnitGuard X y := by
  rw [fnpUnitGuard, fnpRootPoly_eval]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun x hx => ?_
  exact isUnit_sub_of_lt_min hp hq hN (hlt y (Finset.mem_insert_self _ _))
    (hlt x (Finset.mem_insert_of_mem hx)) fun h => hy (h ▸ hx)

variable [NeZero N]

/-! ### Paillier ciphertext algebra on supports -/

private theorem one_mem_support_paillierEncrypt :
    (1 : (ZMod (N ^ 2))ˣ) ∈ (ProbComp.eval (paillierEncrypt N 0)).support :=
  mem_support_paillierEncrypt.2 ⟨1, by rw [ofAdd_zero, map_one, map_one, one_mul]⟩

private theorem mul_mem_support_paillierEncrypt {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (h₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (h₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    c₁ * c₂ ∈ (ProbComp.eval (paillierEncrypt N (m₁ + m₂))).support := by
  obtain ⟨r₁, rfl⟩ := mem_support_paillierEncrypt.1 h₁
  obtain ⟨r₂, rfl⟩ := mem_support_paillierEncrypt.1 h₂
  refine mem_support_paillierEncrypt.2 ⟨r₁ * r₂, ?_⟩
  rw [ofAdd_add, map_mul (Paillier.oneAddPowHom N), map_mul (Paillier.powSelfHom N),
    mul_mul_mul_comm]

private theorem pow_mem_support_paillierEncrypt {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (h : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (k : ℕ) :
    c ^ k ∈ (ProbComp.eval (paillierEncrypt N ((k : ZMod N) * m))).support := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.1 h
  refine mem_support_paillierEncrypt.2 ⟨r ^ k, ?_⟩
  rw [mul_pow, ← map_pow (Paillier.oneAddPowHom N), ← map_pow (Paillier.powSelfHom N),
    ← ofAdd_nsmul, nsmul_eq_mul]

private theorem prod_mem_support_paillierEncrypt {ι : Type} (s : Finset ι)
    {c : ι → (ZMod (N ^ 2))ˣ} {m : ι → ZMod N}
    (h : ∀ i ∈ s, c i ∈ (ProbComp.eval (paillierEncrypt N (m i))).support) :
    ∏ i ∈ s, c i ∈ (ProbComp.eval (paillierEncrypt N (∑ i ∈ s, m i))).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_support_paillierEncrypt
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_support_paillierEncrypt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Decrypting any encryption of `m` gives `m`, as a distribution. -/
private theorem map_paillierDecrypt_paillierEncrypt (hcop : N.Coprime N.totient) (m : ZMod N) :
    (ProbComp.eval (paillierEncrypt N m)).map (paillierDecrypt N N.totient) = PMF.pure m := by
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, paillierDecrypt_oneAddPowHom_mul hcop, toAdd_ofAdd, PMF.bind_const]

/-! ### The FNP '04 protocol at a fixed modulus -/

/-- Encrypt a vector of plaintexts coordinatewise with independent Paillier randomness. -/
@[expose] noncomputable def paillierEncryptVec {n : ℕ} (a : Fin n → ZMod N) :
    ProbComp (Fin n → (ZMod (N ^ 2))ˣ) :=
  OracleComp.pi fun i => paillierEncrypt N (a i)

/-- Client message: Paillier encryptions of the `nX + 1` coefficients of `P_X`. -/
@[expose] noncomputable def fnpClientMsg (nX : ℕ) (X : Finset (ZMod N)) :
    ProbComp (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) :=
  paillierEncryptVec fun i => (fnpRootPoly X).coeff i

/-- Homomorphic evaluation: `Enc(P(y)) = ∏ᵢ Enc(aᵢ) ^ (yⁱ)`. -/
@[expose] def fnpHomEval {n : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ) (y : ZMod N) : (ZMod (N ^ 2))ˣ :=
  ∏ i : Fin n, c i ^ (y ^ (i : ℕ)).val

/-- Server response to one element `y`: `Enc(r · P(y) + y)` for a uniform `r ∈ ZMod N`. -/
@[expose] noncomputable def fnpServerRespOne {n : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ) (y : ZMod N) :
    ProbComp (ZMod (N ^ 2))ˣ := do
  let r ← ProbComp.uniform (ZMod N)
  let encY ← paillierEncrypt N y
  return fnpHomEval c y ^ r.val * encY

/-- Server response: one response per server element, in uniformly random order. -/
@[expose] noncomputable def fnpServerResp {n nY : ℕ} (c : Fin n → (ZMod (N ^ 2))ˣ)
    (ys : Fin nY → ZMod N) : ProbComp (Fin nY → (ZMod (N ^ 2))ˣ) := do
  let resp ← OracleComp.pi fun j => fnpServerRespOne c (ys j)
  let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
  return resp ∘ π

/-- Client output: the decrypted responses that lie in `X`. -/
@[expose] noncomputable def fnpClientOutput {nY : ℕ} (X : Finset (ZMod N))
    (resp : Fin nY → (ZMod (N ^ 2))ˣ) : Finset (ZMod N) :=
  (Finset.univ.image fun j => paillierDecrypt N N.totient (resp j)).filter (· ∈ X)

/-- A full honest run of the FNP '04 protocol on client set `X` and server elements `ys`. -/
@[expose] noncomputable def fnpRun (nX : ℕ) {nY : ℕ} (X : Finset (ZMod N))
    (ys : Fin nY → ZMod N) : ProbComp (Finset (ZMod N)) := do
  let c ← fnpClientMsg nX X
  let resp ← fnpServerResp c ys
  return fnpClientOutput X resp

/-- An honest client message encrypts each coefficient of `P_X`. -/
private theorem mem_support_fnpClientMsg {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} :
    c ∈ (ProbComp.eval (fnpClientMsg nX X)).support ↔
      ∀ i : Fin (nX + 1),
        c i ∈ (ProbComp.eval (paillierEncrypt N ((fnpRootPoly X).coeff i))).support :=
  ProbComp.mem_support_pi_iff _ _

/-- The homomorphic evaluation of an honest client message is an encryption of `P_X(y)`. -/
theorem mem_support_fnpHomEval {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) (y : ZMod N) :
    fnpHomEval c y ∈ (ProbComp.eval (paillierEncrypt N ((fnpRootPoly X).eval y))).support := by
  rw [← sum_coeff_fnpRootPoly hX]
  have h := prod_mem_support_paillierEncrypt (Finset.univ : Finset (Fin (nX + 1)))
    (c := fun i : Fin (nX + 1) => c i ^ (y ^ (i : ℕ)).val)
    (m := fun i : Fin (nX + 1) => (((y ^ (i : ℕ)).val : ℕ) : ZMod N) * (fnpRootPoly X).coeff i)
    fun i _ => pow_mem_support_paillierEncrypt (mem_support_fnpClientMsg.1 hc i) _
  simpa only [fnpHomEval, ZMod.natCast_zmod_val, mul_comm] using h

/-- Homomorphic polynomial evaluation decrypts to `P_X(y)`. -/
theorem paillierDecrypt_fnpHomEval (hcop : N.Coprime N.totient) {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) (y : ZMod N) :
    paillierDecrypt N N.totient (fnpHomEval c y) = (fnpRootPoly X).eval y :=
  paillierDecrypt_of_mem_support hcop (mem_support_fnpHomEval hc hX y)

/-- The server response to `y` is a fresh encryption of `r · P_X(y) + y` for uniform `r`. -/
theorem eval_fnpServerRespOne {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) (y : ZMod N) :
    ProbComp.eval (fnpServerRespOne c y) = (PMF.uniformOfFintype (ZMod N)).bind fun r =>
      ProbComp.eval (paillierEncrypt N (r * (fnpRootPoly X).eval y + y)) := by
  simp only [fnpServerRespOne, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  congr 1 with r : 1
  have h := pow_mem_support_paillierEncrypt (mem_support_fnpHomEval hc hX y) r.val
  rw [ZMod.natCast_zmod_val] at h
  rw [← eval_mul_paillierEncrypt h y]
  exact PMF.bind_pure_comp _ _

/-- Zero false negatives, one element: for `y ∈ X` the response decrypts to `y` with
probability `1`. -/
theorem map_paillierDecrypt_fnpServerRespOne_of_mem (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hy : y ∈ X) :
    (ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient) = PMF.pure y := by
  rw [eval_fnpServerRespOne hc hX, fnpRootPoly_eval_eq_zero_of_mem hy]
  simp only [mul_zero, zero_add, PMF.bind_const, map_paillierDecrypt_paillierEncrypt hcop]

/-- Under the domain guard, `r ↦ r · P_X(y) + y` permutes `ZMod N`. -/
private theorem uniform_bind_affine {β : Type} {u : ZMod N} (hu : IsUnit u) (y : ZMod N)
    (f : ZMod N → PMF β) :
    ((PMF.uniformOfFintype (ZMod N)).bind fun r => f (r * u + y)) =
      (PMF.uniformOfFintype (ZMod N)).bind f := by
  have hbij : Function.Bijective fun r : ZMod N => r * u + y :=
    Finite.injective_iff_bijective.1 fun a b hab =>
      hu.mul_left_injective (add_right_cancel hab)
  exact PMF.uniformOfFintype_bind_bijective hbij fun _ => rfl

/-- Under the domain guard, the response to `y` is an encryption of a uniform plaintext. -/
theorem eval_fnpServerRespOne_of_isUnit {nX : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) {y : ZMod N} (hu : fnpUnitGuard X y) :
    ProbComp.eval (fnpServerRespOne c y) = (PMF.uniformOfFintype (ZMod N)).bind fun u =>
      ProbComp.eval (paillierEncrypt N u) := by
  rw [eval_fnpServerRespOne hc hX]
  exact uniform_bind_affine hu y fun u => ProbComp.eval (paillierEncrypt N u)

/-- Under the domain guard, the response to `y` decrypts to a uniform element of `ZMod N`. -/
theorem map_paillierDecrypt_fnpServerRespOne_of_isUnit (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hu : fnpUnitGuard X y) :
    (ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient) =
      PMF.uniformOfFintype (ZMod N) := by
  rw [eval_fnpServerRespOne_of_isUnit hc hX hu, PMF.map_bind]
  simp only [map_paillierDecrypt_paillierEncrypt hcop]
  exact PMF.bind_pure _

/-- Exact false-positive probability: for `y` satisfying the domain guard, the response to
`y` decrypts into `X` with probability exactly `|X| / N`. -/
theorem toOuterMeasure_map_paillierDecrypt_fnpServerRespOne (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hu : fnpUnitGuard X y) :
    ((ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient)).toOuterMeasure
      (X : Set (ZMod N)) = (X.card : ℝ≥0∞) / N := by
  classical
  rw [map_paillierDecrypt_fnpServerRespOne_of_isUnit hcop hc hX hu,
    PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
  congr 2
  simp

/-! ### Correctness of the full protocol -/

omit [NeZero N] in
/-- Permuting the responses does not change the client output. -/
theorem fnpClientOutput_comp_perm {nY : ℕ} (X : Finset (ZMod N))
    (resp : Fin nY → (ZMod (N ^ 2))ˣ) (π : Equiv.Perm (Fin nY)) :
    fnpClientOutput X (resp ∘ π) = fnpClientOutput X resp := by
  ext v
  simp only [fnpClientOutput, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨⟨j, hj⟩, hv⟩
    exact ⟨⟨π j, hj⟩, hv⟩
  · rintro ⟨⟨j, hj⟩, hv⟩
    exact ⟨⟨π.symm j, by simpa using hj⟩, hv⟩

/-- The output law of an honest run: the random order of the responses is irrelevant. -/
theorem eval_fnpRun (nX : ℕ) {nY : ℕ} (X : Finset (ZMod N)) (ys : Fin nY → ZMod N) :
    ProbComp.eval (fnpRun nX X ys) = (ProbComp.eval (fnpClientMsg nX X)).bind fun c =>
      (PMF.pi fun j => ProbComp.eval (fnpServerRespOne c (ys j))).map (fnpClientOutput X) := by
  simp only [fnpRun, fnpServerResp, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    ProbComp.eval_pi, PMF.bind_bind, PMF.pure_bind, fnpClientOutput_comp_perm, PMF.bind_const]
  rfl

/-- The response to a client element always decrypts to that element. -/
private theorem paillierDecrypt_eq_of_mem_support_of_mem (hcop : N.Coprime N.totient) {nX : ℕ}
    {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support) (hX : X.card ≤ nX) {y : ZMod N}
    (hy : y ∈ X) {ct : (ZMod (N ^ 2))ˣ}
    (hct : ct ∈ (ProbComp.eval (fnpServerRespOne c y)).support) :
    paillierDecrypt N N.totient ct = y := by
  have h : paillierDecrypt N N.totient ct ∈
      ((ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨ct, hct, rfl⟩
  rwa [map_paillierDecrypt_fnpServerRespOne_of_mem hcop hc hX hy, PMF.support_pure] at h

/-- Zero false negatives: every honest run outputs a superset of `X ∩ Y`. -/
theorem inter_image_subset_of_mem_support_fnpRun (hcop : N.Coprime N.totient) {nX nY : ℕ}
    {X : Finset (ZMod N)} (hX : X.card ≤ nX) (ys : Fin nY → ZMod N) {out : Finset (ZMod N)}
    (hout : out ∈ (ProbComp.eval (fnpRun nX X ys)).support) :
    X ∩ Finset.univ.image ys ⊆ out := by
  rw [eval_fnpRun, PMF.mem_support_bind_iff] at hout
  obtain ⟨c, hc, hout⟩ := hout
  obtain ⟨resp, hresp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hout
  rw [PMF.mem_support_pi_iff] at hresp
  intro v hv
  obtain ⟨hvX, hv⟩ := Finset.mem_inter.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
  simp only [fnpClientOutput, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨j, paillierDecrypt_eq_of_mem_support_of_mem hcop hc hX hvX (hresp j)⟩, hvX⟩

/-- Correctness error (union bound over the server elements outside `X`): when every such
element satisfies the domain guard, an honest run outputs exactly `X ∩ Y` except with probability
at most `|X| · #{j | yⱼ ∉ X} / N`. -/
theorem toOuterMeasure_fnpRun_ne_inter_le (hcop : N.Coprime N.totient) {nX nY : ℕ}
    {X : Finset (ZMod N)} (hX : X.card ≤ nX) (ys : Fin nY → ZMod N)
    (hguard : ∀ j, ys j ∉ X → fnpUnitGuard X (ys j)) :
    (ProbComp.eval (fnpRun nX X ys)).toOuterMeasure {out | out ≠ X ∩ Finset.univ.image ys} ≤
      (X.card * (Finset.univ.filter fun j => ys j ∉ X).card : ℝ≥0∞) / N := by
  set S := Finset.univ.filter fun j => ys j ∉ X with hS
  set ε : ℝ≥0∞ := (X.card * S.card : ℝ≥0∞) / N with hε
  have key : ∀ c ∈ (ProbComp.eval (fnpClientMsg nX X)).support,
      ((PMF.pi fun j => ProbComp.eval (fnpServerRespOne c (ys j))).map
        (fnpClientOutput X)).toOuterMeasure {out | out ≠ X ∩ Finset.univ.image ys} ≤ ε := by
    intro c hc
    set μ := PMF.pi fun j => ProbComp.eval (fnpServerRespOne c (ys j)) with hμ
    rw [PMF.toOuterMeasure_map_apply]
    calc μ.toOuterMeasure (fnpClientOutput X ⁻¹' {out | out ≠ X ∩ Finset.univ.image ys})
        ≤ μ.toOuterMeasure (⋃ j ∈ S, {resp | paillierDecrypt N N.totient (resp j) ∈ X}) := by
          refine PMF.toOuterMeasure_mono _ ?_
          rintro resp ⟨hne, hsupp⟩
          rw [hμ, PMF.mem_support_pi_iff] at hsupp
          have hdec : ∀ j, ys j ∈ X → paillierDecrypt N N.totient (resp j) = ys j := fun j hj =>
            paillierDecrypt_eq_of_mem_support_of_mem hcop hc hX hj (hsupp j)
          by_contra hcon
          apply hne
          ext v
          simp only [fnpClientOutput, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_inter]
          constructor
          · rintro ⟨⟨j, rfl⟩, hvX⟩
            by_cases hj : ys j ∈ X
            · exact ⟨hvX, j, (hdec j hj).symm⟩
            · exact absurd (Set.mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩,
                hvX⟩) hcon
          · rintro ⟨hvX, j, rfl⟩
            exact ⟨⟨j, hdec j hvX⟩, hvX⟩
      _ ≤ ∑ j ∈ S, μ.toOuterMeasure {resp | paillierDecrypt N N.totient (resp j) ∈ X} :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _j ∈ S, (X.card : ℝ≥0∞) / N := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : ys j ∉ X := (Finset.mem_filter.1 hj).2
          rw [← toOuterMeasure_map_paillierDecrypt_fnpServerRespOne hcop hc hX (hguard j hj'),
            PMF.toOuterMeasure_map_apply, ← PMF.pi_map_eval
              (fun j => ProbComp.eval (fnpServerRespOne c (ys j))) j,
            PMF.toOuterMeasure_map_apply]
          rfl
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm]
  rw [eval_fnpRun]
  refine (PMF.toOuterMeasure_bind_failure_le _ _ Set.univ _ ε fun c hc _ => key c hc).trans ?_
  simp

/-! ### Exact server privacy -/

/-- One simulated slot: an encryption of `v` for the label `some v`, and an encryption of a
uniform plaintext for the label `none`. -/
@[expose] noncomputable def fnpSimSlot : Option (ZMod N) → ProbComp (ZMod (N ^ 2))ˣ
  | some v => paillierEncrypt N v
  | none => do
      let u ← ProbComp.uniform (ZMod N)
      paillierEncrypt N u

/-- Ideal simulator for the client's view, from the intersection `I = X ∩ Y` and the server set
size `nY` alone: encryptions of the elements of `I` and of uniform plaintexts in the remaining
`nY - |I|` slots, in uniformly random order. -/
@[expose] noncomputable def fnpSim (I : Finset (ZMod N)) (nY : ℕ) :
    ProbComp (Fin nY → (ZMod (N ^ 2))ˣ) := do
  let resp ← OracleComp.pi fun i => fnpSimSlot I.toList[(i : ℕ)]?
  let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
  return resp ∘ π

omit [NeZero N] in
/-- Relabelling the slots of independently sampled, uniformly permuted responses does not change
their law. -/
private theorem ProbComp.eval_pi_perm {nY : ℕ} (f g : Fin nY → ProbComp (ZMod (N ^ 2))ˣ)
    (σ : Equiv.Perm (Fin nY)) (hfg : ∀ i, ProbComp.eval (g i) = ProbComp.eval (f (σ i))) :
    ProbComp.eval (do
        let resp ← OracleComp.pi g
        let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
        return resp ∘ π) =
      ProbComp.eval (do
        let resp ← OracleComp.pi f
        let π ← ProbComp.uniform (Equiv.Perm (Fin nY))
        return resp ∘ π) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, ProbComp.eval_pi]
  have hpi : (PMF.pi fun i => ProbComp.eval (g i)) =
      (PMF.pi fun i => ProbComp.eval (f i)).map fun b k => b (σ k) := by
    rw [funext hfg]
    exact (PMF.pi_map_piCongrLeft_symm (fun i => ProbComp.eval (f i)) σ).symm
  rw [hpi, PMF.bind_map]
  congr 1 with resp : 1
  exact PMF.uniformOfFintype_bind_bijective (Equiv.mulLeft σ).bijective fun _ => rfl

omit [NeZero N] in
/-- The real labels (`some y` for `y ∈ X`, `none` otherwise) are a rearrangement of the simulator
labels. -/
private theorem exists_perm_labels {nY : ℕ} (X : Finset (ZMod N)) {ys : Fin nY → ZMod N}
    (hys : Function.Injective ys) :
    ∃ σ : Equiv.Perm (Fin nY), ∀ i,
      (if ys (σ i) ∈ X then some (ys (σ i)) else none) =
        (X ∩ Finset.univ.image ys).toList[(i : ℕ)]? := by
  classical
  set L := (X ∩ Finset.univ.image ys).toList with hL
  set l := List.ofFn ys with hl
  have hLle : L.length ≤ nY := by
    rw [hL, Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_image_le.trans (by simp))
  have hfilt : (l.filter fun y => decide (y ∈ X)).Perm L := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_ofFn.2 hys).filter _)
      (Finset.nodup_toList _)).2 fun a => ?_
    simp [List.mem_ofFn, and_comm]
  have hsplit := List.filter_append_perm (fun y => decide (y ∈ X)) l
  have hlen : (l.filter fun y => decide (y ∈ X)).length +
      (l.filter fun y => !decide (y ∈ X)).length = nY := by
    rw [← List.length_append, hsplit.length_eq, hl, List.length_ofFn]
  have hlabel : List.ofFn (fun j => if ys j ∈ X then some (ys j) else none) =
      l.map fun y => if y ∈ X then some y else none := by
    rw [hl, List.map_ofFn]
    rfl
  have hreal : (List.ofFn fun j => if ys j ∈ X then some (ys j) else none).Perm
      (L.map some ++ List.replicate (nY - L.length) none) := by
    rw [hlabel]
    refine (hsplit.map _).symm.trans ?_
    rw [List.map_append]
    refine List.Perm.append ?_ ?_
    · rw [List.map_congr_left (g := some) fun y hy => by
        simp only [List.mem_filter, decide_eq_true_eq] at hy; simp [hy.2]]
      exact hfilt.map _
    · rw [List.map_congr_left (g := fun _ => none) fun y hy => by
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
        simp [hy.2], List.map_const']
      have hlen' : (l.filter fun x => !decide (x ∈ X)).length = nY - L.length := by
        rw [← hfilt.length_eq, ← hlen, Nat.add_sub_cancel_left]
      exact hlen' ▸ List.Perm.refl _
  have hsim : List.ofFn (fun i : Fin nY => L[(i : ℕ)]?) =
      L.map some ++ List.replicate (nY - L.length) none := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    rw [List.getElem_ofFn]
    by_cases hi : i < L.length
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [hi]
    · rw [List.getElem_append_right (by simpa using hi)]
      simp [hi]
  refine (exists_apply_eq_iff_map_univ_eq (f := fun i : Fin nY => L[(i : ℕ)]?)
    (g := fun j => if ys j ∈ X then some (ys j) else none)).2 ?_
  simpa only [Fin.univ_val_map, hsim] using Multiset.coe_eq_coe.2 hreal.symm

/-- Concrete fixed-modulus step toward server privacy in [FreedmanNissimPinkas2004] (not the cited
result; the simulator has no efficiency claim, #5293): when the server elements are distinct and
every one outside `X` satisfies the domain guard, the client's view of the server response is
exactly the simulator's output from `X ∩ Y` and `nY` alone. -/
theorem eval_fnpServerResp_eq_eval_fnpSim {nX nY : ℕ} {X : Finset (ZMod N)}
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ} (hc : c ∈ (ProbComp.eval (fnpClientMsg nX X)).support)
    (hX : X.card ≤ nX) {ys : Fin nY → ZMod N} (hys : Function.Injective ys)
    (hguard : ∀ j, ys j ∉ X → fnpUnitGuard X (ys j)) :
    ProbComp.eval (fnpServerResp c ys) = ProbComp.eval (fnpSim (X ∩ Finset.univ.image ys) nY) := by
  obtain ⟨σ, hσ⟩ := exists_perm_labels X hys
  have hslot : ∀ j, ProbComp.eval (fnpServerRespOne c (ys j)) =
      ProbComp.eval (fnpSimSlot (if ys j ∈ X then some (ys j) else none)) := fun j => by
    by_cases hj : ys j ∈ X
    · simp only [hj, ↓reduceIte]
      rw [eval_fnpServerRespOne hc hX, fnpRootPoly_eval_eq_zero_of_mem hj]
      simp only [mul_zero, zero_add, PMF.bind_const, fnpSimSlot]
    · simp only [hj, ↓reduceIte]
      rw [eval_fnpServerRespOne_of_isUnit hc hX (hguard j hj)]
      simp only [fnpSimSlot, ProbComp.eval_bind, ProbComp.eval_uniform]
  unfold fnpServerResp fnpSim
  refine (ProbComp.eval_pi_perm (fun j => fnpServerRespOne c (ys j)) _ σ fun i => ?_).symm
  rw [hslot, hσ]

/-! ### Client privacy: the coefficient hybrid -/

/-- The `k`-th hybrid game of a distinguisher `D` on encrypted vectors under encryption law `enc`:
the plaintext vector is `Game.hybridFamily a₀ a₁ k` (`a₁` below index `k`, `a₀` from index `k`
on). -/
private noncomputable def fnpHybridGame {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool)
    (enc : ZMod N → ProbComp (ZMod (N ^ 2))ˣ := paillierEncrypt N) (k : ℕ) : PMF Bool :=
  ProbComp.eval ((OracleComp.pi fun i => enc (Game.hybridFamily a₀ a₁ k i)) >>= D)

/-- The chosen-plaintext reduction that embeds its challenge in slot `k` of the `k`-th hybrid. -/
private noncomputable def fnpSlotAdversary {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (k : Fin n)
    (enc : ZMod N → ProbComp (ZMod (N ^ 2))ˣ := paillierEncrypt N) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool Unit where
  choose _ := pure (⟨a₀ k, a₁ k⟩, ())
  guess _ ct := do
    let rest ← OracleComp.pi fun i => enc (Game.hybridFamily a₀ a₁ k.val i)
    D (Function.update rest k ct)

/-- The single hybrid reduction: draw a uniform index `k` below `capacity`, ask for the pair
`(a₀ k, a₁ k)` when `k < n`, and embed the challenge ciphertext in slot `k` of a fresh
coordinatewise encryption (via `enc`) of the `k`-th hybrid vector `Game.hybridFamily a₀ a₁ k`.
Indices `k ≥ n` reject with `false`, allowing a power-of-two `capacity ≥ n` for strict-PPT dyadic
sampling. -/
@[expose] noncomputable def fnpHybridAdversary {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool)
    (enc : ZMod N → ProbComp (ZMod (N ^ 2))ˣ := paillierEncrypt N)
    (capacity : ℕ := n) [NeZero capacity] :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool (Fin capacity) where
  choose _ := do
    let k ← ProbComp.uniform (Fin capacity)
    if hk : k.val < n then
      return (⟨a₀ ⟨k.val, hk⟩, a₁ ⟨k.val, hk⟩⟩, k)
    else
      return (⟨0, 0⟩, k)
  guess k ct :=
    if hk : k.val < n then do
      let rest ← OracleComp.pi fun i => enc (Game.hybridFamily a₀ a₁ k.val i)
      D (Function.update rest ⟨k.val, hk⟩ ct)
    else
      pure false

/-- The reduction at slot `k` plays hybrid `k` for challenge bit `false` and hybrid `k + 1` for
challenge bit `true`. -/
private theorem eval_lrExperiment_fnpSlotAdversary {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) (k : Fin n)
    (enc : ZMod N → ProbComp (ZMod (N ^ 2))ˣ) (b : Bool) :
    ProbComp.eval
        (lrExperiment (fun _ _ _ => true) (fun _ m => enc m)
          (fnpSlotAdversary a₀ a₁ D k enc) b N) =
      fnpHybridGame a₀ a₁ D enc (k + if b then 1 else 0) := by
  simp only [eval_lrExperiment, fnpSlotAdversary, ProbComp.eval_pure, PMF.pure_bind, ite_true,
    ProbComp.eval_bind, ProbComp.eval_pi, fnpHybridGame]
  refine (PMF.bind_pi_function_update
    (fun i => ProbComp.eval (enc (Game.hybridFamily a₀ a₁ k.val i))) k _
    fun v => ProbComp.eval (D v)).trans ?_
  congr 2
  cases b
  · refine (Function.comp_update (fun m => ProbComp.eval (enc m)) _ k (a₀ k)).symm.trans ?_
    rw [Game.update_hybridFamily_real]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rfl
  · refine (Function.comp_update (fun m => ProbComp.eval (enc m)) _ k (a₁ k)).symm.trans ?_
    rw [Game.update_hybridFamily_ideal]
    rfl

/-- Expanding the left-or-right experiment of `fnpHybridAdversary` over the uniformly sampled
slot index `k : Fin capacity`: indices `k < n` play hybrid `k + (if b then 1 else 0)` and
indices `k ≥ n` reject with `false`. -/
theorem eval_lrExperiment_fnpHybridAdversary {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool)
    (enc : ZMod N → ProbComp (ZMod (N ^ 2))ˣ) (capacity : ℕ) [NeZero capacity] (b : Bool) :
    ProbComp.eval
        (lrExperiment (fun _ _ _ => true) (fun _ m => enc m)
          (fnpHybridAdversary a₀ a₁ D enc capacity) b N) =
      (PMF.uniformOfFintype (Fin capacity)).bind fun k =>
        if k.val < n then
          ProbComp.eval
            ((OracleComp.pi fun i => enc (Game.hybridFamily a₀ a₁ (k.val + if b then 1 else 0) i))
              >>= D)
        else
          PMF.pure false := by
  simp only [eval_lrExperiment, fnpHybridAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_bind]
  refine congrArg _ (funext fun k => ?_)
  by_cases hk : k.val < n
  · have hslot := eval_lrExperiment_fnpSlotAdversary a₀ a₁ D ⟨k.val, hk⟩ enc b
    simp only [eval_lrExperiment, fnpSlotAdversary, ProbComp.eval_pure, PMF.pure_bind, ite_true,
      ProbComp.eval_bind, fnpHybridGame] at hslot
    simpa only [hk, ↓reduceDIte, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      ProbComp.eval_bind] using hslot
  · simp only [hk, ↓reduceDIte, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]

/-- Signed hybrid identity for coordinatewise encryption under any `enc` and padding capacity
`capacity ≥ n`: the signed acceptance gap between encrypting `a₀` and `a₁` is `capacity` times
the signed gap of `fnpHybridAdversary`. -/
theorem succProbability_encryptVec_sub_eq {n : ℕ} (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool)
    (enc : ZMod N → ProbComp (ZMod (N ^ 2))ˣ) (capacity : ℕ) [NeZero capacity]
    (hcap : n ≤ capacity) :
    (Game.succProbability (ProbComp.eval ((OracleComp.pi fun i => enc (a₀ i)) >>= D)) : ℝ) -
        Game.succProbability (ProbComp.eval ((OracleComp.pi fun i => enc (a₁ i)) >>= D)) =
      (capacity : ℝ) *
        (Game.succProbability
            (ProbComp.eval (lrExperiment (fun _ _ _ => true) (fun _ m => enc m)
              (fnpHybridAdversary a₀ a₁ D enc capacity) false N)) -
          Game.succProbability
            (ProbComp.eval (lrExperiment (fun _ _ _ => true) (fun _ m => enc m)
              (fnpHybridAdversary a₀ a₁ D enc capacity) true N))) := by
  have h0 : ProbComp.eval ((OracleComp.pi fun i => enc (a₀ i)) >>= D) =
      fnpHybridGame a₀ a₁ D enc 0 := by
    rw [fnpHybridGame, Game.hybridFamily_zero]
  have hn : ProbComp.eval ((OracleComp.pi fun i => enc (a₁ i)) >>= D) =
      fnpHybridGame a₀ a₁ D enc n := by
    rw [fnpHybridGame, Game.hybridFamily_self]
  rw [h0, hn, Game.succProbability_hybrid_average _ n capacity hcap]
  simp only [eval_lrExperiment_fnpHybridAdversary, Bool.false_eq_true, ↓reduceIte, add_zero,
    fnpHybridGame]

/-- Hybrid bound, exact form: the advantage of `D` is exactly `n` times the chosen-plaintext
advantage of the single reduction `fnpHybridAdversary`. -/
theorem advantage_paillierEncryptVec_eq {n : ℕ} [NeZero n] (a₀ a₁ : Fin n → ZMod N)
    (D : (Fin n → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    Game.advantage (ProbComp.eval (paillierEncryptVec a₀ >>= D))
        (ProbComp.eval (paillierEncryptVec a₁ >>= D)) =
      n * paillierCPAAdvantage N (fnpHybridAdversary a₀ a₁ D) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, Game.coe_advantage, paillierCPAAdvantage, Experiment.advantage,
    Game.coe_advantage, NNReal.coe_natCast, paillierEncryptVec, paillierEncryptVec,
    paillierCPAExperiment, paillierCPAExperiment,
    succProbability_encryptVec_sub_eq a₀ a₁ D (paillierEncrypt N) n le_rfl,
    abs_mul, Nat.abs_cast]

/-- The client-privacy advantage of a distinguisher `D` on the client message (the server's only
received message in the semi-honest protocol) between the client messages for two sets `X₀` and
`X₁`. -/
@[expose] noncomputable def fnpClientAdvantage (nX : ℕ) (X₀ X₁ : Finset (ZMod N))
    (D : (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (fnpClientMsg nX X₀ >>= D))
    (ProbComp.eval (fnpClientMsg nX X₁ >>= D))

/-- Concrete fixed-modulus step toward client privacy in [FreedmanNissimPinkas2004] (not the cited
result; no efficiency claim for the reduction, #5293): distinguishing the client messages of two
sets is exactly `nX + 1` times the chosen-plaintext advantage of the single reduction
`fnpHybridAdversary`. The padding to `nX + 1` coefficients hides `|X|` as long as `|X| ≤ nX`. -/
theorem fnpClientAdvantage_eq (nX : ℕ) (X₀ X₁ : Finset (ZMod N))
    (D : (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    fnpClientAdvantage nX X₀ X₁ D = (nX + 1) * paillierCPAAdvantage N
      (fnpHybridAdversary (fun i => (fnpRootPoly X₀).coeff i)
        (fun i => (fnpRootPoly X₁).coeff i) D) := by
  rw [fnpClientAdvantage, fnpClientMsg, fnpClientMsg, advantage_paillierEncryptVec_eq]
  push_cast
  rfl

/-- Concrete fixed-modulus advantage step toward client privacy from DCR in
[FreedmanNissimPinkas2004] (not the cited result; no DCR assumption is applied and no efficiency
claim is made for the reductions, #5293): the client-message advantage is at most `nX + 1` times
the sum of the DCR advantages of the two distinguishers `paillierToDCR` builds from
`fnpHybridAdversary`. -/
theorem fnpClientAdvantage_le_dcrAdvantage (nX : ℕ) (X₀ X₁ : Finset (ZMod N))
    (D : (Fin (nX + 1) → (ZMod (N ^ 2))ˣ) → ProbComp Bool) :
    fnpClientAdvantage nX X₀ X₁ D ≤ (nX + 1) *
      (dcrAdvantage N (paillierToDCR N (fnpHybridAdversary (fun i => (fnpRootPoly X₀).coeff i)
          (fun i => (fnpRootPoly X₁).coeff i) D) false) +
        dcrAdvantage N (paillierToDCR N (fnpHybridAdversary (fun i => (fnpRootPoly X₀).coeff i)
          (fun i => (fnpRootPoly X₁).coeff i) D) true)) :=
  (fnpClientAdvantage_eq nX X₀ X₁ D).le.trans
    (mul_le_mul_right (paillierCPAAdvantage_le_dcrAdvantage _) _)

end Cslib.Crypto.Protocols.FNPPSI
