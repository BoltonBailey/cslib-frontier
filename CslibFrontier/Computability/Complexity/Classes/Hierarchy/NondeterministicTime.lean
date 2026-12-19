/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonalVerifier
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonalBounds
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen

/-!
# A nondeterministic time hierarchy by lazy diagonalization

For every degree `d`, nondeterministic time `O((n + 1) ^ d)` is strictly contained in
nondeterministic time `O((n + 1) ^ e)` on bit strings whenever `6 * d + 14 ≤ e`
(`Cslib.Complexity.NTIME_succ_pow_ssubset_NTIME_succ_pow_of_le`). This is a coarse form of the
nondeterministic time hierarchy theorem [Arora and Barak, Theorem 3.3][AroraBarak07], proved by
lazy diagonalization [Žák][Zak1983]. The separating problem is explicit: the lazy diagonal
`Cslib.Complexity.lazyDiagonal d`.

## The lazy diagonal

The lazy diagonal is the generic construction `Cslib.Complexity.Diagonal.lazyLanguage` with
certificates of length `certLen d m = (m + 1) ^ (d + 2)` on words of length `m`, and the clock
`clock d m = (m + 1) ^ (d + 3)` as both the step budget on the input `y` (`clock d y.length`) and
the horizon: the interval of a word `w` ends below `2 ^ clock d P`, where `P = 2 * w.length + 1`.

* **Upper bound** (`Cslib.Complexity.lazyDiagonal_mem_NTIME`). Guess the certificate and run the
  verifier (`Cslib.Complexity.setOf_exists_mem_NTIME`). The simulation takes time
  `O((n + 1) ^ (6 * d + 14))`: polynomial in the input, the certificate and the clock, through the
  native universal machine. The brute force takes time `2 ^ O((P + 1) ^ (d + 2))`
  (`Cslib.Complexity.exists_computableInO_any_enumList`), which is `O(n)` at the end of the
  interval, where `n + 1 = 2 ^ ((P + 1) ^ (d + 3))`.
* **Lower bound** (`Cslib.Complexity.lazyDiagonal_notMem_NTIME`). A verifier for a problem in
  `NTIME ((n + 1) ^ d)` accepts certificates of every length at least `c * (n + 1) ^ d + c`, and
  runs within `c₂` times its input length; `certLen d` and `clock d` eventually exceed both
  (`Cslib.Complexity.Diagonal.lazyLanguage_notMem_NTIME`).

The gap `6 * d + 14` is the polynomial overhead of the native universal machine and of the
certificate length, not the textbook `f (n + 1) = o (g n)`.

## Main definitions

* `Cslib.Complexity.LazyDiagonal.verifier`: the verifier of the lazy diagonal for degree `d`.
* `Cslib.Complexity.LazyDiagonal.cheap`, `Cslib.Complexity.LazyDiagonal.branchTime`: shared
  polynomial lazy-diagonal verifier resource bounds.
* `Cslib.Complexity.lazyDiagonal`: the lazy diagonal problem for degree `d`.

## Main results

* `Cslib.Complexity.LazyDiagonal.exists_le_certLen_clock`,
  `Cslib.Complexity.LazyDiagonal.computableInPolyTime_accepts`,
  `Cslib.Complexity.LazyDiagonal.exists_computableInO_verifier_of_endBranch`,
  `Cslib.Complexity.LazyDiagonal.exists_sampleVerify_bound`: shared polynomial lazy-diagonal
  parameter, simulation, verifier-assembly, and sample/guess-and-verify budget theorems.
* `Cslib.Complexity.lazyDiagonal_mem_NTIME`: the lazy diagonal is in
  `NTIME ((n + 1) ^ (6 * d + 14))`.
* `Cslib.Complexity.lazyDiagonal_notMem_NTIME`: the lazy diagonal is not in `NTIME ((n + 1) ^ d)`.
* `Cslib.Complexity.NTIME_succ_pow_ssubset_NTIME_succ_pow_of_le`: the hierarchy.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace LazyDiagonal

/-- The certificate length of the lazy diagonal on words of length `m`: `(m + 1) ^ (d + 2)`. -/
def certLen (d m : ℕ) : ℕ := (m + 1) ^ (d + 2)

/-- The clock of the lazy diagonal on words of length `m`: `(m + 1) ^ (d + 3)`. It bounds the
simulated steps on `m`, and the interval of lengths starting at `m` ends below `2 ^ clock d m`. -/
def clock (d m : ℕ) : ℕ := (m + 1) ^ (d + 3)

/-- The machine described by `c`, run as a verifier on the pair `(y, v)` for `clock d y.length`
steps with the universal function, has halted with output `[true]`. -/
def accepts (d : ℕ) : List Bool → List Bool → List Bool → Bool :=
  Diagonal.lazyAccepts fun y _ => clock d y.length

/-- **The verifier of the lazy diagonal** (`Cslib.Complexity.Diagonal.lazyVerifier`) with the
budget `clock d y.length` for the input `y`, certificates of length `certLen d` and horizon
`clock d`. -/
def verifier (d : ℕ) : List Bool × List Bool → Bool :=
  Diagonal.lazyVerifier (fun y _ => clock d y.length) (certLen d) (clock d)

end LazyDiagonal

open LazyDiagonal

/-- **The lazy diagonal language** for degree `d`: the words `x` with a certificate of length
`(x.length + 2) ^ (d + 2)` accepted by `Cslib.Complexity.LazyDiagonal.verifier d`. -/
def lazyDiagonal (d : ℕ) : Set (List Bool) :=
  Diagonal.lazyLanguage (fun y _ => clock d y.length) (certLen d) (clock d)

/-! ### The lazy diagonal is not in `NTIME ((n + 1) ^ d)` -/

/-- The lengths at which certificates of length `certLen d m` and `clock d m` simulated steps
suffice for a verifier with constants `c` and `c₂`. -/
theorem LazyDiagonal.exists_le_certLen_clock (d c c₂ : ℕ) : ∃ M, ∀ m, M ≤ m →
    c * (m + 1) ^ d + c ≤ certLen d m ∧ c₂ * (2 * m + 1 + certLen d m + 1) ≤ clock d m := by
  refine ⟨2 * c + 3 * c₂, fun m hm => ?_⟩
  have hX : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hsq : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  refine ⟨?_, ?_⟩
  · have h₁ : c * (m + 1) ^ d + c ≤ 2 * c * (m + 1) ^ d := by nlinarith only [hX]
    exact h₁.trans ((Nat.mul_le_mul_right _ ((by omega : 2 * c ≤ m + 1).trans hsq)).trans_eq
      (by simp only [certLen]; ring))
  · set Y := certLen d m
    have hY : m + 1 ≤ Y := hsq.trans ((Nat.le_mul_of_pos_left _ hX).trans_eq
      (by simp only [Y, certLen]; ring))
    have h₁ : c₂ * (2 * m + 1 + Y + 1) ≤ 3 * c₂ * Y := by nlinarith only [hY]
    exact h₁.trans ((Nat.mul_le_mul_right Y (by omega : 3 * c₂ ≤ m + 1)).trans_eq
      (by simp only [Y, certLen, clock]; ring))

/-- **The lazy diagonal is not decidable in nondeterministic time `O((n + 1) ^ d)`**
(`Cslib.Complexity.Diagonal.lazyLanguage_notMem_NTIME`): certificates of length `certLen d m` and
`clock d m` simulated steps eventually suffice for a verifier of a problem in that class. -/
theorem lazyDiagonal_notMem_NTIME (d : ℕ) :
    lazyDiagonal d ∉ NTIME encBits fun n => (n + 1) ^ d :=
  Diagonal.lazyLanguage_notMem_NTIME
    (fun c => (LazyDiagonal.exists_le_certLen_clock d c 0).imp fun _ h m hm => (h m hm).1)
    (fun c₂ => (LazyDiagonal.exists_le_certLen_clock d 0 c₂).imp fun _ h y v hy hv => by
      have := (h y.length hy).2
      enc_len [hv])
    fun P => (Nat.le_self_pow (by omega) (P + 1)).trans_lt Nat.lt_two_pow_self

/-! ### Shared polynomial lazy-diagonal verifier and budget bounds -/

/-- The bound on the simulation of `Cslib.Complexity.LazyDiagonal.accepts`, for a decoder of
degree below `D`. -/
def LazyDiagonal.accBound (d D : ℕ) (code y v : List Bool) : ℕ :=
  ((code.length + 1) ^ D + y.length + v.length + 1) ^ 4 * (y.length + 1) ^ (2 * d + 6)

/-- The binary length of the clock is linear in the length of the input. -/
private theorem length_encNat_clock_le (d y : ℕ) :
    (encNat ((y + 1) ^ (d + 3))).length ≤ (d + 3) * (y + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)

/-- The simulation runs within time polynomial in the description, the input and the
certificate. -/
private theorem exists_computableInO_accepts (d : ℕ) : ∃ D, ComputableInOWithOutput
    (fun q : List Bool × List Bool × List Bool => accepts d q.1 q.2.1 q.2.2)
    (encProd encBits (encProd encBits encBits)) encBool
    (fun q => LazyDiagonal.accBound d D q.1 q.2.1 q.2.2)
    (fun q => LazyDiagonal.accBound d D q.1 q.2.1 q.2.2) := by
  have hclock := (timeConstructible_succ_pow (d + 3)).computableInO.comp
    ((ComputableInOWithOutput.snd encBits (encProd encBits encBits)).fst')
  obtain ⟨D, h⟩ := Diagonal.exists_computableInO_lazyAccepts
    (fun y _ => (y.length + 1) ^ (d + 3)) d hclock
    (fun y v => (length_encNat_clock_le d y.length).trans
      ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
        (Nat.mul_le_mul_left (d + 4) (by omega))))
    (fun y v => Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hring : 2 * d + 6 = (d + 3) * 2 := by omega
  have e (q : List Bool × List Bool × List Bool) :
      ((q.1.length + 1) ^ D + q.2.1.length + q.2.2.length + 1) ^ 4 *
        ((q.2.1.length + 1) ^ (d + 3)) ^ 2 ≤ LazyDiagonal.accBound d D q.1 q.2.1 q.2.2 :=
    le_of_eq (by rw [LazyDiagonal.accBound, hring, pow_mul])
  exact ⟨D, (h.mono_le e e).of_enc_eq fun _ => rfl⟩

/-- The universal simulation `Cslib.Complexity.LazyDiagonal.accepts d` is computable in polynomial
time in the encoded description, input, and certificate/coin string. -/
theorem LazyDiagonal.computableInPolyTime_accepts (d : ℕ) :
    ComputableInPolyTime (fun (code, y, v) => accepts d code y v)
      (encProd encBits (encProd encBits encBits)) encBool := by
  obtain ⟨D, hacc⟩ := exists_computableInO_accepts d
  have hpoly : PolyBounded
      (fun q : List Bool × List Bool × List Bool =>
        (encProd encBits (encProd encBits encBits) q).length)
      (fun q => LazyDiagonal.accBound d D q.1 q.2.1 q.2.2) := by
    growth_poly [LazyDiagonal.accBound]
  exact hacc.computableInPolyTime hpoly hpoly

/-- The brute force at the end of an interval runs within time exponential in the description,
the input and the certificate length. -/
private theorem exists_computableInO_brute (d : ℕ) : ∃ K, ComputableInOWithOutput
    (fun q : List Bool × List Bool =>
      (Cslib.BitString.enumList (certLen d q.2.length)).any (accepts d q.1 q.2))
    (encProd encBits encBits) encBool
    (fun q => 2 ^ (K * ((encProd encBits encBits q).length + certLen d q.2.length)))
    (fun q => 2 ^ (K * ((encProd encBits encBits q).length + certLen d q.2.length))) :=
  Diagonal.exists_computableInO_lazyBrute (LazyDiagonal.computableInPolyTime_accepts d)
    ComputableInPolyTime.id' (by fun_prop [certLen])

/-- The cost of the tests of the verifier: quadratic in the encoded input, times a power of the
length of the input that pays for the clock in unary. -/
def LazyDiagonal.cheap (d : ℕ) (p : List Bool × List Bool) : ℕ :=
  ((encProd encBits encBits p).length + 1) ^ 2 * ((p.1.length + 1) ^ (d + 3)) ^ 2

/-- The branch-sensitive verifier time bound for degree `d`, decoder degree `D`, and
end-of-interval exponent `K`. -/
def LazyDiagonal.branchTime (d D K : ℕ) (p : List Bool × List Bool) : ℕ :=
  cheap d p + if Diagonal.shortDesc (undelimit p.1) then
    (cheap d p + if Nat.size (p.1.length + 1) ≤ clock d (2 * (undelimit p.1).length + 1) then
      cheap d p + accBound d D (undelimit (undelimit p.1)) (p.1 ++ [false]) p.2
    else (cheap d p + if Nat.size p.1.length ≤ clock d (2 * (undelimit p.1).length + 1) then
      cheap d p + 2 ^ (K * ((encProd encBits encBits (undelimit (undelimit p.1),
        delimit (undelimit p.1))).length + certLen d (2 * (undelimit p.1).length + 1)))
      else cheap d p))
    else cheap d p

/-- **Assemble a polynomial lazy-diagonal verifier for any end-of-interval decision `endBranch`**
computable within time `2 ^ (K * (|enc q| + certLen d q.2.length))`. Shared by the
nondeterministic (`lazyDiagonal`) and probabilistic-promise (`promiseLazyDiagonal`) hierarchies. -/
theorem LazyDiagonal.exists_computableInO_verifier_of_endBranch (d K : ℕ)
    {endBranch : List Bool × List Bool → Bool} {SR : List Bool × List Bool → ℕ}
    (hend : ComputableInOWithOutput endBranch (encProd encBits encBits) encBool
      (fun q => 2 ^ (K * ((encProd encBits encBits q).length + certLen d q.2.length))) SR) :
    ∃ (D : ℕ) (S : List Bool × List Bool → ℕ),
      ComputableInOWithOutput (fun p : List Bool × List Bool =>
        if Diagonal.shortDesc (undelimit p.1) then
          if Nat.size (p.1.length + 1) ≤ clock d (2 * (undelimit p.1).length + 1) then
            accepts d (undelimit (undelimit p.1)) (p.1 ++ [false]) p.2
          else if Nat.size p.1.length ≤ clock d (2 * (undelimit p.1).length + 1) then
            endBranch (undelimit (undelimit p.1), delimit (undelimit p.1))
          else false
        else false) (encProd encBits encBits) encBool (branchTime d D K) S := by
  obtain ⟨D, hacc⟩ := exists_computableInO_accepts d
  have hE := (ComputableInOWithOutput.natToUnary.mono_time 1 (T' := fun n => (n + 1) ^ 2)
    fun n => by nlinarith).comp ((timeConstructible_succ_pow (d + 3)).computableInO.comp
      (by fun_prop :
        ComputableInOWithOutput (fun p : List Bool × List Bool => delimit (undelimit p.1))
        (encProd encBits encBits) encBits _ _))
  set G := 2 ^ (d + 3)
  have hfacts (p : List Bool × List Bool) : (encProd encBits encBits p).length + 1 ≤ cheap d p ∧
      ((2 * (undelimit p.1).length + 1 + 1) ^ (d + 3) + 1) ^ 2 ≤ (G + 4) ^ 2 * cheap d p ∧
      (2 * (encProd encBits encBits p).length + 4 +
        (2 * (undelimit p.1).length + 1 + 1) ^ (d + 3)) ^ 2 ≤ (G + 4) ^ 2 * cheap d p := by
    have hu := length_undelimit_le p.1
    have hn : p.1.length ≤ (encProd encBits encBits p).length := by enc_len
    have hZ : (2 * (undelimit p.1).length + 1 + 1) ^ (d + 3) ≤
        2 ^ (d + 3) * (p.1.length + 1) ^ (d + 3) := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    exact cheap_aux G hn (Nat.one_le_pow _ _ (by omega)) hZ
  have hE' := hE.mono_time (T' := cheap d) (4 + 2 * (G + 4) ^ 2) fun p => by
    obtain ⟨hc, hs, _⟩ := hfacts p
    have hz := Nat.le_self_pow two_ne_zero
      ((2 * (undelimit p.1).length + 1 + 1) ^ (d + 3) + 1)
    have he : (4 + 2 * (G + 4) ^ 2) * (cheap d p + 1) =
        4 * cheap d p + 2 * ((G + 4) ^ 2 * cheap d p) + (4 + 2 * (G + 4) ^ 2) := by ring
    enc_len [Function.comp_apply] at hc ⊢
  obtain ⟨S₀, S₁, S₂, hc₀, hc₁', hc₂'⟩ := Diagonal.exists_computableInO_lazyTests
    (H := clock d) (hE'.of_enc_eq fun p => by
      simp only [Function.comp_apply, clock, length_delimit])
    (fun p => (hfacts p).1) (fun p => (hfacts p).2.2)
  obtain ⟨S, h⟩ := Diagonal.exists_computableInO_lazyBranch
    (β := fun y _ => clock d y.length) (H := clock d) hacc hend hc₀ hc₁' hc₂'
    (fun p => (hfacts p).1)
  exact ⟨D, S, by
    refine (h.of_enc_eq fun p => congrArg encBool <| by simp only [accepts]).mono_le
      (fun p => le_of_eq <| by simp only [branchTime, length_delimit]) (fun _ => le_rfl)⟩

/-- **Shared sample/guess-and-verify budget for degree `d`**: the certificate/coin length
`certLen d (x.length + 1)` is computable in unary, and its cost plus `branchTime d D K (x, v)`
is within `O((x.length + 1) ^ (6 * d + 14))` for every string `v` of length
`certLen d (x.length + 1)`. -/
theorem LazyDiagonal.exists_sampleVerify_bound (d D K : ℕ) :
    ∃ (Tℓ Sℓ : List Bool → ℕ) (C : ℕ),
      ComputableInOWithOutput (fun x : List Bool => certLen d (x.length + 1)) encBits encUnary
        Tℓ Sℓ ∧
      ∀ x v : List Bool, v.length = certLen d (x.length + 1) →
        (encBits x).length + Tℓ x + branchTime d D K (x, v) ≤
          C * (x.length + 1) ^ (6 * d + 14) + C := by
  have hℓ := ((ComputableInOWithOutput.natToUnary.mono_time 1 (T' := fun n => (n + 1) ^ 2)
    fun n => by nlinarith).comp ((timeConstructible_succ_pow (d + 2)).computableInO.comp
      (by fun_prop :
        ComputableInOWithOutput (fun x : List Bool => x ++ [false]) encBits encBits _ _))
    ).of_enc_eq (encC := encUnary) (g := fun x : List Bool => certLen d (x.length + 1))
      fun x => by simp [certLen]
  obtain ⟨CD, hCD⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := fun m => (m + 1) ^ D)
    (by fun_prop)
  set B₀ := 3 * K * (3 * K) ^ (d + 2) with hB₀
  set A₁ := 9 * 2 ^ (2 * d + 4) with hA₁
  set A₂ := (CD + 3) ^ 4 * 2 ^ (6 * d + 14) with hA₂
  set A₃ := 7 * 2 ^ (2 * d + 4) with hA₃
  refine ⟨_, _, 2 + A₃ + 4 * A₁ + A₂ + 2 ^ B₀, hℓ, fun x v hv => ?_⟩
  clear hℓ
  simp only [encBits_apply, branchTime]
  set n := x.length with hn
  set M := (n + 1) ^ (6 * d + 14)
  have h2 (k : ℕ) : (n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k :=
    (Nat.pow_le_pow_left (by omega) k).trans_eq (mul_pow 2 (n + 1) k)
  have hMk (k : ℕ) (hk : k ≤ 6 * d + 14) : (n + 1) ^ k ≤ M :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have hnM : n + 1 ≤ M := Nat.le_self_pow (Nat.succ_ne_zero _) _
  clear_value B₀ A₁ A₂ A₃ M
  have hTℓ : n + n + ((x ++ [false]).length + 1) ^ (d + 2) +
      (((fun x : List Bool => (x.length + 1) ^ (d + 2)) ∘ fun x => x ++ [false]) x + 1) ^ 2 ≤
        A₃ * M := by
    simp only [Function.comp_apply, List.length_append, List.length_singleton, add_assoc,
      Nat.reduceAdd, ← hn]
    have h₁ : n + 2 ≤ (n + 2) ^ (d + 2) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    have h₂ : ((n + 2) ^ (d + 2) + 1) ^ 2 ≤ 4 * (n + 2) ^ (2 * d + 4) :=
      (Nat.pow_le_pow_left (m := 2 * (n + 2) ^ (d + 2)) (by omega) 2).trans_eq (by ring)
    have h₃ : (n + 2) ^ (d + 2) ≤ (n + 2) ^ (2 * d + 4) := by gcongr <;> omega
    have h₄ : 7 * (n + 2) ^ (2 * d + 4) ≤ A₃ * M :=
      calc _ ≤ 7 * (2 ^ (2 * d + 4) * (n + 1) ^ (2 * d + 4)) := Nat.mul_le_mul_left _ (h2 _)
        _ = A₃ * (n + 1) ^ (2 * d + 4) := by rw [hA₃]; ring
        _ ≤ A₃ * M := Nat.mul_le_mul_left _ (hMk _ (by omega))
    omega
  have hcheap : cheap d (x, v) ≤ A₁ * M := by
    have hN : (encProd encBits encBits (x, v)).length + 1 ≤ 3 * (n + 2) ^ (d + 2) := by
      have : n + 2 ≤ (n + 2) ^ (d + 2) := Nat.le_self_pow (Nat.succ_ne_zero _) _
      enc_len [hv, certLen, ← hn, add_assoc, Nat.reduceAdd]
    calc cheap d (x, v) = ((encProd encBits encBits (x, v)).length + 1) ^ 2 *
          ((n + 1) ^ (d + 3)) ^ 2 := rfl
      _ ≤ (3 * (n + 2) ^ (d + 2)) ^ 2 * ((n + 1) ^ (d + 3)) ^ 2 := by gcongr
      _ = 9 * (n + 2) ^ (2 * d + 4) * (n + 1) ^ (2 * d + 6) := by ring
      _ ≤ 9 * (2 ^ (2 * d + 4) * (n + 1) ^ (2 * d + 4)) * (n + 1) ^ (2 * d + 6) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h2 _))
      _ = A₁ * (n + 1) ^ (4 * d + 10) := by rw [hA₁]; ring
      _ ≤ A₁ * M := Nat.mul_le_mul_left _ (hMk _ (by omega))
  have hacc (h₀ : Diagonal.shortDesc (undelimit x) = true) :
      accBound d D (undelimit (undelimit x)) (x ++ [false]) v ≤ A₂ * M := by
    have hs : 2 ^ (undelimit (undelimit x)).length ≤ (undelimit x).length := of_decide_eq_true h₀
    have hu := length_undelimit_le x
    have hD : ((undelimit (undelimit x)).length + 1) ^ D ≤ CD * n :=
      (hCD _).trans (Nat.mul_le_mul_left _ (hs.trans hu))
    have hb : ((undelimit (undelimit x)).length + 1) ^ D + (n + 1) + (n + 2) ^ (d + 2) + 1 ≤
        (CD + 3) * (n + 2) ^ (d + 2) :=
      LazyDiagonal.acceptance_input_bound hD
        (Nat.le_self_pow (Nat.succ_ne_zero _) _)
    calc accBound d D (undelimit (undelimit x)) (x ++ [false]) v =
          (((undelimit (undelimit x)).length + 1) ^ D + (n + 1) + (n + 2) ^ (d + 2) + 1) ^ 4 *
            (n + 2) ^ (2 * d + 6) := by
          simp only [accBound, List.length_append, List.length_singleton, hv, certLen, ← hn,
            add_assoc, Nat.reduceAdd]
      _ ≤ ((CD + 3) * (n + 2) ^ (d + 2)) ^ 4 * (n + 2) ^ (2 * d + 6) := by gcongr
      _ = (CD + 3) ^ 4 * (n + 2) ^ (6 * d + 14) := by ring
      _ ≤ (CD + 3) ^ 4 * (2 ^ (6 * d + 14) * (n + 1) ^ (6 * d + 14)) :=
          Nat.mul_le_mul_left _ (h2 _)
      _ ≤ (CD + 3) ^ 4 * (2 ^ (6 * d + 14) * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hMk _ le_rfl))
      _ = A₂ * M := by rw [hA₂]; ring
  have hbrute (h₁ : ¬Nat.size (n + 1) ≤ clock d (2 * (undelimit x).length + 1)) :
      2 ^ (K * ((encProd encBits encBits (undelimit (undelimit x), delimit (undelimit x))).length +
        certLen d (2 * (undelimit x).length + 1))) ≤ n + 1 + 2 ^ B₀ := by
    set P := 2 * (undelimit x).length + 1 with hP
    have hE : 2 ^ clock d P ≤ n + 1 := not_lt.mp (mt Nat.size_le.mpr h₁)
    have hc := length_undelimit_le (undelimit x)
    have hlen : K * ((encProd encBits encBits (undelimit (undelimit x),
      delimit (undelimit x))).length +
        certLen d P) ≤ 3 * K * (P + 1) ^ (d + 2) := by
      refine (Nat.mul_le_mul_left K (?_ : _ ≤ 3 * (P + 1) ^ (d + 2))).trans_eq (by ring)
      have : P + 1 ≤ (P + 1) ^ (d + 2) := Nat.le_self_pow (Nat.succ_ne_zero _) _
      enc_len [certLen]
    rcases le_or_gt (3 * K) (P + 1) with hK | hK
    · have hle : _ ≤ clock d P :=
        hlen.trans ((Nat.mul_le_mul_right _ hK).trans_eq (by rw [clock]; ring))
      exact ((Nat.pow_le_pow_right Nat.one_lt_two.le hle).trans hE).trans (Nat.le_add_right _ _)
    · have hle := hlen.trans (hB₀ ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK.le _))
      exact (Nat.pow_le_pow_right Nat.one_lt_two.le hle).trans (Nat.le_add_left _ _)
  exact LazyDiagonal.verifier_branch_bound hnM hTℓ hcheap hacc hbrute

/-! ### The lazy diagonal is in nondeterministic polynomial time -/

/-- **The lazy diagonal is decidable in nondeterministic time `O((n + 1) ^ (6 * d + 14))`.** Guess
a certificate of length `(n + 2) ^ (d + 2)` and run the verifier
(`Cslib.Complexity.setOf_exists_mem_NTIME`). Below the end of an interval, the verifier simulates
a verifier on the input one bit longer with a certificate of that length, within time polynomial
in both. At the end of an interval of start `P`, it tries every certificate on the input of
length `P`, within time `2 ^ O((P + 1) ^ (d + 2))`, which is linear in the length `n` of the
input, since `n + 1 = 2 ^ ((P + 1) ^ (d + 3))` there. -/
theorem lazyDiagonal_mem_NTIME (d : ℕ) :
    lazyDiagonal d ∈ NTIME encBits fun n => (n + 1) ^ (6 * d + 14) := by
  obtain ⟨K, hbrute⟩ := exists_computableInO_brute d
  obtain ⟨D, S, hV⟩ := LazyDiagonal.exists_computableInO_verifier_of_endBranch d K
    (ComputableInOWithOutput.not' hbrute)
  obtain ⟨Tℓ, Sℓ, C, hℓ, ht⟩ := LazyDiagonal.exists_sampleVerify_bound d D K
  exact setOf_exists_mem_NTIME hℓ (hV.of_enc_eq fun p => congrArg encBool <| by
    simp only [Diagonal.lazyVerifier, accepts, length_delimit]) ht

/-! ### The hierarchy -/

/-- **A nondeterministic time hierarchy for polynomial degrees.** For every degree `d`,
nondeterministic time `O((n + 1) ^ d)` is strictly contained in nondeterministic time
`O((n + 1) ^ e)` whenever `6 * d + 14 ≤ e`. The lazy diagonal `Cslib.Complexity.lazyDiagonal d`
separates them (`Cslib.Complexity.lazyDiagonal_mem_NTIME`,
`Cslib.Complexity.lazyDiagonal_notMem_NTIME`). This is a coarse form of the nondeterministic time
hierarchy theorem [Arora and Barak, Theorem 3.3][AroraBarak07]: the gap is the polynomial
overhead of the native universal machine and of the certificates, not `f (n + 1) = o (g n)`. -/
theorem NTIME_succ_pow_ssubset_NTIME_succ_pow_of_le {d e : ℕ} (h : 6 * d + 14 ≤ e) :
    NTIME encBits (fun n => (n + 1) ^ d) ⊂ NTIME encBits fun n => (n + 1) ^ e := by
  have hsub : ∀ {a b : ℕ}, a ≤ b →
      NTIME encBits (fun n => (n + 1) ^ a) ⊆ NTIME encBits fun n => (n + 1) ^ b :=
    fun hab => NTIME_mono fun n => Nat.pow_le_pow_right (by omega) hab
  exact (Set.ssubset_iff_of_subset (hsub (by omega))).mpr
    ⟨lazyDiagonal d, hsub h (lazyDiagonal_mem_NTIME d), lazyDiagonal_notMem_NTIME d⟩

end Cslib.Complexity
