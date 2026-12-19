/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.SuppCases

/-!
# Signatures for a monotone access structure

A signature scheme for a monotone access structure `A` on parties `Party`
(`AccessSignatureScheme`) generates a public key and one secret key share per party. Each party
signs a message on its own, producing a partial signature, and the partial signatures of an
authorized coalition `J ∈ A` combine into one signature that verifies under the public key.

The security notion is the existential unforgeability game against a static coalition
(`AccessSignatureScheme.experiment`, after [BonehShoup2023], Attack Game 22.8, p. 986): the
adversary names a coalition `corrupt` up front, receives the public key and the key shares of
`corrupt`, may ask any party `i` for its partial signature on a message `m`, and outputs a candidate
`(m, σ)`. It wins when `σ` verifies on `m`, `corrupt` is unauthorized, and no partial signature was
queried on `m` (`m ∉ queriedMessages log`). `ProbOracleComp.runLog` records every answered query.
`AccessSignatureScheme.Secure` provides a parametric game-level wrapper around `experiment` for an
abstract admissibility predicate `Admissible`.

The construction (`lsssScheme`) is the linear-secret-sharing variant of BLS signatures
([BonehShoup2023], Construction 22.3, pp. 984–985): a monotone span program `P` over `ZMod q`
shares the signing key `x` as `α = linearShare P ρ x` (Construction 22.2), party `i` holds the rows
`α_i`, publishes `α_{i,r} • g₁` and signs the hashed message `h = H(m) ∈ G₀` with the rows
`α_{i,r} • h`. Row weights `w` with `∑ wᵢ Mᵢ = e₁` combine partial signatures into `x • h`, which
verifies by the pairing equation `e(σ, g₁) = e(h, x • g₁)`.

The algebraic core is stated over an arbitrary module `G` over a field `F`
(`linearShareSmul`, `combineSmul`, `simShareSmul`), so it applies to both source groups of a
pairing:

* `combineSmul_linearShareSmul`: valid row weights combine shares in the exponent `α_{i,r} • h`
  to `x • h`.
* `linearShareSmul_eq_simShareSmul`: for a column vector `v` with `v 0 = 1`, shifting the key by
  `x • tail v` writes every party's shares in the exponent as
  `α'_{i,r} • h + (Mᵢ v)_r • (x • h)` with a key `α'` of secret `0` (and leaves kernel shares
  unchanged when `Mᵢ v = 0`).
* `map_realView_eq_map_simView`: hence, under every translation-invariant key source, the joint
  distribution of the shares of `s`, all verification keys and all partial signatures equals the
  output of a simulator that knows only `x • g₁` and the map `h ↦ x • h`.

## Scope

This file states Attack Game 22.8 of [BonehShoup2023] (printed p. 986, PDF p. 1000, tracked in
[#5684](https://github.com/cslib-community/cslib-frontier/issues/5684)) for typed schemes and
formalizes the LSSS-BLS construction (Construction 22.3, printed pp. 984–985, PDF pp. 998–999)
together with the algebraic and information-theoretic steps toward Theorem 22.17 (printed
pp. 986–987, PDF pp. 1000–1001): exact combination, exactness/robustness of partial verification,
and the simulation of an unauthorized coalition's view from a public key and a BLS signing map.

In [BonehShoup2023], Attack Game 22.8 answers each message query `mⱼ` with all parties' shares on
`mⱼ` and forbids forging on any queried `mⱼ`. Here `experiment` takes per-party queries `(i, m)`
(avoiding `[Fintype Party]`) while enforcing the same message-level freshness
`m ∉ queriedMessages log` together with `¬ S.access.authorized corrupt`: any partial-signing query
on `m` marks `m` queried, matching the single-signer BLS simulation `map_realView_eq_map_simView`
(Theorem 22.14(b), p. 981). The strictly stronger per-party gap-security game (Remark 22.17, p. 990,
generalizing Attack Game 22.9 / Definition 22.25, pp. 988–989; Remark 22.16, p. 987) is not
formalized here and does not reduce to plain single-signer BLS via `map_realView_eq_map_simView`.

This file does not prove Theorem 22.17: the random-oracle model for `H` and the reduction to
single-signer BLS (and co-CDH) are not formalized. `AccessSignatureScheme.Secure` is a parametric
game-level wrapper (motivated by Definition 22.24, p. 986) rather than Definition 22.24 itself:
`Admissible` is left open, `Party` may vary with `n` (`Party : ℕ → Type`),
`AccessSignatureAdversary.corrupt` is chosen deterministically before `keyGen`, and no PPT
restriction or efficiency certificate is formalized for key generation, signing or combining.
Likewise, `lsssScheme` generalizes Construction 22.3 from a single symmetric group to an asymmetric
`PairingGroupFamily` (`PG.G₀`, `PG.G₁`, `PG.GT`, recovering the symmetric case at
`PG.G₁ = PG.G₀.self`), follows Construction 22.3's sharing, partial-signing and pairing verification
while abstracting row weights `W` and `H` as parameters and omitting Construction 22.3's `blame`
output and `Lin(J)` weight derivation (Theorem 22.14(a)); partial verification is exposed separately
via `lsssVerifyShare`. Single-signer BLS is not redefined here: `lsssVerify` states the pairing
check directly over `PairingGroupFamily`.

`lsssScheme_not_secure` shows that the access structure matters: if `w` gives valid recombination
weights for a coalition `s` that `A` does not authorize, any scheme `lsssScheme PG d A P W H`
fails `AccessSignatureScheme.Secure` for any class admitting `combineForger`, which combines its own
shares with `w` and forges with probability `1` (`succProbability_combineForger`).

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.AccessSignatureScheme`: a signature scheme for a monotone
  access structure, with `Correct`, `queriedMessages`, `fresh`, `experiment` (Attack Game 22.8),
  and the parametric wrapper `Secure`.
* `Cslib.Crypto.Protocols.Threshold.linearShareSmul`, `combineSmul`, `simShareSmul`: shares in
  the exponent, their combination, and their simulation.
* `Cslib.Crypto.Protocols.Threshold.lsssScheme`: the LSSS-based BLS signature scheme (omitting
  `blame` and `Lin(J)`).
* `Cslib.Crypto.Protocols.Threshold.combineForger`: the adversary that combines its own shares.

## Main results

* `Cslib.Crypto.Protocols.Threshold.AccessSignatureScheme.succProbability_experiment_of_authorized`:
  an adversary that corrupts an authorized coalition never wins.
* `Cslib.Crypto.Protocols.Threshold.combineSmul_linearShareSmul`: exact combination.
* `Cslib.Crypto.Protocols.Threshold.map_realView_eq_map_simView`: exact simulation of an
  unauthorized coalition's view.
* `Cslib.Crypto.Protocols.Threshold.lsssScheme_correct`,
  `Cslib.Crypto.Protocols.Threshold.lsssVerifyShare_iff`,
  `Cslib.Crypto.Protocols.Threshold.combineSmul_eq_of_lsssVerifyShare`: correctness, partial
  verification and robust combination of the LSSS-based scheme.
* `Cslib.Crypto.Protocols.Threshold.succProbability_combineForger`,
  `Cslib.Crypto.Protocols.Threshold.lsssScheme_not_secure`: forgery when `P` accepts an
  unauthorized coalition.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Construction 22.2, Construction 22.3 (pp. 984–985), Attack
  Game 22.8 and Definition 22.24 (p. 986), Theorem 22.17 (pp. 986–987), Remark 22.16 (p. 987), and
  Remark 22.17 (p. 990).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib.Circuits Cslib.Crypto.Protocols.SecretSharing Probability

/-! ### Signatures for an access structure and their security game -/

/-- A signature scheme for a monotone access structure (after [BonehShoup2023], Attack Game 22.8,
p. 986): key generation outputs a public key `PK` and a key share `SK i` for each party `i`, each
party signs a message `M` with its share into a partial signature `PSig i`, the partial signatures
of a coalition `J` combine into a signature `Sig`, and signatures are verified under the public key.
The access structure `access` says which coalitions are meant to be able to sign. -/
structure AccessSignatureScheme (Party PK : Type) (SK : Party → Type) (M : Type)
    (PSig : Party → Type) (Sig : Type) where
  /-- The coalitions that are meant to be able to sign. -/
  access : AccessStructure Party
  /-- Key generation: the public key and every party's key share. -/
  keyGen : ProbComp (PK × ((i : Party) → SK i))
  /-- Party `i` signs a message with its key share. -/
  signShare : (i : Party) → SK i → M → ProbComp (PSig i)
  /-- Combine the partial signatures of the coalition `J` on a message. -/
  combine : PK → M → (J : Finset Party) → ((i : J) → PSig i) → Sig
  /-- Verify a signature on a message under the public key. -/
  verify : PK → M → Sig → Bool

/-- An adversary in Attack Game 22.8: a coalition `corrupt`, fixed before key generation, and a
forger that receives the public key and the shares of `corrupt`, may ask party `i` for its partial
signature on `m` with the query `(i, m)`, and outputs a candidate message and signature. -/
structure AccessSignatureAdversary (Party PK : Type) (SK : Party → Type) (M : Type)
    (PSig : Party → Type) (Sig : Type) where
  /-- The statically corrupted coalition. -/
  corrupt : Finset Party
  /-- The forger, given the public key and the shares of `corrupt`. -/
  forge : PK → ((i : corrupt) → SK i) →
    ProbOracleComp (fun _ : Party × M => Sigma PSig) (M × Sig)

namespace AccessSignatureScheme

variable {Party PK : Type} {SK : Party → Type} {M : Type} {PSig : Party → Type} {Sig : Type}

/-- A scheme is correct when, for every key pair that key generation can output, the partial
signatures that the members of an authorized coalition can output on a message combine into a
signature that verifies. -/
@[expose] def Correct (S : AccessSignatureScheme Party PK SK M PSig Sig) : Prop :=
  ∀ keys ∈ (ProbComp.eval S.keyGen).support, ∀ m J, S.access.authorized J →
    ∀ σ : (i : J) → PSig i,
      (∀ i : J, σ i ∈ (ProbComp.eval (S.signShare i (Prod.snd keys i) m)).support) →
      S.verify (Prod.fst keys) m (S.combine (Prod.fst keys) m J σ) = true

/-- The messages asked for a partial signature in a log of answered queries. -/
@[expose] def queriedMessages [DecidableEq M]
    (log : List ((Party × M) × Sigma PSig)) : Finset M :=
  (log.map fun ((_, m'), _) => m').toFinset

@[simp] theorem queriedMessages_nil [DecidableEq M] :
    queriedMessages (Party := Party) (M := M) (PSig := PSig) [] = ∅ :=
  rfl

/-- Freshness in Attack Game 22.8 ([BonehShoup2023], p. 986): the corrupted coalition is
unauthorized and no partial signature was queried on `m`. -/
@[expose] noncomputable def fresh [DecidableEq M]
    (S : AccessSignatureScheme Party PK SK M PSig Sig) (corrupt : Finset Party) (m : M)
    (log : List ((Party × M) × Sigma PSig)) : Bool :=
  open Classical in decide (¬ S.access.authorized corrupt ∧ m ∉ queriedMessages log)

/-- **The forgery game for an access structure** ([BonehShoup2023], Attack Game 22.8, p. 986):
draw the keys, give the adversary the public key and the shares of its coalition, answer its
partial-signing queries `(i, m)` via `ProbOracleComp.runLog`, and accept its candidate `(m, σ)`
when `σ` verifies on `m`, `corrupt` is unauthorized, and no partial signature was queried on `m`. -/
@[expose] noncomputable def experiment [DecidableEq M]
    (S : AccessSignatureScheme Party PK SK M PSig Sig)
    (A : AccessSignatureAdversary Party PK SK M PSig Sig) : Experiment := do
  let (pk, sk) ← S.keyGen
  let ((m, σ), log) ←
    (A.forge pk fun i => sk i).runLog fun (i, m) => Sigma.mk i <$> S.signShare i (sk i) m
  return S.verify pk m σ && S.fresh A.corrupt m log

/-- A parametric game-level security wrapper around `experiment` (motivated by [BonehShoup2023],
Definition 22.24, p. 986): every family of adversaries satisfying the abstract admissibility
predicate `Admissible` wins `experiment` with negligible probability, expressed via
`Game.Indistinguishable` against `PMF.pure false`. No PPT or random-oracle restriction is enforced
unless imposed via `Admissible`. -/
@[expose] def Secure {Party PK : ℕ → Type} {SK : (n : ℕ) → Party n → Type} {M : ℕ → Type}
    [∀ n, DecidableEq (M n)] {PSig : (n : ℕ) → Party n → Type} {Sig : ℕ → Type}
    (S : (n : ℕ) → AccessSignatureScheme (Party n) (PK n) (SK n) (M n) (PSig n) (Sig n))
    (Admissible :
      ((n : ℕ) → AccessSignatureAdversary (Party n) (PK n) (SK n) (M n) (PSig n) (Sig n)) →
        Prop) :
    Prop :=
  (∃ A, Admissible A) ∧
  Game.Indistinguishable (fun A n => ProbComp.eval ((S n).experiment (A n)))
    (fun _ _ => PMF.pure false) Admissible

variable [DecidableEq M]

/-- The law of the forgery game, as an event of the logged run. -/
theorem eval_experiment (S : AccessSignatureScheme Party PK SK M PSig Sig)
    (A : AccessSignatureAdversary Party PK SK M PSig Sig) :
    ProbComp.eval (S.experiment A) =
      (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
        (ProbComp.eval ((A.forge pk fun i => sk i).runLog
          fun (i, m) => Sigma.mk i <$> S.signShare i (sk i) m)).map fun ⟨⟨m, σ⟩, log⟩ =>
            S.verify pk m σ && S.fresh A.corrupt m log := by
  simp only [experiment, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- **Trivial coalitions never win**: an adversary that corrupts an authorized coalition has
success probability `0`, whatever it does, since every candidate fails freshness. -/
theorem succProbability_experiment_of_authorized
    (S : AccessSignatureScheme Party PK SK M PSig Sig)
    (A : AccessSignatureAdversary Party PK SK M PSig Sig) (h : S.access.authorized A.corrupt) :
    (S.experiment A).succProbability = 0 := by
  have hfresh : ∀ m log, S.fresh A.corrupt m log = false := fun m log => by
    simp only [fresh, decide_eq_false_iff_not, not_and]
    exact fun hc => (hc h).elim
  rw [Experiment.succProbability, Game.succProbability_eq_zero_iff, eval_experiment]
  simp only [hfresh, Bool.and_false, Function.const_def, PMF.map_const]
  exact _root_.PMF.bind_const _ _

end AccessSignatureScheme

/-! ### Shares in the exponent -/

section Exponent

variable {F Party G : Type*} [Field F] [AddCommGroup G] [Module F G]

/-- Shares in the exponent: row `r` of party `i`'s share of `secret`, times the base `h`. With
`h = g₁` these are the verification keys of `lsssScheme`, with `h = H(m)` its partial signatures
on `m`. -/
@[expose] def linearShareSmul (P : MonotoneSpanProgram F Party) (k : LinearKey P) (secret : F)
    (h : G) (i : Party) : Fin (P.rowDim i) → G :=
  fun r => linearShare P k secret i r • h

/-- Combination of row values of the coalition `s` with row weights `w`:
`∑_{i ∈ s} ∑_r w_{i,r} • σ_{i,r}`. -/
@[expose] def combineSmul (P : MonotoneSpanProgram F Party) {s : Finset Party}
    (w : (i : s) → Fin (P.rowDim i) → F) (σ : (i : s) → Fin (P.rowDim i) → G) : G :=
  ∑ i : s, ∑ r, w i r • σ i r

/-- **Exact combination in the exponent** (the combining step of [BonehShoup2023],
Construction 22.3, pp. 984–985): row weights `w` of `s` with `∑ wᵢ Mᵢ = e₁` combine the shares in
the exponent of `secret` over base `h` to `secret • h`. -/
theorem combineSmul_linearShareSmul (P : MonotoneSpanProgram F Party) (k : LinearKey P)
    (secret : F) (h : G) {s : Finset Party} (w : (i : s) → Fin (P.rowDim i) → F)
    (hw : ∑ i : s, Matrix.vecMul (w i) (P.matrix i) = P.target) :
    combineSmul P w (fun i => linearShareSmul P k secret h i) = secret • h := by
  calc combineSmul P w (fun i => linearShareSmul P k secret h i)
      = (∑ i : s, dotProduct (w i) (linearShare P k secret i)) • h := by
        simp only [combineSmul, linearShareSmul, smul_smul, Finset.sum_smul, dotProduct]
    _ = secret • h := by rw [sum_dotProduct_linearShare_eq_secret P k secret w hw]

/-- The key shift of the simulation: for a column vector `v` with `v 0 = 1`, the shares of
`secret` under key `k` are the shares of `0` under the key `k - secret • tail v`, plus
`secret • Mᵢ v`. -/
private theorem linearShare_eq_add (P : MonotoneSpanProgram F Party)
    {v : Fin (P.tailDim + 1) → F} (hv0 : v 0 = 1) (k : LinearKey P) (secret : F) (i : Party) :
    linearShare P k secret i =
      linearShare P (k - secret • Fin.tail v) 0 i + secret • Matrix.mulVec (P.matrix i) v := by
  have hcons : (Fin.cons secret k : Fin (P.tailDim + 1) → F) =
      Fin.cons 0 (k - secret • Fin.tail v) + secret • v := by
    ext j
    induction j using Fin.cases with
    | zero => simp [hv0]
    | succ j => simp [Fin.tail]
  simp only [linearShare, hcons, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- **Corrupted shares do not see the secret**: if `v` (with `v 0 = 1`) is in the kernel of
`Mᵢ`, party `i`'s share of `secret` under `k` is its share of `0` under `k - secret • tail v`. -/
private theorem linearShare_eq_of_mulVec_eq_zero (P : MonotoneSpanProgram F Party)
    {v : Fin (P.tailDim + 1) → F} (hv0 : v 0 = 1) (k : LinearKey P) (secret : F) {i : Party}
    (hi : Matrix.mulVec (P.matrix i) v = 0) :
    linearShare P k secret i = linearShare P (k - secret • Fin.tail v) 0 i := by
  rw [linearShare_eq_add P hv0, hi, smul_zero, add_zero]

/-- Simulated shares in the exponent: from a key `k'` of secret `0`, a kernel vector `v`, a base
`h` and the value `σ = secret • h` (a public key or a BLS signature), the row values
`linearShare P k' 0 i r • h + (Mᵢ v)_r • σ`. -/
@[expose] def simShareSmul (P : MonotoneSpanProgram F Party) (v : Fin (P.tailDim + 1) → F)
    (k' : LinearKey P) (h σ : G) (i : Party) : Fin (P.rowDim i) → G :=
  fun r => linearShare P k' 0 i r • h + Matrix.mulVec (P.matrix i) v r • σ

/-- **Simulation identity** (the simulation step of [BonehShoup2023], Theorem 22.14(b) (p. 981) and
Theorem 22.17 (pp. 986–987)): for `v 0 = 1`, every party's shares in the exponent of `secret` over
`h` are the simulated values from the shifted key `k - secret • tail v` and `secret • h`. -/
theorem linearShareSmul_eq_simShareSmul (P : MonotoneSpanProgram F Party)
    {v : Fin (P.tailDim + 1) → F} (hv0 : v 0 = 1) (k : LinearKey P) (secret : F) (h : G)
    (i : Party) :
    linearShareSmul P k secret h i =
      simShareSmul P v (k - secret • Fin.tail v) h (secret • h) i := by
  funext r
  simp only [linearShareSmul, simShareSmul, linearShare_eq_add P hv0 k secret i, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, smul_comm secret]

variable {G' : Type*} [AddCommGroup G'] [Module F G']

/-- The view of a coalition `s` in the scheme of `P`: its shares, every party's shares in the
exponent over `g` (the verification keys) and, for every base `h`, every party's shares in the
exponent over `h` (the partial signatures on a message hashed to `h`). -/
structure CoalitionView (P : MonotoneSpanProgram F Party) (s : Finset Party) (G G' : Type*) where
  /-- The shares of the coalition. -/
  shares : (i : s) → LinearShare P i
  /-- The verification keys of all parties. -/
  keys : (i : Party) → Fin (P.rowDim i) → G'
  /-- The partial signatures of all parties, for every hashed message. -/
  partials : G → (i : Party) → Fin (P.rowDim i) → G

/-- The real view of `s` under key `k`: shares of `secret`, verification keys over `g` and
partial signatures. -/
@[expose] def realView (P : MonotoneSpanProgram F Party) (s : Finset Party) (secret : F) (g : G')
    (k : LinearKey P) : CoalitionView P s G G' where
  shares i := linearShare P k secret i
  keys := linearShareSmul P k secret g
  partials h := linearShareSmul P k secret h

/-- The simulated view of `s` from a key `k'` of secret `0`, a kernel vector `v`, the public key
`pk = secret • g` and the signing map `sign h = secret • h`: the simulator never sees `secret`. -/
@[expose] def simView (P : MonotoneSpanProgram F Party) (s : Finset Party)
    (v : Fin (P.tailDim + 1) → F) (g pk : G') (sign : G → G) (k' : LinearKey P) :
    CoalitionView P s G G' where
  shares i := linearShare P k' 0 i
  keys := simShareSmul P v k' g pk
  partials h := simShareSmul P v k' h (sign h)

/-- **Exact simulation of an unauthorized coalition** (the information-theoretic step of
[BonehShoup2023], Theorem 22.14(b) (p. 981) and Theorem 22.17 (pp. 986–987)): if `v 0 = 1` and
`Mᵢ v = 0` for every `i ∈ s` (such a `v` exists exactly when `P` rejects `s`), then under every
translation-invariant key source `Q` the real view of `s` has the law of the simulated view built
from `secret • g` and `h ↦ secret • h` alone. (Note: `SourceClass.translationInvariant`
on `LinearKey P` is empty when `F` is infinite and `P.tailDim ≥ 1`.) -/
theorem map_realView_eq_map_simView (P : MonotoneSpanProgram F Party) {s : Finset Party}
    {v : Fin (P.tailDim + 1) → F} (hv0 : v 0 = 1)
    (hv : ∀ i ∈ s, Matrix.mulVec (P.matrix i) v = 0) {Q : PMF (LinearKey P)}
    (hQ : Q ∈ SourceClass.translationInvariant (LinearKey P)) (secret : F) (g : G') :
    Q.map (realView (G := G) P s secret g) =
      Q.map (simView P s v g (secret • g) fun h : G => secret • h) := by
  conv_rhs => rw [← hQ (-(secret • Fin.tail v))]
  rw [PMF.map_comp]
  congr 1
  funext k
  simp only [Function.comp_apply, ← sub_eq_add_neg, realView, simView]
  congr 1
  · funext i
    exact linearShare_eq_of_mulVec_eq_zero P hv0 k secret (hv i i.property)
  · funext i
    exact linearShareSmul_eq_simShareSmul P hv0 k secret g i
  · funext h i
    exact linearShareSmul_eq_simShareSmul P hv0 k secret h i

end Exponent

/-! ### The LSSS-based BLS scheme -/

section LSSS

variable (PG : PairingGroupFamily) (d : PG.G₀.Desc) {Party M : Type}

/-- The public key of `lsssScheme`: the verification key `x • g₁` and every party's row
verification keys `α_{i,r} • g₁`. -/
structure LsssPublicKey (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party) where
  /-- The verification key of the combined signature. -/
  pk : PG.G₁.Carrier d
  /-- The verification keys of the partial signatures. -/
  vk : (i : Party) → Fin (P.rowDim i) → PG.G₁.Carrier d

variable {PG d}

/-- The public key of signing key `x` shared under key `k`. -/
@[expose] def lsssPublicKey (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (k : LinearKey P) (x : ZMod (PG.G₀.order d)) : LsssPublicKey PG d P where
  pk := x • PG.G₁.generator d
  vk := linearShareSmul P k x (PG.G₁.generator d)

variable (PG d) in
/-- Key generation of `lsssScheme`: a uniform signing key `x`, a uniform sharing key `k`, the
public key, and the shares `linearShare P k x` (Construction 22.2). -/
@[expose] noncomputable def lsssKeyGen (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party) :
    ProbComp (LsssPublicKey PG d P × ((i : Party) → LinearShare P i)) := do
  let x ← ProbComp.uniform (ZMod (PG.G₀.order d))
  let k ← ProbComp.uniform (LinearKey P)
  return (lsssPublicKey P k x, linearShare P k x)

/-- The verification test of `lsssScheme`: the BLS pairing equation `e(σ, g₁) = e(H(m), pk)`. -/
@[expose] def lsssVerify (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (H : M → PG.G₀.Carrier d) (pk : LsssPublicKey PG d P) (m : M) (σ : PG.G₀.Carrier d) : Bool :=
  decide (PG.pair d σ (PG.G₁.generator d) = PG.pair d (H m) pk.pk)

/-- Partial-signature verification: every row satisfies `e(σ_r, g₁) = e(H(m), vk_{i,r})`. -/
@[expose] def lsssVerifyShare (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (H : M → PG.G₀.Carrier d) (pk : LsssPublicKey PG d P) (i : Party) (m : M)
    (σ : Fin (P.rowDim i) → PG.G₀.Carrier d) : Bool :=
  decide (∀ r, PG.pair d (σ r) (PG.G₁.generator d) = PG.pair d (H m) (pk.vk i r))

variable (PG d) in
/-- **The LSSS-based BLS signature scheme** for an access structure `A` (the scheme of
[BonehShoup2023], Construction 22.3, pp. 984–985): key shares from the span program `P`, partial
signatures `α_{i,r} • H(m)`, combination with the row weights `W J` of each coalition `J`, and BLS
verification. It is meant for `P` recognizing `A` and weights that are valid on accepted
coalitions. Unlike Construction 22.3's full combiner `C'` (which also checks partial signatures
via `lsssVerifyShare`, outputs `blame` on invalid shares, and derives weights via `Lin(J)` as in
Theorem 22.14(a)), `lsssScheme` omits blaming and takes `W` and `H` as parameters. -/
@[expose] noncomputable def lsssScheme (A : AccessStructure Party)
    (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (W : (J : Finset Party) → (i : J) → Fin (P.rowDim i) → ZMod (PG.G₀.order d))
    (H : M → PG.G₀.Carrier d) :
    AccessSignatureScheme Party (LsssPublicKey PG d P) (LinearShare P) M
      (fun i => Fin (P.rowDim i) → PG.G₀.Carrier d) (PG.G₀.Carrier d) where
  access := A
  keyGen := lsssKeyGen PG d P
  signShare _ α m := pure fun r => α r • H m
  combine _ _ J σ := combineSmul P (W J) σ
  verify := lsssVerify P H

/-- Signatures `x • h` verify under the public key of `x`. -/
private theorem lsssVerify_smul (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (H : M → PG.G₀.Carrier d) (k : LinearKey P) (x : ZMod (PG.G₀.order d)) (m : M) :
    lsssVerify P H (lsssPublicKey P k x) m (x • H m) = true := by
  simp [lsssVerify, lsssPublicKey]

/-- **Partial verification is exact**: a candidate partial signature of party `i` passes partial
verification under the public key of `x` shared with `k` exactly when it is party `i`'s honest
partial signature `α_{i,r} • H(m)`. -/
theorem lsssVerifyShare_iff (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (H : M → PG.G₀.Carrier d) (k : LinearKey P) (x : ZMod (PG.G₀.order d)) (i : Party) (m : M)
    (σ : Fin (P.rowDim i) → PG.G₀.Carrier d) :
    lsssVerifyShare P H (lsssPublicKey P k x) i m σ = true ↔
      σ = linearShareSmul P k x (H m) i := by
  have key : ∀ r, PG.pair d (H m) ((lsssPublicKey P k x).vk i r) =
      PG.pair d (linearShareSmul P k x (H m) i r) (PG.G₁.generator d) := fun r => by
    simp only [lsssPublicKey, linearShareSmul, map_smul, LinearMap.smul_apply]
  simp only [lsssVerifyShare, decide_eq_true_eq, key]
  exact ⟨fun h => funext fun r => PG.pair_right_generator_injective d (h r), fun h r => by rw [h]⟩

/-- **Robust combination**: partial signatures of a coalition `s` that all pass partial
verification combine, with valid row weights, to the signature `x • H(m)`. -/
theorem combineSmul_eq_of_lsssVerifyShare
    (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party) (H : M → PG.G₀.Carrier d)
    (k : LinearKey P) (x : ZMod (PG.G₀.order d)) (m : M) {s : Finset Party}
    (w : (i : s) → Fin (P.rowDim i) → ZMod (PG.G₀.order d))
    (hw : ∑ i : s, Matrix.vecMul (w i) (P.matrix i) = P.target)
    (σ : (i : s) → Fin (P.rowDim i) → PG.G₀.Carrier d)
    (hσ : ∀ i : s, lsssVerifyShare P H (lsssPublicKey P k x) i m (σ i) = true) :
    combineSmul P w σ = x • H m := by
  have hσ' : σ = fun i : s => linearShareSmul P k x (H m) i :=
    funext fun i => (lsssVerifyShare_iff P H k x i m (σ i)).mp (hσ i)
  rw [hσ', combineSmul_linearShareSmul P k x (H m) w hw]

/-- The key pairs of `lsssKeyGen` are the public keys and shares of some signing key and sharing
key. -/
private theorem exists_eq_of_mem_support_lsssKeyGen
    {P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party}
    {keys : LsssPublicKey PG d P × ((i : Party) → LinearShare P i)}
    (hkeys : keys ∈ (ProbComp.eval (lsssKeyGen PG d P)).support) :
    ∃ x k, keys = (lsssPublicKey P k x, linearShare P k x) := by
  supp_cases hkeys [lsssKeyGen] with ⟨x, k, rfl⟩
  exact ⟨x, k, rfl⟩

/-- **Correctness of the LSSS-based scheme**: if the weights `W J` are valid on every coalition `J`
authorized by `A`, then `lsssScheme` is correct. -/
theorem lsssScheme_correct (A : AccessStructure Party)
    (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (W : (J : Finset Party) → (i : J) → Fin (P.rowDim i) → ZMod (PG.G₀.order d))
    (H : M → PG.G₀.Carrier d)
    (hW : ∀ J, A.authorized J → ∑ i : J, Matrix.vecMul (W J i) (P.matrix i) = P.target) :
    (lsssScheme PG d A P W H).Correct := by
  intro keys hkeys m J hJ σ hσ
  obtain ⟨x, k, rfl⟩ := exists_eq_of_mem_support_lsssKeyGen hkeys
  have hσ' : σ = fun i : J => linearShareSmul P k x (H m) i := by
    funext i
    have hi := hσ i
    simp only [lsssScheme, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hi
    exact hi
  have hcomb : (lsssScheme PG d A P W H).combine (lsssPublicKey P k x) m J σ = x • H m := by
    rw [hσ']
    exact combineSmul_linearShareSmul P k x (H m) (W J) (hW J hJ)
  rw [hcomb]
  exact lsssVerify_smul P H k x m

/-- The adversary that corrupts `s`, asks nothing, and combines its own shares in the exponent
over `H(m₀)` with the single-coalition weights `w`. -/
@[expose] def combineForger (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (H : M → PG.G₀.Carrier d) (s : Finset Party)
    (w : (i : s) → Fin (P.rowDim i) → ZMod (PG.G₀.order d)) (m₀ : M) :
    AccessSignatureAdversary Party (LsssPublicKey PG d P) (LinearShare P) M
      (fun i => Fin (P.rowDim i) → PG.G₀.Carrier d) (PG.G₀.Carrier d) where
  corrupt := s
  forge _ shares := pure (m₀, combineSmul P w fun i r => shares i r • H m₀)

variable [DecidableEq M]

/-- **Forgery when `P` accepts an unauthorized coalition**: if `w` gives valid recombination
weights for `s` and `A` does not authorize `s`, the adversary `combineForger` that corrupts `s`
and combines its shares with `w` wins the forgery game for `lsssScheme PG d A P W H` with
probability `1`, regardless of the scheme's combiner table `W`. -/
theorem succProbability_combineForger (A : AccessStructure Party)
    (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (W : (J : Finset Party) → (i : J) → Fin (P.rowDim i) → ZMod (PG.G₀.order d))
    (H : M → PG.G₀.Carrier d) {s : Finset Party}
    (w : (i : s) → Fin (P.rowDim i) → ZMod (PG.G₀.order d)) (m₀ : M)
    (hw : ∑ i : s, Matrix.vecMul (w i) (P.matrix i) = P.target) (hs : ¬ A.authorized s) :
    ((lsssScheme PG d A P W H).experiment (combineForger P H s w m₀)).succProbability = 1 := by
  rw [Experiment.succProbability, AccessSignatureScheme.eval_experiment]
  refine Game.succProbability_bind_eq_of_support _ fun keys hkeys =>
    Game.succProbability_eq_one_iff.mpr ?_
  obtain ⟨x, k, rfl⟩ := exists_eq_of_mem_support_lsssKeyGen hkeys
  have hcomb : (combineSmul P w fun i r => linearShare P k x i r • H m₀) = x • H m₀ :=
    combineSmul_linearShareSmul P k x (H m₀) w hw
  simp [ProbOracleComp.runLog, AccessSignatureScheme.fresh, lsssScheme, combineForger, hs,
    hcomb, lsssVerify_smul]

/-- **The access structure matters**: if `w` gives valid recombination weights for a coalition `s`
that `A` does not authorize, the constant family `lsssScheme PG d A P W H` is not
`AccessSignatureScheme.Secure` for any class admitting the constant `combineForger` family,
regardless of the scheme's combiner table `W`. -/
theorem lsssScheme_not_secure (A : AccessStructure Party)
    (P : MonotoneSpanProgram (ZMod (PG.G₀.order d)) Party)
    (W : (J : Finset Party) → (i : J) → Fin (P.rowDim i) → ZMod (PG.G₀.order d))
    (H : M → PG.G₀.Carrier d) {s : Finset Party}
    (w : (i : s) → Fin (P.rowDim i) → ZMod (PG.G₀.order d)) (m₀ : M)
    (hw : ∑ i : s, Matrix.vecMul (w i) (P.matrix i) = P.target) (hs : ¬ A.authorized s)
    {Admissible : (ℕ → AccessSignatureAdversary Party (LsssPublicKey PG d P) (LinearShare P) M
      (fun i => Fin (P.rowDim i) → PG.G₀.Carrier d) (PG.G₀.Carrier d)) → Prop}
    (hadm : Admissible fun _ => combineForger P H s w m₀) :
    ¬ AccessSignatureScheme.Secure (fun _ => lsssScheme PG d A P W H) Admissible := by
  intro hsec
  have hneg := hsec.2 _ hadm
  simp only [Game.advantage_pure_false, succProbability_combineForger A P W H w m₀ hw hs] at hneg
  exact not_negligible_const one_ne_zero hneg

end LSSS

end Cslib.Crypto.Protocols.Threshold
