/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.BcsReadout

/-!
# Coherent Verifier Augmentation for Arbitrary Two-Channel BCS QROM Adversaries

Given an arbitrary two-channel quantum adversary `A` outputting a statement `stmt a` and proof
`prf a`, this module constructs the coherent verifier-augmented algorithm `bcsVerifyAugment`,
which runs `A`, saves its output register, and coherently performs the `r` Fiat–Shamir queries and
`K * (d + 1)` Merkle verification queries into fresh workspace accumulators ([CMS2019];
[Zhandry2019]).

## Main definitions

* `Cslib.Crypto.QROM.BcsAugWork`: extended workspace carrying a saved adversary output register, `r`
  challenge slots, and `K * (d + 1)` Merkle digest slots.
* `Cslib.Crypto.QROM.bcsVerifyFromAcc`: pure-register BCS verification predicate computed from the
  augmented readout registers.
* `Cslib.Crypto.QROM.bcsVerifyAugment`: coherent verifier-augmented two-channel QROM algorithm.
* `Cslib.Crypto.QROM.bcsFinalEmbed`: deterministic embedding of `A`'s output register into the final
  augmented verifier register.

## Main results

* `Cslib.Crypto.QROM.bcsVerifyAugment_schedCounts`, `Cslib.Crypto.QROM.norm_bcsVerifyAugment_init`:
  exact query counts and norm preservation of `bcsVerifyAugment`.
* `Cslib.Crypto.QROM.bcsVerifyAugment_runAt_eq`: exact final state of `bcsVerifyAugment` as
  `pushState (bcsFinalEmbed ...) (A.runAt H₁ H₂ A.sched.length)`.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Augmented register definitions and deterministic verifier accumulators -/

section BcsAugDefs

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}

/-- Extended workspace for coherent BCS verification augmentation: original workspace `W`, saved
copy of `A`'s output register, `r` Fiat–Shamir challenge accumulators, and `K * (d + 1)` Merkle
digest accumulators. -/
abbrev BcsAugWork (r d σ K : ℕ) (ι_MT ι_FS Chal W : Type*) :=
  W × TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × (Fin r → Chal) ×
    (Fin (K * (d + 1)) → BitString σ)

/-- Extract the saved copy of `A`'s output register from an augmented basis state. -/
@[expose] def bcsAugOrig :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) →
      TwoAdvReg ι_MT (BitString σ) ι_FS Chal W
  | (_, _, (_, a_copy, _, _)) => a_copy

/-- Extract the `r` Fiat–Shamir challenge accumulators from an augmented basis state. -/
@[expose] def bcsAugChals :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) → Fin r → Chal
  | (_, _, (_, _, chals_acc, _)) => chals_acc

/-- Extract the `K * (d + 1)` Merkle digest accumulators from an augmented basis state. -/
@[expose] def bcsAugMt :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) →
      Fin (K * (d + 1)) → BitString σ
  | (_, _, (_, _, _, mt_acc)) => mt_acc

/-- Fiat–Shamir channel slot queried in verifier round `j : Fin r`. -/
@[expose] def bcsFsQuerySlot
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (j : Fin r) : ι_FS :=
  fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals_acc j))

/-- Merkle hash bit-string input queried at verifier step `m : Fin (K * (d + 1))`. -/
@[expose] def bcsMtStepInput
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal)
    (mt_acc : Fin (K * (d + 1)) → BitString σ)
    (m : Fin (K * (d + 1))) : List Bool :=
  let k_idx := m.val / (d + 1)
  let lvl := m.val % (d + 1)
  let qs := iop.queries (stmt a) chals_acc
  match (qs.zip (prf a).openings)[k_idx]? with
  | none => []
  | some ((_, idx), ⟨val, path⟩) =>
    match lvl with
    | 0 => encSym val
    | t + 1 =>
      have hprev : m.val - 1 < K * (d + 1) := by omega
      let node := List.ofFn (mt_acc ⟨m.val - 1, hprev⟩)
      let sib := path.getD t []
      if (idx.val / 2 ^ t) % 2 = 0 then
        encProd encBits encBits (node, sib)
      else
        encProd encBits encBits (sib, node)

/-- Pure-register BCS verification predicate computed from the saved adversary output and the
accumulated Fiat–Shamir / Merkle query results. -/
@[expose] def bcsVerifyFromAcc
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal)
    (mt_acc : Fin (K * (d + 1)) → BitString σ) : Bool :=
  let qs := iop.queries (stmt a) chals_acc
  let pairs := qs.zip (prf a).openings
  (prf a).openings.length == qs.length &&
    (List.finRange pairs.length).all (fun i =>
      let ((j, idx), ⟨_, path⟩) := pairs[i]
      path.length == d && decide (idx.val < 2 ^ d) &&
        path.all (fun s => s.length == ((prf a).roots j).length) &&
        if h : i.val * (d + 1) + d < K * (d + 1) then
          List.ofFn (mt_acc ⟨i.val * (d + 1) + d, h⟩) == (prf a).roots j
        else false) &&
    iop.decide (stmt a) chals_acc ((prf a).openings.map MerkleOpening.leaf)

/-- Predicate that verifier Merkle step `m` corresponds to an active query-opening pair. -/
@[expose] def bcsMtStepActive
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (m : Fin (K * (d + 1))) : Prop :=
  m.val / (d + 1) < ((iop.queries (stmt a) chals_acc).zip (prf a).openings).length

private theorem bcsFsQuerySlot_congr
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    {c₁ c₂ : Fin r → Chal} (j : Fin r)
    (heq : ∀ i : Fin r, i.val < j.val → c₁ i = c₂ i) :
    bcsFsQuerySlot stmt prf fsEnc a c₁ j = bcsFsQuerySlot stmt prf fsEnc a c₂ j :=
  congrArg (fun l => fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn l))
    (funext fun i => heq ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ i.isLt)

private theorem bcsMtStepInput_congr
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) (chals_acc : Fin r → Chal)
    {mt₁ mt₂ : Fin (K * (d + 1)) → BitString σ} (m : Fin (K * (d + 1)))
    (heq : ∀ l : Fin (K * (d + 1)), l.val < m.val → mt₁ l = mt₂ l) :
    bcsMtStepInput iop encSym stmt prf a chals_acc mt₁ m =
      bcsMtStepInput iop encSym stmt prf a chals_acc mt₂ m := by
  unfold bcsMtStepInput
  dsimp only
  rcases ((iop.queries (stmt a) chals_acc).zip (prf a).openings)[m.val / (d + 1)]? with
    _ | ⟨⟨_, idx⟩, ⟨val, path⟩⟩
  · rfl
  · rcases hm : m.val % (d + 1) with _ | t
    · rfl
    · have hlt : m.val - 1 < m.val :=
        Nat.sub_lt (Nat.pos_of_ne_zero fun h => by simp [h] at hm) Nat.zero_lt_one
      simp only [heq ⟨m.val - 1, Nat.lt_trans hlt m.isLt⟩ hlt]

/-- True Fiat–Shamir challenge vector derived from `(H₂, fsEnc)` for adversary output `a`. -/
@[expose] def bcsTrueChals
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₂ : ι_FS → Chal) (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) : Fin r → Chal :=
  bcsChallenge (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a).roots

private theorem chainedFS_eq_at_prefixChallenges {r : ℕ} {Stmt Chal : Type}
    (f : BCSFSQuery Stmt Chal → Chal) (x : Stmt) (roots : Fin r → List Bool) :
    ∀ (m : ℕ) (hm : m ≤ r),
      List.ofFn (fun i : Fin m => bcsChallenge (chainedFS f) x roots
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) =
      chainedFSChallenges f x ((List.ofFn roots).take m) := by
  intro m hm
  induction m with
  | zero => simp [chainedFSChallenges_nil]
  | succ m ih =>
    have hlt : m < (List.ofFn roots).length := by
      simpa only [List.length_ofFn] using Nat.lt_of_succ_le hm
    rw [List.ofFn_succ_last, List.take_succ_eq_append_getElem hlt, chainedFSChallenges_concat,
      ← ih (Nat.le_of_lt hm)]
    simp [bcsChallenge, rootPrefix_eq_take_ofFn, List.take_succ_eq_append_getElem hlt]

/-- One-round Fiat–Shamir recurrence for `bcsChallenge (chainedFS f)`. -/
theorem bcsChallenge_chainedFS_eq {r : ℕ} {Stmt Chal : Type}
    (f : BCSFSQuery Stmt Chal → Chal) (x : Stmt) (roots : Fin r → List Bool) (j : Fin r) :
    f (x, rootPrefix roots j,
        List.ofFn (prefixChallenges (bcsChallenge (chainedFS f) x roots) j)) =
      bcsChallenge (chainedFS f) x roots j := by
  have hdrop : (rootPrefix roots j).dropLast = (List.ofFn roots).take j.val := by
    rw [rootPrefix_eq_take_ofFn, List.take_succ_eq_append_getElem (by simp [j.isLt]),
      List.dropLast_concat]
  rw [bcsChallenge, chainedFS, hdrop,
    ← chainedFS_eq_at_prefixChallenges f x roots j.val (Nat.le_of_lt j.isLt)]
  rfl

private def bcsPrefixChals [Zero Chal]
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₂ : ι_FS → Chal) (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) (s : ℕ) : Fin r → Chal :=
  fun i => if i.val < s then bcsTrueChals stmt prf fsEnc H₂ a i else 0

private theorem bcsPrefixChals_eq_of_le [Zero Chal]
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (fsEnc : BCSFSQuery Stmt Chal → ι_FS) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) {n : ℕ} (hn : r ≤ n) :
    bcsPrefixChals stmt prf fsEnc H₂ a n = bcsTrueChals stmt prf fsEnc H₂ a :=
  funext fun i => by simp only [bcsPrefixChals, show i.val < n by omega, ↓reduceIte]

/-- True Merkle digests computed sequentially for `0 ≤ m < K * (d + 1)` under `(H₁, H₂)`. -/
private def bcsTrueMtAux
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) : ℕ → Fin (K * (d + 1)) → BitString σ
  | 0 => fun _ => 0
  | s + 1 =>
    let prev := bcsTrueMtAux iop encSym stmt prf mtEnc fsEnc H₁ H₂ a s
    if h : s < K * (d + 1) then
      let m : Fin (K * (d + 1)) := ⟨s, h⟩
      let chals := bcsTrueChals stmt prf fsEnc H₂ a
      Function.update prev m (H₁ (mtEnc (bcsMtStepInput iop encSym stmt prf a chals prev m)))
    else prev

/-- Full vector of `K * (d + 1)` verifier Merkle digests under `(H₁, H₂)`. -/
def bcsTrueMt
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) : Fin (K * (d + 1)) → BitString σ :=
  bcsTrueMtAux iop encSym stmt prf mtEnc fsEnc H₁ H₂ a (K * (d + 1))

private theorem bcsTrueMtAux_eq_of_ge
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) (s : ℕ) (m : Fin (K * (d + 1)))
    (hm : s ≤ m.val) :
    bcsTrueMtAux iop encSym stmt prf mtEnc fsEnc H₁ H₂ a s m = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [bcsTrueMtAux]
    split_ifs with hs
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_succ_le hm))),
        ih (by omega)]
    · exact ih (by omega)

private theorem bcsTrueMtAux_stable
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) {s t : ℕ} (hst : s ≤ t)
    (m : Fin (K * (d + 1))) (hm : m.val < s) :
    bcsTrueMtAux iop encSym stmt prf mtEnc fsEnc H₁ H₂ a t m =
      bcsTrueMtAux iop encSym stmt prf mtEnc fsEnc H₁ H₂ a s m := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    simp only [bcsTrueMtAux]
    split_ifs with ht
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le hm hst))), ih]
    · exact ih

/-- Exact fixed-point equation satisfied by `bcsTrueMt` at every step `m`. -/
theorem bcsTrueMt_apply
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) (m : Fin (K * (d + 1))) :
    bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a m =
      H₁ (mtEnc (bcsMtStepInput iop encSym stmt prf a
        (bcsTrueChals stmt prf fsEnc H₂ a)
        (bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a) m)) := by
  rw [bcsTrueMt, bcsTrueMtAux_stable iop encSym stmt prf mtEnc fsEnc H₁ H₂ a m.isLt m
    (Nat.lt_succ_self m.val)]
  simp only [bcsTrueMtAux, m.isLt, ↓reduceDIte, Function.update_self]
  exact congrArg (fun x => H₁ (mtEnc x))
    (bcsMtStepInput_congr iop encSym stmt prf a _ m fun l hl =>
      (bcsTrueMtAux_stable iop encSym stmt prf mtEnc fsEnc H₁ H₂ a (Nat.le_of_lt m.isLt) l hl).symm)

/-- Final embedding of `A`'s output after all `r + K * (d + 1)` verifier queries. -/
@[expose] def bcsFinalEmbed [Zero Chal] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal W →
      TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  fun a =>
    ((x₁₀, 0), (x₂₀, 0),
      (w₀, a, bcsTrueChals stmt prf fsEnc H₂ a,
        bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a))

/-- `bcsFinalEmbed` is injective (recovers `a` via `bcsAugOrig`). -/
theorem bcsFinalEmbed_injective [Zero Chal] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) :
    Function.Injective
      (bcsFinalEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂) :=
  fun _ _ h => congrArg bcsAugOrig h

private def initEmbed [Zero Chal] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W) :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal W →
      TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  fun ((x₁, y₁), (x₂, y₂), w) =>
    ((x₁, y₁), (x₂, y₂), (w, ((x₁₀, 0), (x₂₀, 0), w₀), fun _ => 0, fun _ => 0))

private theorem initEmbed_injective [Zero Chal] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W) :
    Function.Injective
      (initEmbed (r := r) (d := d) (σ := σ) (K := K) (Chal := Chal) x₁₀ x₂₀ w₀) :=
  fun ((_, _), (_, _), _) ((_, _), (_, _), _) h =>
    congrArg (fun ((x₁, y₁), (x₂, y₂), (w, _, _, _)) => ((x₁, y₁), (x₂, y₂), w)) h

private def stageBaseEmbed [Zero Chal] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) (s : ℕ) :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal W →
      TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  fun a =>
    ((x₁₀, 0), (x₂₀, 0),
      (w₀, a, bcsPrefixChals stmt prf fsEnc H₂ a s,
        bcsTrueMtAux iop encSym stmt prf mtEnc fsEnc H₁ H₂ a (s - r)))

private theorem stageBaseEmbed_injective [Zero Chal] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) (s : ℕ) :
    Function.Injective
      (stageBaseEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂ s) :=
  fun _ _ h => congrArg bcsAugOrig h

end BcsAugDefs

/-! ### Coherent verifier-augmented algorithm `bcsVerifyAugment` -/

section BcsAugment

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}
variable [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
variable [Fintype Chal] [AddCommGroup Chal] [Fintype W]

private def swapAdvEquiv :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W)) :=
  Function.Involutive.toPerm
    (fun ((x₁, y₁), (x₂, y₂), (w, ((x₁', y₁'), (x₂', y₂'), w'), c, m)) =>
      ((x₁', y₁'), (x₂', y₂'), (w', ((x₁, y₁), (x₂, y₂), w), c, m)))
    (fun ((_, _), (_, _), (_, ((_, _), (_, _), _), _, _)) => rfl)

private def prepFsEquiv (x₂₀ : ι_FS)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (fsEnc : BCSFSQuery Stmt Chal → ι_FS) (j : Fin r) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W)) :=
  Function.Involutive.toPerm
    (fun ((x₁, y₁), (x₂, y₂), (w, a_copy, c, m)) =>
      ((x₁, y₁), (Equiv.swap x₂₀ (bcsFsQuerySlot stmt prf fsEnc a_copy c j) x₂, y₂),
        (w, a_copy, c, m)))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by simp only [Equiv.swap_apply_self])

private def swapFsSlotEquiv (j : Fin r) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W)) :=
  Function.Involutive.toPerm
    (fun ((x₁, y₁), (x₂, y₂), (w, a_copy, c, m)) =>
      ((x₁, y₁), (x₂, c j), (w, a_copy, Function.update c j y₂, m)))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self])

private def saveFsEquiv (x₂₀ : ι_FS)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (fsEnc : BCSFSQuery Stmt Chal → ι_FS) (j : Fin r) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W)) :=
  (prepFsEquiv x₂₀ stmt prf fsEnc j).trans (swapFsSlotEquiv j)

private def prepMtEquiv (x₁₀ : ι_MT)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (m : Fin (K * (d + 1))) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W)) :=
  Function.Involutive.toPerm
    (fun ((x₁, y₁), (x₂, y₂), (w, a_copy, c, mt)) =>
      ((Equiv.swap x₁₀ (mtEnc (bcsMtStepInput iop encSym stmt prf a_copy c mt m)) x₁, y₁),
        (x₂, y₂), (w, a_copy, c, mt)))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by simp only [Equiv.swap_apply_self])

private def swapMtSlotEquiv (m : Fin (K * (d + 1))) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W)) :=
  Function.Involutive.toPerm
    (fun ((x₁, y₁), (x₂, y₂), (w, a_copy, c, mt)) =>
      ((x₁, mt m), (x₂, y₂), (w, a_copy, c, Function.update mt m y₁)))
    (fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self])

private def saveMtEquiv (x₁₀ : ι_MT)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (m : Fin (K * (d + 1))) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W)) :=
  (prepMtEquiv x₁₀ iop encSym stmt prf mtEnc m).trans (swapMtSlotEquiv m)

private def bcsAugSplitEquiv :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) ≃
      TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
        (TwoAdvReg ι_MT (BitString σ) ι_FS Chal W × (Fin r → Chal) ×
          (Fin (K * (d + 1)) → BitString σ)) where
  toFun := fun ((x₁, y₁), (x₂, y₂), (w, a_copy, c, mt)) =>
    (((x₁, y₁), (x₂, y₂), w), (a_copy, c, mt))
  invFun := fun (((x₁, y₁), (x₂, y₂), w), (a_copy, c, mt)) =>
    ((x₁, y₁), (x₂, y₂), (w, a_copy, c, mt))
  left_inv := fun ((_, _), (_, _), (_, _, _, _)) => rfl
  right_inv := fun (((_, _), (_, _), _), (_, _, _)) => rfl

private noncomputable def liftOrigAdv
    (U : TwoAdvState ι_MT (BitString σ) ι_FS Chal W →ₗᵢ[ℂ]
      TwoAdvState ι_MT (BitString σ) ι_FS Chal W) :
    TwoAdvState ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) →ₗᵢ[ℂ]
      TwoAdvState ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (bcsAugSplitEquiv (r := r) (d := d) (σ := σ) (K := K)).symm).toLinearIsometry.comp
      (liftLeftIso U)).comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (bcsAugSplitEquiv (r := r) (d := d) (σ := σ) (K := K))).toLinearIsometry

omit [DecidableEq ι_MT] [DecidableEq ι_FS] in
private theorem liftOrigAdv_pushState_initEmbed (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (U : TwoAdvState ι_MT (BitString σ) ι_FS Chal W →ₗᵢ[ℂ]
      TwoAdvState ι_MT (BitString σ) ι_FS Chal W)
    (ψ : TwoAdvState ι_MT (BitString σ) ι_FS Chal W) :
    liftOrigAdv U (pushState (initEmbed (r := r) (d := d) (σ := σ) (K := K) x₁₀ x₂₀ w₀) ψ) =
      pushState (initEmbed (r := r) (d := d) (σ := σ) (K := K) x₁₀ x₂₀ w₀) (U ψ) := by
  have hinj := initEmbed_injective (r := r) (d := d) (σ := σ) (K := K) (Chal := Chal) x₁₀ x₂₀ w₀
  ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨w, a_copy, c, mt⟩⟩
  simp only [liftOrigAdv, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, bcsAugSplitEquiv, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, liftLeftIso_apply]
  by_cases hanc : a_copy = ((x₁₀, 0), (x₂₀, 0), w₀) ∧ c = (fun _ => 0) ∧ mt = (fun _ => 0)
  · obtain ⟨rfl, rfl, rfl⟩ := hanc
    exact (congrArg (fun v => (U v).ofLp _) (PiLp.ext fun ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩, w'⟩ =>
      pushState_apply_eq hinj ψ ((x₁', y₁'), (x₂', y₂'), w'))).trans
      (pushState_apply_eq hinj (U ψ) ((x₁, y₁), (x₂, y₂), w)).symm
  · have hne : ∀ {x₁' y₁' x₂' y₂' w'} (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W),
        initEmbed (r := r) (d := d) (σ := σ) (K := K) x₁₀ x₂₀ w₀ a ≠
          ((x₁', y₁'), (x₂', y₂'), (w', a_copy, c, mt)) := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ h => by
      simp only [initEmbed, Prod.mk.injEq] at h
      grind
    rw [pushState_apply_of_not_mem (U ψ) hne]
    trans (U 0).ofLp ((x₁, y₁), (x₂, y₂), w)
    · exact congrArg (fun v => (U v).ofLp _) (PiLp.ext fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ =>
        pushState_apply_of_not_mem ψ hne)
    · simp

private def chan1AddEquiv {W' : Type*} (H₁ : ι_MT → BitString σ) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal W') where
  toFun := fun ((x₁, y₁), (x₂, y₂), w) => ((x₁, y₁ + H₁ x₁), (x₂, y₂), w)
  invFun := fun ((x₁, y₁), (x₂, y₂), w) => ((x₁, y₁ - H₁ x₁), (x₂, y₂), w)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => by simp only [add_sub_cancel_right]
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => by simp only [sub_add_cancel]

private def chan2AddEquiv {W' : Type*} (H₂ : ι_FS → Chal) :
    Equiv.Perm (TwoAdvReg ι_MT (BitString σ) ι_FS Chal W') where
  toFun := fun ((x₁, y₁), (x₂, y₂), w) => ((x₁, y₁), (x₂, y₂ + H₂ x₂), w)
  invFun := fun ((x₁, y₁), (x₂, y₂), w) => ((x₁, y₁), (x₂, y₂ - H₂ x₂), w)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => by simp only [add_sub_cancel_right]
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => by simp only [sub_add_cancel]

omit [DecidableEq ι_MT] [DecidableEq ι_FS] [AddCommGroup Chal] in
private theorem advOracleChan1_eq_piLpCongrLeft {W' : Type*} [Fintype W']
    (H₁ : ι_MT → BitString σ) (ψ : TwoAdvState ι_MT (BitString σ) ι_FS Chal W') :
    advOracleChan1 H₁ ψ = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (chan1AddEquiv H₁) ψ :=
  PiLp.ext fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => advOracleChan1_apply H₁ ψ _ _ _ _ _

omit [DecidableEq ι_MT] [DecidableEq ι_FS] in
private theorem advOracleChan2_eq_piLpCongrLeft {W' : Type*} [Fintype W']
    (H₂ : ι_FS → Chal) (ψ : TwoAdvState ι_MT (BitString σ) ι_FS Chal W') :
    advOracleChan2 H₂ ψ = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (chan2AddEquiv H₂) ψ :=
  PiLp.ext fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => advOracleChan2_apply H₂ ψ _ _ _ _ _

private theorem piLpCongrLeft_pushState_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (e₁ : Equiv.Perm α) (e₂ : Equiv.Perm β)
    (hcomm : ∀ a, e₂ (f a) = f (e₁ a)) (ψ : EuclideanSpace ℂ α) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₂ (pushState f ψ) =
      pushState f (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₁ ψ) := by
  rw [piLpCongrLeft_pushState e₂ hf]
  ext b
  by_cases hmem : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hmem
    have h1 : (e₂ ∘ f) (e₁.symm a) = f a := by simp [hcomm]
    rw [← h1, pushState_apply_eq (e₂.injective.comp hf), h1, pushState_apply_eq hf]
    rfl
  · rw [pushState_apply_of_not_mem _ fun a h => hmem ⟨e₁ a, by simpa [hcomm] using h⟩,
      pushState_apply_of_not_mem _ (not_exists.mp hmem)]

private def prepAt (x₁₀ : ι_MT) (x₂₀ : ι_FS)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS) (s : ℕ) :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) ≃
      TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  if h1 : s < r then prepFsEquiv x₂₀ stmt prf fsEnc ⟨s, h1⟩
  else if h2 : s - r < K * (d + 1) then prepMtEquiv x₁₀ iop encSym stmt prf mtEnc ⟨s - r, h2⟩
  else Equiv.refl _

private def saveAt (x₁₀ : ι_MT) (x₂₀ : ι_FS)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS) (s : ℕ) :
    TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) ≃
      TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  if h1 : s < r then saveFsEquiv x₂₀ stmt prf fsEnc ⟨s, h1⟩
  else if h2 : s - r < K * (d + 1) then saveMtEquiv x₁₀ iop encSym stmt prf mtEnc ⟨s - r, h2⟩
  else Equiv.refl _

/-- **Coherent BCS verifier-augmented two-channel QROM algorithm**: runs `A` on its original
registers, saves `A`'s output, executes `r` Fiat–Shamir queries on channel 2, and executes
`K * (d + 1)` Merkle verification queries on channel 1. -/
noncomputable def bcsVerifyAugment (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) :
    TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) where
  sched := A.sched ++ List.replicate r true ++ List.replicate (K * (d + 1)) false
  init := pushState (initEmbed x₁₀ x₂₀ w₀) A.init
  unitary k :=
    if k < A.sched.length then
      liftOrigAdv (A.unitary k)
    else if k = A.sched.length then
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapAdvEquiv.trans
        (prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc 0))).toLinearIsometry.comp
        (liftOrigAdv (A.unitary A.sched.length))
    else
      let s := k - A.sched.length - 1
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ((saveAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc s).trans
          (prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc (s + 1)))).toLinearIsometry

/-- Exact initial norm preservation of `bcsVerifyAugment`. -/
theorem norm_bcsVerifyAugment_init (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) :
    ‖(bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).init‖ = ‖A.init‖ :=
  norm_pushState (initEmbed_injective x₁₀ x₂₀ w₀) A.init

/-- Exact channel-1 and channel-2 query counts of `bcsVerifyAugment`. -/
theorem bcsVerifyAugment_schedCounts (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) :
    let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    schedCountChan1 A_aug.sched A_aug.sched.length =
        schedCountChan1 A.sched A.sched.length + K * (d + 1) ∧
      schedCountChan2 A_aug.sched A_aug.sched.length =
        schedCountChan2 A.sched A.sched.length + r := by
  simp only [schedCountChan1, schedCountChan2, List.take_length]
  simp [bcsVerifyAugment, List.count_replicate]

private theorem bcsVerifyAugment_runAt_phase1 (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) (t : ℕ) (ht : t ≤ A.sched.length) :
    (bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).runAt H₁ H₂ t =
      if t = A.sched.length then
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (swapAdvEquiv.trans (prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc 0))
          (pushState (initEmbed x₁₀ x₂₀ w₀) (A.runAt H₁ H₂ t))
      else pushState (initEmbed x₁₀ x₂₀ w₀) (A.runAt H₁ H₂ t) := by
  let emb := initEmbed (r := r) (d := d) (σ := σ) (K := K) (Chal := Chal) x₁₀ x₂₀ w₀
  let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
  have hunit (k : ℕ) (hk : k ≤ A.sched.length) (ψ) :
      A_aug.unitary k (pushState emb ψ) =
        if k = A.sched.length then LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (swapAdvEquiv.trans (prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc 0))
          (pushState emb (A.unitary k ψ)) else pushState emb (A.unitary k ψ) := by
    by_cases heq : k = A.sched.length
    · simp [A_aug, bcsVerifyAugment, emb, heq, liftOrigAdv_pushState_initEmbed]
    · simp [A_aug, bcsVerifyAugment, emb, heq, Nat.lt_of_le_of_ne hk heq,
        liftOrigAdv_pushState_initEmbed]
  induction t with
  | zero => exact hunit 0 ht A.init
  | succ t ih =>
    rw [TwoChannelQromAlg.runAt, TwoChannelQromAlg.runAt, ih (Nat.le_of_lt ht),
      ite_eq_right (Nat.ne_of_lt ht), List.getElem?_eq_getElem ht,
      show A_aug.sched[t]? = some (A.sched[t]'ht) by
        simp only [A_aug, bcsVerifyAugment, List.append_assoc, List.getElem?_append_left ht,
          List.getElem?_eq_getElem ht]]
    cases A.sched[t]'ht
    · rw [advOracleChan1_eq_piLpCongrLeft, advOracleChan1_eq_piLpCongrLeft,
        piLpCongrLeft_pushState_comm emb (initEmbed_injective x₁₀ x₂₀ w₀) (chan1AddEquiv H₁)
          (chan1AddEquiv H₁) (fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl), hunit _ ht]
    · rw [advOracleChan2_eq_piLpCongrLeft, advOracleChan2_eq_piLpCongrLeft,
        piLpCongrLeft_pushState_comm emb (initEmbed_injective x₁₀ x₂₀ w₀) (chan2AddEquiv H₂)
          (chan2AddEquiv H₂) (fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl), hunit _ ht]

omit [Fintype ι_MT] [Fintype ι_FS] [Fintype Chal] [Fintype W] in
private theorem bcsVerifyAugment_step_embed (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) (s : ℕ) (hs : s < r + K * (d + 1)) :
    (if s < r then
        saveAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc s ∘ chan2AddEquiv H₂ ∘
          prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc s
      else
        saveAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc s ∘ chan1AddEquiv H₁ ∘
          prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc s) ∘
        stageBaseEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂ s =
      stageBaseEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂ (s + 1) := by
  funext a
  by_cases h1 : s < r
  · have hfs : H₂ (bcsFsQuerySlot stmt prf fsEnc a (bcsPrefixChals stmt prf fsEnc H₂ a s) ⟨s, h1⟩) =
        bcsTrueChals stmt prf fsEnc H₂ a ⟨s, h1⟩ :=
      (congrArg H₂ (bcsFsQuerySlot_congr stmt prf fsEnc a
        (c₂ := bcsTrueChals stmt prf fsEnc H₂ a) ⟨s, h1⟩
        fun i hi => by simp [bcsPrefixChals, hi])).trans
        (bcsChallenge_chainedFS_eq (H₂ ∘ fsEnc) (stmt a) (prf a).roots ⟨s, h1⟩)
    have hupd : Function.update (bcsPrefixChals stmt prf fsEnc H₂ a s) ⟨s, h1⟩
        (bcsTrueChals stmt prf fsEnc H₂ a ⟨s, h1⟩) = bcsPrefixChals stmt prf fsEnc H₂ a (s + 1) :=
      funext fun i => by
        simp only [Function.update_apply, bcsPrefixChals]
        grind
    simp [h1, prepAt, saveAt, stageBaseEmbed, prepFsEquiv, saveFsEquiv, swapFsSlotEquiv,
      chan2AddEquiv, hfs, hupd, show s - r = 0 by omega, show s + 1 - r = 0 by omega,
      bcsPrefixChals]
  · have h2 : s - r < K * (d + 1) := by omega
    simp [h1, h2, prepAt, saveAt, stageBaseEmbed, prepMtEquiv, saveMtEquiv, swapMtSlotEquiv,
      chan1AddEquiv, bcsPrefixChals_eq_of_le stmt prf fsEnc H₂ a (by omega : r ≤ s),
      bcsPrefixChals_eq_of_le stmt prf fsEnc H₂ a (by omega : r ≤ s + 1),
      show s + 1 - r = (s - r) + 1 by omega,
      bcsTrueMtAux_eq_of_ge iop encSym stmt prf mtEnc fsEnc H₁ H₂ a (s - r) ⟨s - r, h2⟩ le_rfl,
      bcsTrueMtAux]

private theorem bcsVerifyAugment_runAt_phase2 (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) (s : ℕ) (hs : s ≤ r + K * (d + 1)) :
    (bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).runAt H₁ H₂
        (A.sched.length + s) =
      pushState
        (prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc s ∘
          stageBaseEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂ s)
        (A.runAt H₁ H₂ A.sched.length) := by
  let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
  induction s with
  | zero =>
    rw [add_zero, bcsVerifyAugment_runAt_phase1 x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A H₁ H₂
      _ le_rfl]
    simp only [↓reduceIte, piLpCongrLeft_pushState _ (initEmbed_injective x₁₀ x₂₀ w₀),
      Equiv.coe_trans, Function.comp_assoc]
    exact congrArg (pushState · _) (funext fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => by
      simp [initEmbed, swapAdvEquiv, stageBaseEmbed, bcsTrueMtAux, funext_iff, bcsPrefixChals])
  | succ s ih =>
    have hstep_inj := (prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc s).injective.comp
      (stageBaseEmbed_injective (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂ s)
    have hsched : A_aug.sched[A.sched.length + s]? = some (decide (s < r)) := by
      simp only [A_aug, bcsVerifyAugment, List.append_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append, List.length_replicate, List.getElem?_replicate]
      split_ifs <;> grind
    rw [show A.sched.length + (s + 1) = (A.sched.length + s) + 1 by omega,
      TwoChannelQromAlg.runAt, hsched, ih (Nat.le_of_lt hs)]
    by_cases h1 : s < r <;> simp only [h1, decide_true, decide_false, bcsVerifyAugment,
      show ¬ A.sched.length + s + 1 < A.sched.length by omega,
      show A.sched.length + s + 1 ≠ A.sched.length by omega, ↓reduceIte,
      show A.sched.length + s + 1 - A.sched.length - 1 = s by omega,
      LinearIsometryEquiv.coe_toLinearIsometry, advOracleChan1_eq_piLpCongrLeft,
      advOracleChan2_eq_piLpCongrLeft, piLpCongrLeft_pushState _ hstep_inj,
      piLpCongrLeft_pushState _ ((chan1AddEquiv H₁).injective.comp hstep_inj),
      piLpCongrLeft_pushState _ ((chan2AddEquiv H₂).injective.comp hstep_inj)] <;>
      simpa only [h1, ↓reduceIte, Equiv.coe_trans, Function.comp_assoc] using
        congrArg (pushState · _) (congrArg (prepAt x₁₀ x₂₀ iop encSym stmt prf mtEnc fsEnc
          (s + 1) ∘ ·) (bcsVerifyAugment_step_embed x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc
          H₁ H₂ s hs))

/-- **Exact Final State of `bcsVerifyAugment`**: after executing all scheduled queries,
`bcsVerifyAugment` sits in `pushState (bcsFinalEmbed ...) (A.runAt H₁ H₂ A.sched.length)`. -/
theorem bcsVerifyAugment_runAt_eq (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) :
    (bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).runAt H₁ H₂
        (bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).sched.length =
      pushState (bcsFinalEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂)
        (A.runAt H₁ H₂ A.sched.length) := by
  rw [show (bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).sched.length =
        A.sched.length + (r + K * (d + 1)) by simp [bcsVerifyAugment],
    bcsVerifyAugment_runAt_phase2 x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A H₁ H₂ _ le_rfl]
  exact congrArg (pushState · _) (funext fun a => by
    simp [prepAt, stageBaseEmbed, bcsFinalEmbed, bcsTrueMt,
      bcsPrefixChals_eq_of_le stmt prf fsEnc H₂ a (Nat.le_add_right r _)])

end BcsAugment

end Cslib.Crypto.QROM
