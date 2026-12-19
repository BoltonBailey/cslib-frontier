/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.QueryAccounting
public import CslibFrontier.Crypto.Protocols.Ligero.IOP

/-!
# Per-Round Query Accounting and BCS Merkle Verification Cost for Ligero

Applies `Cslib.Crypto.Protocols.BCS.PublicCoinIOP` query accounting directly to the canonical
2-round full Ligero IOP (`Cslib.Crypto.Protocols.Ligero.ligeroPublicCoinIOP`), establishing exact
per-round query bounds `![t, 1]` (`t` Round-0 column openings and `1` Round-1 response opening),
exact total query complexity `t + 1`, and the resulting `(t + 1) * (d + 1)` Merkle hash query cost
for `bcsVerifyROM` ([BenSassonChiesaSpooner2016], locator not verified;
[AmesHazayIshaiVenkitasubramaniam2017], Sections 4.1–4.2, pp. 2092–2094).

## Main results

* `Cslib.Crypto.Protocols.Ligero.ligeroPublicCoinIOP_hasRoundQueryBound`: `ligeroPublicCoinIOP`
  satisfies `PublicCoinIOP.HasRoundQueryBound ![t, 1]`.
* `Cslib.Crypto.Protocols.Ligero.ligeroPublicCoinIOP_queryComplexity`: exact verifier query
  complexity `t + 1` for every statement and challenge vector.
* `Cslib.Crypto.Protocols.Ligero.ligeroPublicCoinIOP_bcsVerifyROM_cost`: concrete Merkle hash
  query bound `(t + 1) * (d + 1)` for `bcsVerifyROM` on `ligeroPublicCoinIOP`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], Sections 4.1–4.2, pp. 2092–2094.
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Cslib.Crypto.Protocols.BCS Cslib.OracleComp

section LigeroQueryAccounting

variable {F : Type} [Field F] {m nLin nQuad w n k d rRep t : ℕ}

/-- **Per-round query bound for `ligeroPublicCoinIOP`**: Round 0 receives `t` column openings and
Round 1 receives `1` response opening (`HasRoundQueryBound ![t, 1]`). -/
theorem ligeroPublicCoinIOP_hasRoundQueryBound (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep) :
    (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd masks).HasRoundQueryBound ![t, 1] := by
  intro x chals j
  fin_cases j
  · change (((1, ⟨0, Nat.two_pow_pos d⟩) :: List.ofFn fun q : Fin t =>
      ((0 : Fin 2),
        (⟨((chals 1).2 q).val, lt_of_lt_of_le ((chals 1).2 q).isLt hnd⟩ : Fin (2 ^ d)))).filter
      (fun q => q.1 == (0 : Fin 2))).length ≤ t
    have hne : ((1 : Fin 2) == (0 : Fin 2)) = false := by decide
    rw [List.filter_cons, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (List.length_filter_le _ _).trans (by simp only [List.length_ofFn, le_rfl])
  · change (((1, ⟨0, Nat.two_pow_pos d⟩) :: List.ofFn fun q : Fin t =>
      ((0 : Fin 2),
        (⟨((chals 1).2 q).val, lt_of_lt_of_le ((chals 1).2 q).isLt hnd⟩ : Fin (2 ^ d)))).filter
      (fun q => q.1 == (1 : Fin 2))).length ≤ 1
    have heq : ((1 : Fin 2) == (1 : Fin 2)) = true := by decide
    have hnil : (List.ofFn fun q : Fin t =>
        ((0 : Fin 2),
          (⟨((chals 1).2 q).val, lt_of_lt_of_le ((chals 1).2 q).isLt hnd⟩ : Fin (2 ^ d)))).filter
        (fun q => q.1 == (1 : Fin 2)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩
      change ¬ ((0 : Fin 2) == (1 : Fin 2)) = true
      decide
    simp only [List.filter_cons, heq, ↓reduceIte, hnil, List.length_singleton, le_rfl]

/-- **Exact verifier query complexity of `ligeroPublicCoinIOP`**: every statement and challenge
vector triggers exactly `t + 1` oracle queries. -/
theorem ligeroPublicCoinIOP_queryComplexity (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (chals : Fin 2 → LigeroChal F m nLin nQuad n rRep t) :
    (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd masks).queryComplexity x chals = t + 1 := by
  simp only [PublicCoinIOP.queryComplexity_eq, ligeroPublicCoinIOP, List.length_cons,
    List.length_ofFn]

/-- **Concrete BCS Merkle verification cost for `ligeroPublicCoinIOP`**: `bcsVerifyROM` makes at
most `(t + 1) * (d + 1)` Merkle hash queries for every statement `x` and proof `prf`, directly via
`isCostBounded_bcsMTCost_bcsVerifyROM_of_hasRoundQueryBound`. -/
theorem ligeroPublicCoinIOP_bcsVerifyROM_cost (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep)
    (encSym : LigeroOracleSym F m n rRep → List Bool)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (prf : BCSProof 2 (LigeroOracleSym F m n rRep)) :
    IsCostBounded bcsMTCost
      (bcsVerifyROM (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
        (rRep := rRep) (t := t) α hnd masks) encSym x prf)
      ((t + 1) * (d + 1)) := by
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using
    isCostBounded_bcsMTCost_bcsVerifyROM_of_hasRoundQueryBound
      (ligeroPublicCoinIOP_hasRoundQueryBound (m := m) (nLin := nLin) (nQuad := nQuad) (w := w)
        (k := k) (rRep := rRep) (t := t) α hnd masks) encSym x prf

end LigeroQueryAccounting

-- Concrete sanity check at `t = 2, d = 2, n = 2`: `queryComplexity = 3` and Merkle verification
-- cost `9`.
private example {F : Type} [Field F] (α : Fin 2 → F)
    (encSym : LigeroOracleSym F 2 2 1 → List Bool)
    (x : LigeroFullStmt F 2 1 1 1 2 1 α)
    (chals : Fin 2 → LigeroChal F 2 1 1 2 1 2)
    (prf : BCSProof 2 (LigeroOracleSym F 2 2 1)) :
    let hnd : 2 ≤ 2 ^ 2 := by decide
    let iop := ligeroPublicCoinIOP (m := 2) (nLin := 1) (nQuad := 1) (w := 1) (k := 1) (rRep := 1)
      (t := 2) α hnd
    iop.queryComplexity x chals = 3 ∧
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) 9 := by
  have hnd : 2 ≤ 2 ^ 2 := by decide
  exact ⟨ligeroPublicCoinIOP_queryComplexity α hnd (zeroBlinding F 2 1) x chals,
    ligeroPublicCoinIOP_bcsVerifyROM_cost α hnd (zeroBlinding F 2 1) encSym x prf⟩

end Cslib.Crypto.Protocols.Ligero
