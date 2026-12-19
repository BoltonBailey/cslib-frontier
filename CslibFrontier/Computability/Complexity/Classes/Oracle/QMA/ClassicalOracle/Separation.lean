/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.OracleTask
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationOracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.QMAUpperBound
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.QCMALowerBound

/-!
# Classical-Oracle Separation of `QMA` and `QCMA` (Theorem 1.1)

Diagonalizes across the countable family of all polynomial-time uniform unitary-oracle verifier
families (`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) to construct an explicit classical
Boolean language oracle `A : Set (List Bool)` such that
`QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits` is strictly contained in
`QMAWithUnitaryOracle (languageUnitaryOracle A) encBits`, formalizing Theorem 1.1 of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026].

## Proof outline

Using `Cslib.Complexity.exists_forall_of_blocks` over length-indexed Spectral Forrelation blocks
`ForrelationBlock n`, each stage `V` invokes
`Cslib.Complexity.ClassicalOracleQMA.exists_forrelation_defeating_qcma` at a fresh length `n > m`
to plant a promise-satisfying pair `(S, U)` defeating `V` on `1^n`, then freezes all slices up to
`max n (V.description n).instructions.maxQueryArity`. Because an arity-`k` classical-oracle query
only decodes strings of length `< k` (`length_lt_of_decodeQueryWord_eq_some`), no later stage ever
changes `V`'s acceptance probability on `1^n`.

Combining the resulting oracle `A` with the `QMA^A` upper bound
(`Cslib.Complexity.spectralForrelationLanguage_mem_QMAWithUnitaryOracle`, Theorem 5.10) establishes
the unconditional classical-oracle separation `QCMA^A ⊂ QMA^A`.

## Main results

* `Cslib.Complexity.exists_classicalOracle_notMem_QCMAWithUnitaryOracle`: existence of a
  Spectral Forrelation classical oracle `A` with
  `spectralForrelationLanguage A ∉ QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits`.
* `Cslib.Complexity.exists_classicalOracle_QCMA_ssubset_QMA`: **Theorem 1.1** —
  `∃ A : Set (List Bool), QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits ⊂`
  `QMAWithUnitaryOracle (languageUnitaryOracle A) encBits`
  ([BostanciHaferkampNirkheZhandry2026], Theorem 1.1).
* `Cslib.Complexity.exists_isPermutationOracle_QCMA_ssubset_QMA`: immediate corollary separating
  `QCMA` from `QMA` relative to a classical permutation oracle `IsPermutationOracle U`.

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Sections 1 and 14 (Theorem 1.1)
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Quantum Cslib.Complexity.ClassicalOracleQMA Turing.MultiTapeTM

/-! ### Length-indexed Spectral Forrelation oracle blocks -/

section BlockAssembly

private structure ForrelationBlock (n : ℕ) where
  S : BitString n → Bool
  U : BitString n → Bool
  promise : 1 ≤ n → IsAtLeastForrelated (59 / 100) S U ∨ IsAtMostForrelated (57 / 100) S U

private def emptyForrelationBlock (n : ℕ) : ForrelationBlock n where
  S := fun _ => false
  U := fun _ => false
  promise := fun _ => Or.inr (isAtMostForrelated_false (by norm_num) _)

private def assembleOracle (b : ∀ n, ForrelationBlock n) : Set (List Bool) :=
  { w | match w with
    | false :: t => (b t.length).S (fun i => t[i.val]) = true
    | true :: t => (b t.length).U (fun i => t[i.val]) = true
    | [] => False }

private theorem assembleOracle_eval_ofFn (f : ∀ n, BitString n → Bool) (n : ℕ) (x : BitString n) :
    f (List.ofFn x).length (fun i => (List.ofFn x)[i.val]) = f n x := by
  have hcast : ∀ (m : ℕ) (hm : m = n) (g : Fin m → Bool),
      f m g = f n (fun i => g (i.cast hm.symm)) := by
    rintro _ rfl g; rfl
  rw [hcast (List.ofFn x).length (List.length_ofFn (f := x))]
  simp

private theorem oracleS_assembleOracle (b : ∀ n, ForrelationBlock n) (n : ℕ) :
    oracleS (assembleOracle b) n = (b n).S := by
  classical
  funext x
  simp only [oracleS, assembleOracle, Set.mem_ofPred_eq,
    assembleOracle_eval_ofFn (fun m => (b m).S)]
  cases (b n).S x <;> simp

private theorem oracleU_assembleOracle (b : ∀ n, ForrelationBlock n) (n : ℕ) :
    oracleU (assembleOracle b) n = (b n).U := by
  classical
  funext y
  simp only [oracleU, assembleOracle, Set.mem_ofPred_eq,
    assembleOracle_eval_ofFn (fun m => (b m).U)]
  cases (b n).U y <;> simp

private theorem isSpectralForrelationOracle_assembleOracle (b : ∀ n, ForrelationBlock n) :
    IsSpectralForrelationOracle (assembleOracle b) := fun n hn => by
  rw [oracleS_assembleOracle, oracleU_assembleOracle]
  exact (b n).promise hn

private theorem assembleOracle_update (b : ∀ n, ForrelationBlock n) (n : ℕ)
    (blk : ForrelationBlock n) :
    assembleOracle (Function.update b n blk) = plantSU (assembleOracle b) n blk.S blk.U := by
  ext w
  cases w with
  | nil => simp [assembleOracle, plantSU]
  | cons bit t =>
    by_cases ht : t.length = n
    · subst ht
      have hof : List.ofFn (fun i : Fin t.length => t[i.val]) = t :=
        List.ext_getElem (by simp) fun i h1 h2 => by simp
      cases bit
      · have h1 := false_cons_ofFn_mem_plantSU (A := assembleOracle b)
          (S := blk.S) (U := blk.U) (fun i : Fin t.length => t[i.val])
        rw [hof] at h1
        simpa [assembleOracle, Function.update_self] using h1.symm
      · have h1 := true_cons_ofFn_mem_plantSU (A := assembleOracle b)
          (S := blk.S) (U := blk.U) (fun i : Fin t.length => t[i.val])
        rw [hof] at h1
        simpa [assembleOracle, Function.update_self] using h1.symm
    · have hlen : (bit :: t).length ≠ n + 1 := by simp [ht]
      rw [mem_plantSU_of_length_ne hlen]
      cases bit <;> simp [assembleOracle, Function.update_of_ne ht]

private theorem languageUnitaryOracle_eq_of_agree_lt {A B : Set (List Bool)} {k : ℕ}
    (h : ∀ w : List Bool, w.length < k → (w ∈ A ↔ w ∈ B)) :
    languageUnitaryOracle A k = languageUnitaryOracle B k := by
  rw [languageUnitaryOracle_apply, languageUnitaryOracle_apply]
  congr 1
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ a =>
      ext z i
      have hbit : languageOracleBit A (Fin.init z) = languageOracleBit B (Fin.init z) := by
        classical
        unfold languageOracleBit
        cases hw : decodeQueryWord (List.ofFn (Fin.init z)) with
        | none => rfl
        | some w =>
          have hlt : w.length < a + 2 := by
            have := length_lt_of_decodeQueryWord_eq_some hw
            simp only [List.length_ofFn] at this
            omega
          simp [h w hlt]
      change Function.update z (Fin.last (a + 1)) (z (Fin.last (a + 1)) ^^
        languageOracleBit A (Fin.init z)) i =
        Function.update z (Fin.last (a + 1)) (z (Fin.last (a + 1)) ^^
          languageOracleBit B (Fin.init z)) i
      rw [hbit]

private theorem languageUnitaryOracle_assembleOracle_congr {b c : ∀ n, ForrelationBlock n} {m : ℕ}
    (hc : ∀ r ≤ m, c r = b r) {k : ℕ} (hk : k ≤ m) :
    languageUnitaryOracle (assembleOracle c) k = languageUnitaryOracle (assembleOracle b) k := by
  refine languageUnitaryOracle_eq_of_agree_lt fun w hw => ?_
  cases w with
  | nil => simp [assembleOracle]
  | cons bit t =>
    have htle : t.length ≤ m := by simp only [List.length_cons] at hw; omega
    cases bit <;> simp [assembleOracle, hc t.length htle]

end BlockAssembly

/-! ### Stage diagonalization and Flagship Theorem 1.1 -/

section Diagonalization

/-- **Existence of a classical oracle defeating every `QCMA` verifier**: there exists a Spectral
Forrelation classical language oracle `A : Set (List Bool)` such that
`spectralForrelationLanguage A ∉ QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits`. -/
theorem exists_classicalOracle_notMem_QCMAWithUnitaryOracle :
    ∃ A : Set (List Bool),
      IsSpectralForrelationOracle A ∧
      spectralForrelationLanguage A ∉ QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits := by
  classical
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (ι := UniformUnitaryOracleVerifierFamily)
    (Block := ForrelationBlock) emptyForrelationBlock
    (fun V c => ∃ x : List Bool,
      ¬((x ∈ spectralForrelationLanguage (assembleOracle c) →
            ∃ w, 2 / 3 ≤ V.acceptProb (languageUnitaryOracle (assembleOracle c)) x (ket w)) ∧
        (x ∉ spectralForrelationLanguage (assembleOracle c) →
            ∀ w, V.acceptProb (languageUnitaryOracle (assembleOracle c)) x (ket w) ≤ 1 / 3)))
    fun V b m hbm => by
      obtain ⟨n, hmn, hn1, S, U, hprom, hdefeat⟩ :=
        exists_forrelation_defeating_qcma V (assembleOracle b) m
      let blk : ForrelationBlock n := ⟨S, U, fun _ => hprom⟩
      let b' := Function.update b n blk
      set m' : ℕ := max n (V.description n).instructions.maxQueryArity
      set x : List Bool := List.replicate n true
      have hxlen : x.length = n := List.length_replicate
      refine ⟨m', b',
        fun r hr => by
          have hrn : r ≠ n := by omega
          simpa [b', hrn] using hbm r (by omega),
        fun r hr => by
          have hrn : r ≠ n := by omega
          simp [b', hrn],
        fun c hc => ⟨x, fun ⟨hyes, hno⟩ => ?_⟩⟩
      have hcn : c n = blk := (hc n (le_max_left _ _)).trans (Function.update_self n blk b)
      have hS : oracleS (assembleOracle c) n = S := by
        rw [oracleS_assembleOracle, hcn]
      have hU : oracleU (assembleOracle c) n = U := by
        rw [oracleU_assembleOracle, hcn]
      have hmem_iff : x ∈ spectralForrelationLanguage (assembleOracle c) ↔
          IsAtLeastForrelated (59 / 100) S U := by
        have hrep : ∀ a ∈ x, a = true := fun a ha => (List.mem_replicate.mp ha).2
        have hforr : IsAtLeastForrelated (59 / 100) (oracleS (assembleOracle c) x.length)
            (oracleU (assembleOracle c) x.length) ↔ IsAtLeastForrelated (59 / 100) S U := by
          have hgen : ∀ (k : ℕ) (hk : k = n),
              IsAtLeastForrelated (59 / 100) (oracleS (assembleOracle c) k)
                (oracleU (assembleOracle c) k) ↔ IsAtLeastForrelated (59 / 100) S U := by
            rintro _ rfl; rw [hS, hU]
          exact hgen x.length hxlen
        exact ⟨fun h => hforr.mp h.2.2, fun h => ⟨by omega, hrep, hforr.mpr h⟩⟩
      have hacc (w : Fin (V.description x.length).witnessLength → Bool) :
          V.acceptProb (languageUnitaryOracle (assembleOracle c)) x (ket w) =
            V.acceptProb (languageUnitaryOracle (plantSU (assembleOracle b) n S U)) x (ket w) := by
        rw [← assembleOracle_update b n blk]
        exact V.acceptProb_congr_of_oracle_eq x (ket w) fun k hk =>
          languageUnitaryOracle_assembleOracle_congr hc ((hxlen ▸ hk).trans (le_max_right _ _))
      apply hdefeat
      refine ⟨fun hge => ?_, fun hle w => ?_⟩
      · obtain ⟨w, hw⟩ := hyes (hmem_iff.mpr hge)
        exact ⟨w, hacc w ▸ hw⟩
      · have hnot : x ∉ spectralForrelationLanguage (assembleOracle c) := fun hm =>
          not_isAtLeastForrelated_and_isAtMostForrelated (by norm_num) ⟨hmem_iff.mp hm, hle⟩
        exact hacc w ▸ hno hnot w
  exact ⟨assembleOracle b, isSpectralForrelationOracle_assembleOracle b,
    fun ⟨V, hV⟩ => (hb V).elim fun x hx => hx (hV x)⟩

/-- **Theorem 1.1 (Bostanci–Haferkamp–Nirkhe–Zhandry Classical-Oracle Separation,
`QCMA^A ⊂ QMA^A`)**: there exists a classical Boolean language oracle `A : Set (List Bool)`
relative to which `QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits` is strictly contained
in `QMAWithUnitaryOracle (languageUnitaryOracle A) encBits`
([BostanciHaferkampNirkheZhandry2026], Theorem 1.1). -/
theorem exists_classicalOracle_QCMA_ssubset_QMA :
    ∃ A : Set (List Bool),
      QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits ⊂
        QMAWithUnitaryOracle (languageUnitaryOracle A) encBits := by
  obtain ⟨A, hA, hnot⟩ := exists_classicalOracle_notMem_QCMAWithUnitaryOracle
  exact ⟨A, QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle (languageUnitaryOracle A) encBits,
    fun hsub => hnot (hsub (spectralForrelationLanguage_mem_QMAWithUnitaryOracle hA))⟩

/-- Corollary: `languageUnitaryOracle A` is a permutation oracle (`IsPermutationOracle`), so
Theorem 1.1 immediately yields an unconditional permutation-oracle separation `QCMA^U ⊂ QMA^U`. -/
theorem exists_isPermutationOracle_QCMA_ssubset_QMA :
    ∃ U : UnitaryOracle,
      IsPermutationOracle U ∧
      QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits := by
  obtain ⟨A, hsep⟩ := exists_classicalOracle_QCMA_ssubset_QMA
  exact ⟨languageUnitaryOracle A, isPermutationOracle_languageUnitaryOracle A, hsep⟩

/-- Non-vacuity check: assembling the constant `emptyForrelationBlock` family yields a valid
Spectral Forrelation oracle whose language is empty. -/
private example :
    IsSpectralForrelationOracle (assembleOracle emptyForrelationBlock) ∧
      [true] ∉ spectralForrelationLanguage (assembleOracle emptyForrelationBlock) := by
  refine ⟨isSpectralForrelationOracle_assembleOracle _, fun hm => ?_⟩
  simp only [spectralForrelationLanguage, Set.mem_ofPred_eq, List.length_singleton,
    oracleS_assembleOracle, oracleU_assembleOracle, emptyForrelationBlock] at hm
  exact not_isAtLeastForrelated_and_isAtMostForrelated (t₁ := 0) (by norm_num)
    ⟨hm.2.2, isAtMostForrelated_false le_rfl _⟩

end Diagonalization

end Cslib.Complexity
