/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Bridge

/-!
# A classical read of an encoded compressed register

Measuring the read scratch gives a bit string. On the image of the purified table isometry,
only the strings encoding actual values have positive probability, even when the all-zero
string is outside the encoding. The identity below is for each measurement branch before
normalization, so it also gives the probability and residual state of an adaptive read.

## Main results

* `DBLayout.typedBridge_read` intertwines a scratch measurement and reset with the corresponding
  projection on the table, for every bit string.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleLayout.DBLayout

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
  Matrix Finset

open Cslib.Quantum.TableRegister

open scoped Kronecker

variable {W U X : Type} [Wires W] [Wires U] [Fintype X] [DecidableEq X]
  {V : X → Type} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [∀ x, Nonempty (V x)]
  {n : ℕ} (Ref : Type) [Fintype Ref] [DecidableEq Ref] (enc : (x : X) → V x ↪ (Fin n → Bool))
  {L : DBLayout U X n} {ι : W ↪ U}

private noncomputable abbrev readBlock (x : X) (h : Fin n → Bool) :=
  scratchBlock (compressedQuery (V x) (typedScratchXor (enc x))) h (fun _ => false)

private theorem readBlock_mul_J (x : X) (h : Fin n → Bool) :
    onRegister x (readBlock enc x h) * J (ClosedDev W Ref) V =
      J (ClosedDev W Ref) V * ctrl (fun t : Table V =>
        if enc x (t x) = h then 1 else 0) := by
  let out (o : Option (V x)) : Fin n → Bool := o.elim (fun _ => false) (enc x)
  have he (o : Option (V x)) :
      typedScratchXor (enc x) o h (fun _ => false) = if out o = h then 1 else 0 := by
    cases o with
    | none => simp [typedScratchXor, out, Matrix.one_apply, eq_comm]
    | some v => exact xorMat_apply_zero _ _
  have hc : ctrl (fun b : Database V =>
        if out (b x) = h then (1 : Matrix (ClosedDev W Ref) _ ℂ) else 0) =
      onRegister x (diagonal fun o => if out o = h then 1 else 0) := by
    rw [onRegister_diagonal]
    congr 1
    funext b
    split_ifs <;> simp
  rw [readBlock, scratchBlock_compressedQuery]
  simp only [he]
  rw [← FAllD_mul_onRegister_mul_FAllD, ← hc, conj_ctrl_mul_J]
  rfl

omit [Fintype Ref] in
/-- Split off the untouched wires and reference from the typed read gate. -/
theorem placed_typedRead (x : X) :
    placedGate Ref (L.readEmb x) (typedReadGate (enc x)) =
      (atRegister (W := fun _ : X => Fin (n + 1) → Bool) x (typedReadReg (enc x)) ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) _ ℂ)).submatrix (L.readSplit Ref)
        (L.readSplit Ref) := by
  ext ⟨z, r⟩ ⟨z', r'⟩
  rw [placedGate, kronecker_apply, place_apply, submatrix_apply, readSplit_apply, readSplit_apply,
    kronecker_apply, atRegister_apply, typedReadGate_coe, submatrix_apply,
    L.readWiresEquiv_comp_readEmb, L.readWiresEquiv_comp_readEmb]
  dsimp only
  by_cases hd : ∀ y, y ≠ x → L.dbWires z y = L.dbWires z' y
  · by_cases ho : (fun j : L.OffSD => z j.val) = fun j => z' j.val
    · rw [ite_eq_left ((L.agree_off_readEmb_iff x z z').2 ⟨hd, ho⟩), ite_eq_left hd, ho]
      simp [Matrix.one_apply]
    · rw [ite_eq_right fun h => ho ((L.agree_off_readEmb_iff x z z').1 h).2]
      simp [Matrix.one_apply, ho]
  · rw [ite_eq_right fun h => hd ((L.agree_off_readEmb_iff x z z').1 h).1, ite_eq_right hd]
    simp

private noncomputable abbrev measuredRead (x : X) (h : Fin n → Bool) :=
  placedGate Ref L.scr (xorConstGate h) * placedOutcome Ref L.scr h *
    placedGate Ref (L.readEmb x) (typedReadGate (enc x))

private theorem measuredRead_eq (x : X) (h : Fin n → Bool) :
    measuredRead (L := L) Ref enc x h =
      (((Matrix.single (fun _ => false) h (1 : ℂ) ⊗ₖ
          (1 : Matrix (DenseWires X n) _ ℂ)) *
            atRegister (W := fun _ : X => Fin (n + 1) → Bool) x (typedReadReg (enc x))) ⊗ₖ
        (1 : Matrix ((L.OffSD → Bool) × Ref) _ ℂ)).submatrix (L.readSplit Ref)
        (L.readSplit Ref) := by
  rw [measuredRead, L.placedGate_scr_mul_placedOutcome Ref h, placed_typedRead Ref enc x,
    submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

omit [∀ x, Nonempty (V x)] in
private theorem readValid (x : X) (h : Fin n → Bool) (b b' : Database V) :
    atRegister (W := fun _ : X => Fin (n + 1) → Bool) x (typedReadReg (enc x))
      (h, typedDbEmbed enc b)
        (fun _ => false, typedDbEmbed enc b') = tableOp x (readBlock enc x h) b b' := by
  rw [atRegister_apply, tableOp_apply]
  refine if_congr ?_ ?_ rfl
  · simp only [Function.update_eq_iff, true_and, typedDbEmbed_apply,
      EmbeddingLike.apply_eq_iff_eq]
  · exact blockEmbed_apply_embed (e := typedReadEmbed (enc x)) _ _ (h, b x)
      (fun _ => false, b' x)

private theorem measuredRead_entry (hι : L.Avoids ι) (x : X) (h : Fin n → Bool)
    (p p' : ClosedDev W Ref × Database V) :
    measuredRead (L := L) Ref enc x h (typedBridgeEmb Ref enc hι p)
        (typedBridgeEmb Ref enc hι p') = onRegister x (readBlock enc x h) p p' := by
  obtain ⟨⟨z, r⟩, b⟩ := p
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  rw [measuredRead_eq, submatrix_apply, typedBridgeEmb_apply, typedBridgeEmb_apply,
    readSplit_apply, readSplit_apply]
  dsimp only
  rw [hι.scrBits_assemble, hι.scrBits_assemble, hι.dbWires_assemble, hι.dbWires_assemble,
    kronecker_apply, single_kronecker_one_mul_apply, ite_eq_left rfl, readValid,
    onRegister, kronecker_apply, Matrix.one_apply, Matrix.one_apply, mul_comm]
  congr 1
  refine if_congr ?_ rfl rfl
  simp only [Prod.mk.injEq, hι.offSD_assemble_eq_iff]

omit [Fintype X] [DecidableEq X] in
private theorem measuredRead_compl [Finite X] (hι : L.Avoids ι) (x : X) (h : Fin n → Bool)
    (c : EmbCompl (typedBridgeEmb Ref enc hι)) (p' : ClosedDev W Ref × Database V) :
    measuredRead (L := L) Ref enc x h c.val (typedBridgeEmb Ref enc hι p') = 0 := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨⟨zc, rc⟩, hc⟩ := c
  obtain ⟨⟨z', r'⟩, b'⟩ := p'
  by_contra hne
  apply hc
  rw [measuredRead_eq, submatrix_apply, typedBridgeEmb_apply, readSplit_apply,
    readSplit_apply] at hne
  dsimp only at hne
  rw [hι.scrBits_assemble, hι.dbWires_assemble, kronecker_apply,
    single_kronecker_one_mul_apply] at hne
  split_ifs at hne with hs
  · have hl := left_ne_zero_of_mul hne
    have hr := right_ne_zero_of_mul hne
    have hoff : (fun j : L.OffSD => zc j.val) =
        fun j => L.assemble ι z' (typedDbEmbed enc b') j.val := by
      by_contra hh
      exact hr (Matrix.one_apply_ne fun h' => hh (congrArg Prod.fst h'))
    refine hι.exists_typedBridgeEmb_eq_of_agree Ref enc (fun j => ∃ s, L.sdPos s = j) ?_
      (fun j hj => congrFun hoff ⟨j, hj⟩) ?_
    · rintro j ⟨k | p, rfl⟩ _ hd
      · exact congrFun hs.symm k
      · exact absurd ⟨p, rfl⟩ hd
    · rw [atRegister_apply] at hl
      split_ifs at hl with he
      · have hv : ∃ t, typedRegEmbed (enc x) t = L.dbWires zc x := by
          by_contra hn
          exact hl (blockEmbed_apply_compl_embed (e := typedReadEmbed (enc x)) _ _
            ⟨(h, L.dbWires zc x), fun ⟨t, ht⟩ => hn ⟨t.2, congrArg Prod.snd ht⟩⟩
            ((fun _ => false), b' x))
        obtain ⟨t, ht⟩ := hv
        refine ⟨Function.update b' x t, funext fun y => ?_⟩
        by_cases hy : y = x
        · subst y
          simpa only [typedDbEmbed_apply, Function.update_self] using ht
        · simpa only [typedDbEmbed_apply, Function.update_of_ne hy] using (he y hy).symm
      · exact (hl rfl).elim
  · exact absurd (zero_mul _) hne

/-- For a scratch outcome `h`, the branch of the compressed read followed by reset is
the projection onto precisely those purified tables whose value encodes to `h`. -/
theorem typedBridge_read (hι : L.Avoids ι) (x : X) (h : Fin n → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table V)) :
    (placedGate Ref L.scr (xorConstGate h)).toEuclideanLin
        ((placedOutcome Ref L.scr h).toEuclideanLin
          ((placedGate Ref (L.readEmb x) (typedReadGate (enc x))).toEuclideanLin
            (typedBridge Ref enc hι φ))) =
      typedBridge Ref enc hι
        ((ctrl fun t : Table V => if enc x (t x) = h then 1 else 0).toEuclideanLin φ) := by
  have hh := typedBridge_intertwine Ref enc hι (measuredRead_entry Ref enc hι x h)
    (measuredRead_compl Ref enc hι x h) (readBlock_mul_J (W := W) Ref enc x h) φ
  simpa only [measuredRead, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hh

end Cslib.Crypto.Protocols.UC.Quantum.OracleLayout.DBLayout
