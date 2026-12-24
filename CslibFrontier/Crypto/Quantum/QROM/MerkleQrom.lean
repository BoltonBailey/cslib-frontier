/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CollisionQrom
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
import CslibFrontier.Crypto.Quantum.QROM.SeqAugment
import CslibFrontier.Foundations.Data.BitString.List

/-!
# Coherent QROM Merkle Tree Position-Binding Reduction

This module proves position binding of `Cslib.Crypto.merkleVerify` in the Quantum Random Oracle
Model (QROM) against the canonical bit-string oracle `fun _ b => List.ofFn (H (mtEnc b))` induced
by a uniform random oracle `H : ι → BitString lam`.

Given any `q`-query quantum algorithm `A` (`‖A.init‖ ≤ 1`) outputting a root, a position, and two
depth-`d` Merkle openings `(leaf₁, path₁)` and `(leaf₂, path₂)` (with no auxiliary
collision-witness outputs), we coherently augment `A` via `seqQueryAugment`
(`CslibFrontier.Crypto.Quantum.QROM.SeqAugment`) with `2 * d` additional `addStep` queries (`d` per
path, levels `0, …, d - 1`) into fresh ancilla accumulators. Those `2 * d` digests reconstruct both
`merkleInputs` lists and hence `extractMerkleCollision` purely from the final register (at `d = 0`,
zero extra queries are needed). Applying `qrom_collision_bound` (`bitStringQromRange lam`) at
`q + 2 * d` queries yields `6 * ((q + 2 * d) * √(q + 2 * d) + 2)² / 2 ^ lam`.

**Model scope:** Adversaries are modeled as `QuantumOracleAlg ι (BitString lam) W` (fixed query
count, table-independent step isometries, single final measurement; no intermediate measurements,
parallel queries, or quantum advice).

## Main results

* `Cslib.Crypto.QROM.qrom_merkle_binding_bound`, `Cslib.Crypto.QROM.qrom_merkle_binding_run_bound`:
  QROM Merkle position-binding bounds for `A.runAt addStep H q` and `A.run addStep H`
  (`A.queries ≤ q`) with `2 * d` coherent extraction queries.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (compressed-oracle collision bound; locator not
  verified).
* [G. Brassard, P. Høyer, A. Tapp, *Quantum Cryptanalysis of Hash and Claw-Free
  Functions*][BHT1998], LATIN 1998, LNCS 1380, pp. 163–169 (matching collision-finding exponent;
  verified in preprint *Quantum Algorithm for the Collision Problem*, `arXiv:quant-ph/9705002v1`,
  Section 2, algorithm `Collision`, Theorems 1–2, and Corollary 3, printed/PDF pp. 3–6).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 8.9.1 (Authenticated data structures, Theorem 8.8, classical Merkle binding;
  printed pp. 323–324 / PDF pp. 339–340).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Turing.MultiTapeTM
open scoped BigOperators

/-! ### Deterministic Merkle collision lifting -/

section DeterministicHelpers

private theorem toBits_mtEnc_of_mem_merkleInputs {ι : Type*} {lam d : ℕ}
    (toBits : ι → List Bool) (mtEnc : List Bool → ι) (H : ι → BitString lam)
    {root leaf : List Bool} {pos : ℕ} {path : List (List Bool)}
    (hver : merkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] d root pos leaf path = true)
    (hleaf : toBits (mtEnc leaf) = leaf)
    (hnode : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = lam → l₂.length = lam →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    {x : List Bool}
    (hx : x ∈ merkleInputs (fun _ b => List.ofFn (H (mtEnc b))) [] leaf pos path) :
    toBits (mtEnc x) = x := by
  obtain ⟨hlen, -, hlabels, hroot⟩ := merkleVerify_eq_true_iff.mp hver
  rcases eq_or_ne d 0 with rfl | hd
  · exact (List.mem_singleton.mp (List.length_eq_zero_iff.mp hlen ▸ hx)).symm ▸ hleaf
  · exact (eq_or_isDigestPair_of_mem_merkleInputs (fun _ => List.length_ofFn)
      (fun s hs => (hlabels s hs).trans (hroot ▸ List.length_ofFn)) hx).elim
      (· ▸ hleaf) fun hp =>
        let ⟨_, _, hl₁, hl₂, h⟩ := isDigestPair_eq_true_iff.mp hp
        h ▸ hnode hd _ _ hl₁ hl₂

private theorem mtEnc_collision_of_merkleVerify {ι : Type*} {lam d : ℕ}
    (toBits : ι → List Bool) (mtEnc : List Bool → ι) (H : ι → BitString lam)
    {root leaf₁ leaf₂ : List Bool} {pos : ℕ} {path₁ path₂ : List (List Bool)}
    (h₁ : merkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] d root pos leaf₁ path₁ = true)
    (h₂ : merkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] d root pos leaf₂ path₂ = true)
    (hne : leaf₁ ≠ leaf₂)
    (hleaf₁ : toBits (mtEnc leaf₁) = leaf₁) (hleaf₂ : toBits (mtEnc leaf₂) = leaf₂)
    (hnode : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = lam → l₂.length = lam →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂)) :
    let col := extractMerkleCollision (fun _ b => List.ofFn (H (mtEnc b))) []
      leaf₁ leaf₂ pos path₁ path₂
    mtEnc col.1 ≠ mtEnc col.2 ∧ H (mtEnc col.1) = H (mtEnc col.2) := by
  obtain ⟨-, -, hne_ext, hhash_ext⟩ :=
    isCollision_eq_true_iff.mp (isCollision_of_merkleVerify h₁ h₂ hne 0)
  obtain ⟨hmem₁, hmem₂⟩ := mem_merkleInputs_of_extractMerkleCollision hne_ext
  exact ⟨fun heq => hne_ext <|
      (toBits_mtEnc_of_mem_merkleInputs toBits mtEnc H h₁ hleaf₁ hnode hmem₁).symm.trans <|
      (congrArg toBits heq).trans
        (toBits_mtEnc_of_mem_merkleInputs toBits mtEnc H h₂ hleaf₂ hnode hmem₂),
    by simpa only [Cslib.BitString.ofList_ofFn] using
      congrArg (Cslib.BitString.ofList lam) hhash_ext⟩

end DeterministicHelpers

/-! ### Pure-register Merkle input reconstruction and causal query schedule -/

section MerkleReconstruction

private def mtInputFromAcc {d lam : ℕ} (leaf : List Bool) (pos : ℕ)
    (path : List (List Bool)) (acc : Fin d → BitString lam) : ℕ → List Bool
  | 0 => leaf
  | t + 1 =>
    if h : t < d then
      let node := List.ofFn (acc ⟨t, h⟩)
      let sib := path[t]?.getD []
      if (pos / 2 ^ t) % 2 = 0 then encProd encBits encBits (node, sib)
      else encProd encBits encBits (sib, node)
    else []

private def mtInputsListFromAcc {d lam : ℕ} (leaf : List Bool) (pos : ℕ)
    (path : List (List Bool)) (acc : Fin d → BitString lam) : ℕ → List (List Bool)
  | 0 => [leaf]
  | t + 1 => mtInputFromAcc leaf pos path acc (t + 1) :: mtInputsListFromAcc leaf pos path acc t

private theorem mtInputsListFromAcc_headD {d lam : ℕ} (leaf : List Bool) (pos : ℕ)
    (path : List (List Bool)) (acc : Fin d → BitString lam) (t : ℕ) :
    (mtInputsListFromAcc leaf pos path acc t).headD [] = mtInputFromAcc leaf pos path acc t := by
  cases t <;> rfl

private theorem mtInputsListFromAcc_eq_merkleInputs {ι : Type*} {d lam : ℕ}
    (mtEnc : List Bool → ι) (H : ι → BitString lam) (leaf : List Bool) (pos : ℕ)
    {path : List (List Bool)} (hlen : path.length = d) (acc : Fin d → BitString lam)
    (hacc : ∀ t : Fin d, acc t = H (mtEnc (mtInputFromAcc leaf pos path acc t.val))) :
    mtInputsListFromAcc leaf pos path acc d =
      merkleInputs (fun _ b => List.ofFn (H (mtEnc b))) [] leaf pos path := by
  suffices ∀ t ≤ d, mtInputsListFromAcc leaf pos path acc t =
      merkleInputs (fun _ b => List.ofFn (H (mtEnc b))) [] leaf pos (path.take t) by
    simpa only [← hlen, List.take_length] using this d le_rfl
  exact Nat.rec (fun _ => rfl) fun t ih ht => by
    have htp : t < path.length := hlen ▸ ht
    have hprev := ih (Nat.le_of_lt ht)
    have hsnd := List.length_take_of_le (Nat.le_of_lt htp) ▸ snd_foldl_merkleInputsStep
      (H := fun _ b => List.ofFn (H (mtEnc b))) (k := []) leaf pos (path.take t)
    rw [merkleInputs] at hprev ⊢
    rw [List.take_succ_eq_append_getElem htp, List.foldl_concat]
    simp only [merkleInputsStep, hsnd, ← hprev, mtInputsListFromAcc_headD, mtInputsListFromAcc,
      mtInputFromAcc, Nat.lt_of_succ_le ht, ↓reduceDIte, List.getElem?_eq_getElem htp,
      Option.getD_some, hacc ⟨t, ht⟩]

private def merkleExtractFromAcc {d lam : ℕ} (leaf₁ leaf₂ : List Bool) (pos : ℕ)
    (path₁ path₂ : List (List Bool)) (acc₁ acc₂ : Fin d → BitString lam) :
    List Bool × List Bool :=
  (((mtInputsListFromAcc leaf₁ pos path₁ acc₁ d).zip
    (mtInputsListFromAcc leaf₂ pos path₂ acc₂ d)).find? (fun p => p.1 != p.2)).getD ([], [])

private def mtAccLeft {d lam : ℕ} (acc : Fin (2 * d) → BitString lam) : Fin d → BitString lam :=
  fun t => acc ⟨t.val, by omega⟩

private def mtAccRight {d lam : ℕ} (acc : Fin (2 * d) → BitString lam) : Fin d → BitString lam :=
  fun t => acc ⟨d + t.val, by omega⟩

variable {d lam : ℕ} {ι W : Type*} (mtEnc : List Bool → ι) (outPos : ι × BitString lam × W → ℕ)
  (outLeaf₁ outLeaf₂ : ι × BitString lam × W → List Bool)
  (outPath₁ outPath₂ : ι × BitString lam × W → List (List Bool))

private def mtQuerySlot (a : ι × BitString lam × W) (acc : Fin (2 * d) → BitString lam)
    (j : Fin (2 * d)) : ι :=
  if j.val < d then
    mtEnc (mtInputFromAcc (outLeaf₁ a) (outPos a) (outPath₁ a) (mtAccLeft acc) j.val)
  else
    mtEnc (mtInputFromAcc (outLeaf₂ a) (outPos a) (outPath₂ a) (mtAccRight acc) (j.val - d))

private theorem mtQuerySlot_causal (a : ι × BitString lam × W) (j : Fin (2 * d))
    (acc₁ acc₂ : Fin (2 * d) → BitString lam)
    (heq : ∀ i : Fin (2 * d), i.val < j.val → acc₁ i = acc₂ i) :
    mtQuerySlot mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂ a acc₁ j =
      mtQuerySlot mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂ a acc₂ j := by
  have hin (leaf : List Bool) (path : List (List Bool)) : ∀ k (f₁ f₂ : Fin d → BitString lam),
      (∀ t : Fin d, t.val < k → f₁ t = f₂ t) →
      mtInputFromAcc leaf (outPos a) path f₁ k = mtInputFromAcc leaf (outPos a) path f₂ k
    | 0, _, _, _ => rfl
    | t + 1, _, _, hf => dite_congr rfl (fun h => by rw [hf ⟨t, h⟩ (Nat.lt_succ_self t)])
        fun _ => rfl
  exact ite_congr rfl (fun _ => congrArg mtEnc (hin _ _ _ _ _ fun t ht => heq ⟨t.val, by omega⟩ ht))
    (fun _ => congrArg mtEnc (hin _ _ _ _ _ fun t ht =>
      heq ⟨d + t.val, by omega⟩ (Nat.add_lt_of_lt_sub' ht)))

private theorem mtTrueAcc_left_right (H : ι → BitString lam) (a : ι × BitString lam × W) :
    let acc := seqTrueAccAux (mtQuerySlot (d := d) mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂)
      H a (2 * d)
    (∀ t : Fin d, mtAccLeft acc t =
      H (mtEnc (mtInputFromAcc (outLeaf₁ a) (outPos a) (outPath₁ a) (mtAccLeft acc) t.val))) ∧
    (∀ t : Fin d, mtAccRight acc t =
      H (mtEnc (mtInputFromAcc (outLeaf₂ a) (outPos a) (outPath₂ a) (mtAccRight acc) t.val))) := by
  let qf := mtQuerySlot (d := d) mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂
  have hc := mtQuerySlot_causal (d := d) mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂ a
  exact ⟨fun t => by simpa only [qf, mtQuerySlot, mtAccLeft, t.isLt, ↓reduceIte] using
      seqTrueAcc_apply qf H a ⟨t.val, by omega⟩ (hc _),
    fun t => by
      simpa only [qf, mtQuerySlot, mtAccRight, show ¬ (d + t.val < d) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left] using seqTrueAcc_apply qf H a ⟨d + t.val, by omega⟩ (hc _)⟩

end MerkleReconstruction

/-! ### Coherent `2 * d`-query QROM Merkle position-binding reduction -/

section MerkleBinding

private def mtAugColPair {ι W : Type*} {lam d : ℕ} (mtEnc : List Bool → ι)
    (outPos : ι × BitString lam × W → ℕ) (outLeaf₁ outLeaf₂ : ι × BitString lam × W → List Bool)
    (outPath₁ outPath₂ : ι × BitString lam × W → List (List Bool))
    (e : SeqAugReg (2 * d) ι (BitString lam) W) : ι × ι :=
  let a := seqAugOrig e
  let acc := seqAugAcc e
  let p := merkleExtractFromAcc (outLeaf₁ a) (outLeaf₂ a) (outPos a)
    (outPath₁ a) (outPath₂ a) (mtAccLeft acc) (mtAccRight acc)
  (mtEnc p.1, mtEnc p.2)

/-- **QROM Merkle Position-Binding Bound (`runAt` form)**: for any `q`-query quantum algorithm `A`
(`‖A.init‖ ≤ 1`) against a uniform random oracle `H : ι → BitString lam` whose domain embeds the
adversary's leaves and (when `d ≠ 0`) all pairs of `lam`-bit digests via `(mtEnc, toBits)`, the
expected probability that `A.runAt addStep H q` outputs two distinct leaves with valid depth-`d`
`merkleVerify` openings of the same position and root is at most
`6 * ((q + 2 * d) * √(q + 2 * d) + 2)² / 2 ^ lam`. -/
theorem qrom_merkle_binding_bound
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (lam d : ℕ) (A : QuantumOracleAlg ι (BitString lam) W) (hinit : ‖A.init‖ ≤ 1)
    (toBits : ι → List Bool) (mtEnc : List Bool → ι)
    (outRoot : ι × BitString lam × W → List Bool) (outPos : ι × BitString lam × W → ℕ)
    (outLeaf₁ outLeaf₂ : ι × BitString lam × W → List Bool)
    (outPath₁ outPath₂ : ι × BitString lam × W → List (List Bool))
    (hmt_leaf₁ : ∀ a, toBits (mtEnc (outLeaf₁ a)) = outLeaf₁ a)
    (hmt_leaf₂ : ∀ a, toBits (mtEnc (outLeaf₂ a)) = outLeaf₂ a)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = lam → l₂.length = lam →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (q : ℕ) :
    (𝔼 H : ι → BitString lam,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a =>
          merkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] d (outRoot a) (outPos a)
              (outLeaf₁ a) (outPath₁ a) = true ∧
            merkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] d (outRoot a) (outPos a)
              (outLeaf₂ a) (outPath₂ a) = true ∧
            outLeaf₁ a ≠ outLeaf₂ a)) ≤
      6 * (((q + 2 * d : ℕ) : ℝ) * Real.sqrt ((q + 2 * d : ℕ) : ℝ) + 2) ^ 2 / (2 : ℝ) ^ lam := by
  rcases isEmpty_or_nonempty (ι × BitString lam × W) with _ | ⟨⟨x₀, _, w₀⟩⟩
  · simp only [measureProb, Finset.univ_eq_empty, filter_empty, sum_empty, Fintype.expect_const]
    positivity
  · let qf := mtQuerySlot (d := d) mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂
    refine (expect_le_expect fun H _ => ?_).trans (by
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat] using qrom_collision_bound (bitStringQromRange lam)
        (seqQueryAugment x₀ w₀ qf A q) ((norm_seqQueryAugment_init x₀ w₀ qf A q).le.trans hinit)
        (fun e => (mtAugColPair (d := d) mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂ e).1)
        (fun e => (mtAugColPair (d := d) mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂ e).2)
        (q + 2 * d))
    rw [seqQueryAugment_runAt_eq,
      measureProb_pushState (f := fun a => (x₀, 0, (w₀, a, seqTrueAccAux qf H a (2 * d))))
        (fun _ _ h => congrArg seqAugOrig h)]
    refine measureProb_mono _ fun a ha => mem_filter.mpr ⟨mem_univ _, ?_⟩
    obtain ⟨⟨h₁, h₂, hne⟩, ⟨hacc₁, hacc₂⟩⟩ := And.intro (mem_filter.mp ha).2
      (mtTrueAcc_left_right (d := d) mtEnc outPos outLeaf₁ outLeaf₂ outPath₁ outPath₂ H a)
    simpa only [mtAugColPair, seqAugOrig, seqAugAcc, qf, merkleExtractFromAcc,
      extractMerkleCollision,
      mtInputsListFromAcc_eq_merkleInputs mtEnc H _ _ (merkleVerify_eq_true_iff.mp h₁).1 _ hacc₁,
      mtInputsListFromAcc_eq_merkleInputs mtEnc H _ _ (merkleVerify_eq_true_iff.mp h₂).1 _ hacc₂]
      using mtEnc_collision_of_merkleVerify toBits mtEnc H h₁ h₂ hne (hmt_leaf₁ a) (hmt_leaf₂ a)
        hmt_node

/-- **QROM Merkle Position-Binding Bound (`A.run` form)**: for any quantum algorithm `A` with
`‖A.init‖ ≤ 1` and `A.queries ≤ q`, the expected probability that `A.run addStep H` breaks
depth-`d` `merkleVerify` position binding under `fun _ b => List.ofFn (H (mtEnc b))` is at most
`6 * ((q + 2 * d) * √(q + 2 * d) + 2)² / 2 ^ lam`. -/
theorem qrom_merkle_binding_run_bound
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (lam d : ℕ) (A : QuantumOracleAlg ι (BitString lam) W) (hinit : ‖A.init‖ ≤ 1)
    (toBits : ι → List Bool) (mtEnc : List Bool → ι)
    (outRoot : ι × BitString lam × W → List Bool) (outPos : ι × BitString lam × W → ℕ)
    (outLeaf₁ outLeaf₂ : ι × BitString lam × W → List Bool)
    (outPath₁ outPath₂ : ι × BitString lam × W → List (List Bool))
    (hmt_leaf₁ : ∀ a, toBits (mtEnc (outLeaf₁ a)) = outLeaf₁ a)
    (hmt_leaf₂ : ∀ a, toBits (mtEnc (outLeaf₂ a)) = outLeaf₂ a)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = lam → l₂.length = lam →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι → BitString lam,
      measureProb (A.run addStep H)
        (univ.filter fun a =>
          merkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] d (outRoot a) (outPos a)
              (outLeaf₁ a) (outPath₁ a) = true ∧
            merkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] d (outRoot a) (outPos a)
              (outLeaf₂ a) (outPath₂ a) = true ∧
            outLeaf₁ a ≠ outLeaf₂ a)) ≤
      6 * (((q + 2 * d : ℕ) : ℝ) * Real.sqrt ((q + 2 * d : ℕ) : ℝ) + 2) ^ 2 / (2 : ℝ) ^ lam := by
  exact (qrom_merkle_binding_bound lam d A hinit toBits mtEnc outRoot outPos outLeaf₁ outLeaf₂
    outPath₁ outPath₂ hmt_leaf₁ hmt_leaf₂ hmt_node A.queries).trans (by gcongr)

end MerkleBinding

/-! ### Non-degenerate depth-1 finite Merkle binding witness -/

section Witness

private abbrev MtWitnessDom := Bool ⊕ (BitString 10 × BitString 10)

private def mtWitnessToBits : MtWitnessDom → List Bool
  | Sum.inl b => [b]
  | Sum.inr (u, v) => encProd encBits encBits (List.ofFn u, List.ofFn v)

private def mtWitnessEnc (s : List Bool) : MtWitnessDom :=
  if s.length = 1 then Sum.inl (s.headD false)
  else Sum.inr (Cslib.BitString.ofList 10 (undelimit s),
    Cslib.BitString.ofList 10 (dropDelimited s))

private theorem mtWitness_leaf (b : Bool) : mtWitnessToBits (mtWitnessEnc [b]) = [b] := by
  simp only [mtWitnessEnc, List.length_singleton, ↓reduceIte, List.headD_cons, mtWitnessToBits]

private theorem mtWitness_node (l₁ l₂ : List Bool) (hl₁ : l₁.length = 10) (hl₂ : l₂.length = 10) :
    mtWitnessToBits (mtWitnessEnc (encProd encBits encBits (l₁, l₂))) =
      encProd encBits encBits (l₁, l₂) := by
  have hge := length_le_encProd_left encBits encBits (l₁, l₂)
  simp only [encProd_apply, encBits_apply, hl₁] at hge
  simp only [mtWitnessEnc, encProd_apply, encBits_apply,
    show (Cslib.Encoding.delimit l₁ ++ l₂).length ≠ 1 by omega, ↓reduceIte, mtWitnessToBits,
    Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append,
    Cslib.BitString.ofFn_ofList hl₁, Cslib.BitString.ofFn_ofList hl₂]

private theorem mtWitness_verify_zero (leaf : List Bool) :
    merkleVerify (fun _ _ => List.ofFn (0 : BitString 10)) [] 1
      (List.ofFn (0 : BitString 10)) 0 leaf [List.ofFn (0 : BitString 10)] = true :=
  merkleVerify_eq_true_iff.mpr ⟨rfl, by norm_num, fun _ hs => by rw [List.mem_singleton.mp hs], rfl⟩

private noncomputable def mtWitnessAlg : QuantumOracleAlg MtWitnessDom (BitString 10) Unit where
  queries := 2
  init := ket (Sum.inl false, (0 : BitString 10), ())
  unitary := fun _ => LinearIsometry.id

private abbrev mtWitnessWin (H : MtWitnessDom → BitString 10) : Prop :=
  merkleVerify (fun _ b => List.ofFn (H (mtWitnessEnc b))) [] 1
      (List.ofFn (0 : BitString 10)) 0 [false] [List.ofFn (0 : BitString 10)] = true ∧
    merkleVerify (fun _ b => List.ofFn (H (mtWitnessEnc b))) [] 1
      (List.ofFn (0 : BitString 10)) 0 [true] [List.ofFn (0 : BitString 10)] = true ∧
    ([false] : List Bool) ≠ [true]

/-- Concrete depth-`1`, `q = 2`, `lam = 10` non-vacuity witness on
`Bool ⊕ (BitString 10 × BitString 10)` (`0 < LHS ≤ 600 / 1024 < 1`). -/
private example :
    let rhs : ℝ :=
      6 * (((2 + 2 * 1 : ℕ) : ℝ) * Real.sqrt ((2 + 2 * 1 : ℕ) : ℝ) + 2) ^ 2 / (2 : ℝ) ^ 10
    let lhs : ℝ := 𝔼 H : MtWitnessDom → BitString 10,
      measureProb (mtWitnessAlg.run addStep H) (univ.filter fun _ => mtWitnessWin H)
    0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  have hlhs : 0 < (𝔼 H : MtWitnessDom → BitString 10,
      measureProb (mtWitnessAlg.run addStep H) (univ.filter fun _ => mtWitnessWin H)) := by
    let H₀ : MtWitnessDom → BitString 10 := fun _ => 0
    have hrun₀ : mtWitnessAlg.run addStep H₀ = ket (Sum.inl false, (0 : BitString 10), ()) := by
      simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, mtWitnessAlg, H₀,
        LinearIsometry.id_apply, valueOracle_addStep_ket, add_zero]
    have hterm₀ : measureProb (mtWitnessAlg.run addStep H₀)
        (univ.filter fun _ => mtWitnessWin H₀) = 1 := by
      rw [hrun₀, measureProb_ket]
      exact ite_eq_left (mem_filter.mpr ⟨mem_univ _,
        mtWitness_verify_zero [false], mtWitness_verify_zero [true], by decide⟩)
    rw [Fintype.expect_eq_sum_div_card]
    refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
    have hle := Finset.single_le_sum (f := fun H : MtWitnessDom → BitString 10 =>
        measureProb (mtWitnessAlg.run addStep H) (univ.filter fun _ => mtWitnessWin H))
      (fun _ _ => measureProb_nonneg _ _) (mem_univ H₀)
    linarith [hterm₀]
  have hle := qrom_merkle_binding_run_bound 10 1 mtWitnessAlg (norm_ket _).le
    mtWitnessToBits mtWitnessEnc (fun _ => List.ofFn (0 : BitString 10)) (fun _ => 0)
    (fun _ => [false]) (fun _ => [true])
    (fun _ => [List.ofFn (0 : BitString 10)]) (fun _ => [List.ofFn (0 : BitString 10)])
    (fun _ => mtWitness_leaf false) (fun _ => mtWitness_leaf true) (fun _ => mtWitness_node)
    2 le_rfl
  have hlt : 6 * (((2 + 2 * 1 : ℕ) : ℝ) * Real.sqrt ((2 + 2 * 1 : ℕ) : ℝ) + 2) ^ 2 /
      (2 : ℝ) ^ 10 < 1 := by
    rw [show ((2 + 2 * 1 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  exact ⟨hlhs, hle, hlt⟩

end Witness

end Cslib.Crypto.QROM
