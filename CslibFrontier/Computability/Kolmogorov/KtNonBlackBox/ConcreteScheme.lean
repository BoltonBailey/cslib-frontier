/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Reconstruction
import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein
import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete `(n * q, n, 1, q ^ 2)` Reed–Solomon designs and compressing `PolyTimeNWScheme`

This module constructs concrete polynomial-time combinatorial designs and combines them with the
concatenated Reed–Solomon ∘ Hadamard list-decoding code
(`Cslib.Kolmogorov.KtNonBlackBox.rsHadamardListCode`) and `Cslib.bertrandPrime` to instantiate a
genuinely compressing `PolyTimeNWScheme`:

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.concreteDesign`:
  concrete `(n * q, n, 1, q ^ 2)` Reed–Solomon combinatorial design for prime `q ≥ n`.
* `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme`: concrete compressing `PolyTimeNWScheme`
  pairing `concreteDesign` (with `q = Cslib.bertrandPrime (r + 2000)`) and
  `rsHadamardListCode` over `Cslib.TrinomialField`.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.concreteDesign_restrict_getD`,
  `Cslib.Kolmogorov.KtNonBlackBox.overlapCoords_concreteDesign_eq`,
  `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_allOverlapCoords_concreteDesign`:
  block restriction and polynomial-time overlap-coordinate extraction for
  `concreteDesign`.
* `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme_m_bounds`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme_a`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme_n_le`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme_ℓ_le`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme_L_le`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme_msgLen_ge`,
  `Cslib.Kolmogorov.KtNonBlackBox.sudanHadamardNWScheme_msgLen_le`,
  `Cslib.Kolmogorov.KtNonBlackBox.listDecodes_sudanHadamardNWScheme`:
  explicit parameter bounds and list-decoding guarantee for `sudanHadamardNWScheme`.
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.BitString Cslib.Crypto.PRG.NisanWigderson Finset
open _root_.Turing.MultiTapeTM ComputableInPolyTime

/-! ### Concrete `(n * q, n, 1, q ^ 2)` Reed–Solomon design -/

/-- Block coordinate map for `rsDesign q n 2` mapped into `Fin (n * q)` via `finProdFinEquiv`. -/
private def rsPoint (n : ℕ) {q : ℕ} (hq : 0 < q) (c₀ c₁ : ℕ) (x : Fin n) : Fin (n * q) :=
  finProdFinEquiv (x, ⟨(c₀ + c₁ * x.val) % q, Nat.mod_lt _ hq⟩)

private theorem rsPoint_injective (n : ℕ) {q : ℕ} (hq : 0 < q) (c₀ c₁ : ℕ) :
    Function.Injective (rsPoint n hq c₀ c₁) := by
  intro x y h
  exact (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1

private theorem concreteDesign_card_inter_le {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    {i j : Fin (q ^ 2)} (hij : i ≠ j) :
    #((let c := finProdFinEquiv.symm (Fin.cast (sq q) i);
        Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val,
          rsPoint_injective n hq.pos c.1.val c.2.val⟩) ∩
      (let c := finProdFinEquiv.symm (Fin.cast (sq q) j);
        Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val,
          rsPoint_injective n hq.pos c.1.val c.2.val⟩)) ≤ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let ci := finProdFinEquiv.symm (Fin.cast (sq q) i)
  let cj := finProdFinEquiv.symm (Fin.cast (sq q) j)
  have hcij : ci ≠ cj := by
    intro h
    apply hij
    have := congrArg finProdFinEquiv h
    simp only [ci, cj, Equiv.apply_symm_apply] at this
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let eCoeff : Fin q × Fin q ≃ (Fin 2 → ZMod q) :=
    { toFun := fun p t => if t = 0 then (p.1.val : ZMod q) else (p.2.val : ZMod q)
      invFun := fun f =>
        (⟨(f 0).val, ZMod.val_lt _⟩, ⟨(f 1).val, ZMod.val_lt _⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt]
      right_inv := fun f => by
        ext t
        fin_cases t <;> simp }
  have heq_block (c : Fin q × Fin q) :
      (Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val,
          rsPoint_injective n hq.pos c.1.val c.2.val⟩) =
        (rsDesign q n 2 (eCoeff c)).map
          ⟨fun p : Fin n × ZMod q =>
            finProdFinEquiv (p.1, ⟨p.2.val, ZMod.val_lt p.2⟩),
            fun p₁ p₂ h => by
              have hp := Prod.ext_iff.mp (finProdFinEquiv.injective h)
              refine Prod.ext hp.1 ?_
              have hval : p₁.2.val = p₂.2.val := congrArg Fin.val hp.2
              exact ZMod.val_injective q hval⟩ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, rsDesign]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x, (eCoeff c) 0 + (eCoeff c) 1 * ((x : ℕ) : ZMod q)), ⟨x, ?_⟩, ?_⟩
      · simp [Fin.sum_univ_two]
      · ext
        simp only [rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, eCoeff,
          Fin.isValue, ↓reduceIte, one_ne_zero]
        have hmod : ((c.1.val : ZMod q) + (c.2.val : ZMod q) * (x.val : ZMod q)).val =
            (c.1.val + c.2.val * x.val) % q := by
          rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
        simp [hmod]
    · rintro ⟨p, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      simp only [rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, eCoeff, Fin.isValue, ↓reduceIte,
        one_ne_zero, Fin.sum_univ_two]
      have hmod : ((c.1.val : ZMod q) + (c.2.val : ZMod q) * (x.val : ZMod q)).val =
          (c.1.val + c.2.val * x.val) % q := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
      simp [hmod]
  dsimp only
  rw [heq_block ci, heq_block cj, ← Finset.map_inter, Finset.card_map]
  exact (isDesign_rsDesign (q := q) (m := n) (k := 2) hnq).2 _ _
    (eCoeff.injective.ne hcij)

/-- Concrete `(n * q, n, 1, q ^ 2)`-design from degree-`< 2` polynomials over `ZMod q`. -/
def concreteDesign (n q : ℕ) (hq : q.Prime) (hnq : n ≤ q) :
    Design (n * q) n 1 (q ^ 2) where
  block i :=
    let c := finProdFinEquiv.symm (Fin.cast (sq q) i)
    Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val,
      fun _ _ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1⟩
  card_block i := by simp
  card_inter_le hij := concreteDesign_card_inter_le hq hnq hij

private theorem rsPoint_strictMono (n : ℕ) {q : ℕ} (hq : 0 < q) (c₀ c₁ : ℕ) :
    StrictMono (rsPoint n hq c₀ c₁) := by
  intro x y hxy
  rw [Fin.lt_def] at hxy ⊢
  simp only [rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  have hx := Nat.mod_lt (c₀ + c₁ * x.val) hq
  have hy := Nat.mod_lt (c₀ + c₁ * y.val) hq
  have hmul : q * x.val + q ≤ q * y.val := by
    calc q * x.val + q = q * (x.val + 1) := by ring
      _ ≤ q * y.val := Nat.mul_le_mul_left q hxy
  omega

private theorem orderEmbOfFin_concreteDesign_block {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    (i : Fin (q ^ 2)) (x : Fin n) :
    ((concreteDesign n q hq hnq).block i).orderEmbOfFin
        ((concreteDesign n q hq hnq).card_block i) x =
      rsPoint n hq.pos
        (finProdFinEquiv.symm (Fin.cast (sq q) i)).1.val
        (finProdFinEquiv.symm (Fin.cast (sq q) i)).2.val x := by
  set c := finProdFinEquiv.symm (Fin.cast (sq q) i)
  let emb : Fin n ↪o Fin (n * q) :=
    OrderEmbedding.ofStrictMono (rsPoint n hq.pos c.1.val c.2.val)
      (rsPoint_strictMono n hq.pos _ _)
  have hmem : ∀ y : Fin n, emb y ∈ (concreteDesign n q hq hnq).block i := fun y => by
    simp [emb, concreteDesign, c]
  have horder : emb = ((concreteDesign n q hq hnq).block i).orderEmbOfFin
      ((concreteDesign n q hq hnq).card_block i) :=
    Finset.orderEmbOfFin_unique' ((concreteDesign n q hq hnq).card_block i) hmem
  exact (congrArg (fun f => f x) horder).symm

private theorem finProdFinEquiv_symm_cast_sq {q : ℕ} (i : Fin (q ^ 2)) :
    (finProdFinEquiv.symm (Fin.cast (sq q) i)).1.val = i.val / q ∧
    (finProdFinEquiv.symm (Fin.cast (sq q) i)).2.val = i.val % q :=
  ⟨rfl, rfl⟩

/-- Exact list characterization of `Design.restrict` on `BitString.ofList (n * q) zBits`. -/
theorem concreteDesign_restrict_getD {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    (zBits : List Bool) (i : Fin (q ^ 2)) (j : Fin n) :
    (concreteDesign n q hq hnq).restrict i (BitString.ofList (n * q) zBits) j =
      zBits.getD (j.val * q + (i.val / q + (i.val % q) * j.val) % q) false := by
  simp only [Design.restrict, Function.comp_apply, orderEmbOfFin_concreteDesign_block]
  rw [(finProdFinEquiv_symm_cast_sq i).1, (finProdFinEquiv_symm_cast_sq i).2]
  simp only [BitString.ofList, rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk,
    List.getD_eq_getElem?_getD, Nat.add_comm, Nat.mul_comm]

/-- Exact characterization of `overlapCoords (concreteDesign n q hq hnq) i j` as a filtered range
of `x < n` where the two linear polynomials agree modulo `q`. -/
theorem overlapCoords_concreteDesign_eq {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    (i : Fin (q ^ 2)) (j : Fin i) :
    overlapCoords (concreteDesign n q hq hnq) i j =
      (List.range n).filter fun x =>
        let ci := finProdFinEquiv.symm (Fin.cast (sq q) i)
        let cj := finProdFinEquiv.symm (Fin.cast (sq q) (Fin.castLE i.isLt.le j))
        decide ((ci.1.val + ci.2.val * x) % q = (cj.1.val + cj.2.val * x) % q) := by
  let ci := finProdFinEquiv.symm (Fin.cast (sq q) i)
  let cj := finProdFinEquiv.symm (Fin.cast (sq q) (Fin.castLE i.isLt.le j))
  let S := (concreteDesign n q hq hnq).overlap i (Fin.castLE i.isLt.le j)
  have hS : ∀ x : Fin n, x ∈ S ↔
      (ci.1.val + ci.2.val * x.val) % q = (cj.1.val + cj.2.val * x.val) % q := by
    intro x
    simp only [S, Design.overlap, Finset.mem_filter, Finset.mem_univ, true_and,
      orderEmbOfFin_concreteDesign_block]
    change rsPoint n hq.pos ci.1.val ci.2.val x ∈ (concreteDesign n q hq hnq).block _ ↔ _
    simp only [concreteDesign, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy⟩
      have hxy := Prod.ext_iff.mp (finProdFinEquiv.injective hy)
      have hx : y = x := hxy.1
      subst hx
      exact (congrArg Fin.val hxy.2).symm
    · intro h
      exact ⟨x, congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext h.symm))⟩
  have hL_nodup : (overlapCoords (concreteDesign n q hq hnq) i j).Nodup := by
    rw [overlapCoords, List.nodup_ofFn]
    intro r₁ r₂ h
    exact (S.orderEmbOfFin rfl).injective (Fin.ext h)
  have hR_nodup : ((List.range n).filter fun x =>
      decide ((ci.1.val + ci.2.val * x) % q = (cj.1.val + cj.2.val * x) % q)).Nodup :=
    List.nodup_range.filter _
  have hL_sorted : (overlapCoords (concreteDesign n q hq hnq) i j).Pairwise (· < ·) := by
    rw [overlapCoords, List.pairwise_ofFn]
    intro r₁ r₂ h
    exact (S.orderEmbOfFin rfl).strictMono h
  have hR_sorted : ((List.range n).filter fun x =>
      decide ((ci.1.val + ci.2.val * x) % q = (cj.1.val + cj.2.val * x) % q)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  refine List.Perm.eq_of_pairwise
    (fun _ _ _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    hL_sorted hR_sorted ?_
  refine (List.perm_ext_iff_of_nodup hL_nodup hR_nodup).mpr fun x => ?_
  simp only [overlapCoords, List.mem_ofFn, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, rfl⟩
    have hxmem : (S.orderEmbOfFin rfl r) ∈ S := Finset.orderEmbOfFin_mem S rfl r
    exact ⟨(S.orderEmbOfFin rfl r).isLt, (hS _).mp hxmem⟩
  · rintro ⟨hxlt, hmod⟩
    have hxmem : (⟨x, hxlt⟩ : Fin n) ∈ S := (hS ⟨x, hxlt⟩).mpr hmod
    obtain ⟨r, hr⟩ : (⟨x, hxlt⟩ : Fin n) ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hxmem
    exact ⟨r, congrArg Fin.val hr⟩

/-- Any polynomial-time unary `(n, q)` family with `q r` prime and `n r ≤ q r` yields
polynomial-time overlap-coordinate computation for `concreteDesign (n r) (q r)`. -/
theorem computableInPolyTime_allOverlapCoords_concreteDesign {n q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hq_prime : ∀ r, (q r).Prime)
    (hnq : ∀ r, n r ≤ q r) :
    ComputableInPolyTime
      (fun rp : ℕ × ℕ =>
        if h : rp.2 < q rp.1 ^ 2 then
          allOverlapCoords (concreteDesign (n rp.1) (q rp.1) (hq_prime rp.1) (hnq rp.1))
            ⟨rp.2, h⟩
        else [])
      (encProd encUnary encUnary) encOverlapCoords := by
  have hfull : ComputableInPolyTime
      (fun rp : ℕ × ℕ =>
        if decide (rp.2 < q rp.1 ^ 2) then
          (List.range rp.2).map fun j =>
            (List.range (n rp.1)).filter fun x =>
              decide (((rp.2 / q rp.1) + (rp.2 % q rp.1) * x) % q rp.1 =
                ((j / q rp.1) + (j % q rp.1) * x) % q rp.1)
        else [])
      (encProd encUnary encUnary) encOverlapCoords := by
    polytime
  refine hfull.of_enc_eq fun ⟨r, p⟩ => ?_
  by_cases hlt : p < q r ^ 2
  · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte]
    refine congrArg encOverlapCoords
      (List.ext_getElem (by simp [allOverlapCoords]) fun j hj _ => ?_)
    have hj_lt : j < p := by simpa [allOverlapCoords] using hj
    simp only [allOverlapCoords, List.getElem_map, List.getElem_finRange, List.getElem_range]
    change overlapCoords (concreteDesign (n r) (q r) (hq_prime r) (hnq r))
        ⟨p, hlt⟩ ⟨j, hj_lt⟩ = _
    rw [overlapCoords_concreteDesign_eq (hq_prime r) (hnq r) ⟨p, hlt⟩ ⟨j, hj_lt⟩]
    refine List.filter_congr fun x _ => ?_
    simp only [(finProdFinEquiv_symm_cast_sq _).1, (finProdFinEquiv_symm_cast_sq _).2,
      Fin.val_castLE]
  · simp [hlt]

/-! ### Concrete compressing Sudan + Roth–Ruckenstein `PolyTimeNWScheme` -/

private def schemeQ (r : ℕ) : ℕ := Cslib.bertrandPrime (r + 2000)
private def schemeM (r : ℕ) : ℕ := schemeQ r ^ 2
private def schemeDecM (r : ℕ) : ℕ := 4 * schemeM r
private def schemeKrs (r : ℕ) : ℕ := 3 * schemeM r
private def schemeL (r : ℕ) : ℕ := 4 * schemeDecM r ^ 3
private def schemeTargetQ (r : ℕ) : ℕ := 16 * schemeKrs r * schemeDecM r ^ 4

private def triStep (b : ℕ) (p : ℕ × ℕ) (_ : ℕ) : ℕ × ℕ :=
  if 2 * p.2 < b then (p.1 + 1, 3 * p.2) else p

private def findTrinomialPair (b : ℕ) : ℕ × ℕ :=
  (List.range (b + 1)).foldl (triStep b) (0, 1)

private def schemeT (r : ℕ) : ℕ := (findTrinomialPair (Nat.clog 2 (schemeTargetQ r))).1
private def schemeRtr (r : ℕ) : ℕ := (findTrinomialPair (Nat.clog 2 (schemeTargetQ r))).2
private def schemeW (r : ℕ) : ℕ := 2 * 3 ^ schemeT r
private def schemeN (r : ℕ) : ℕ := 2 * (2 * 3 ^ schemeT r)
private def schemeMsgLen (r : ℕ) : ℕ := schemeKrs r * (2 * 3 ^ schemeT r)
private def schemeEll (r : ℕ) : ℕ := schemeN r * schemeQ r

private theorem schemeQ_spec (r : ℕ) :
    (schemeQ r).Prime ∧ r + 2000 < schemeQ r ∧ schemeQ r ≤ 2 * (r + 2000) :=
  Cslib.bertrandPrime_spec (by omega)

private theorem schemeM_bounds (r : ℕ) :
    (r + 2000) ^ 2 ≤ schemeM r ∧ schemeM r ≤ 4 * (r + 2000) ^ 2 := by
  obtain ⟨_, hlt, hle⟩ := schemeQ_spec r
  refine ⟨Nat.pow_le_pow_left hlt.le 2, ?_⟩
  calc schemeM r = schemeQ r ^ 2 := rfl
    _ ≤ (2 * (r + 2000)) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 4 * (r + 2000) ^ 2 := by ring

private theorem le_two_mul_three_pow (b : ℕ) : b ≤ 2 * 3 ^ b := by
  induction b with
  | zero => decide
  | succ b ih =>
    have h1 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    rw [pow_succ]; omega

private theorem triStep_inv (b i : ℕ) :
    let p := (List.range i).foldl (triStep b) (0, 1)
    p.2 = 3 ^ p.1 ∧ (p.1 = 0 ∨ 2 * 3 ^ (p.1 - 1) < b) ∧ (2 * p.2 < b → p.1 = i) := by
  induction i with
  | zero => exact ⟨rfl, Or.inl rfl, fun _ => rfl⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set p := (List.range i).foldl (triStep b) (0, 1)
    obtain ⟨hp2, hprev, hlt⟩ := ih
    unfold triStep
    split_ifs with h
    · refine ⟨by rw [hp2, pow_succ'], Or.inr (by simpa [hp2] using h), fun _ => by omega⟩
    · refine ⟨hp2, hprev, fun h' => absurd h' h⟩

private theorem schemeRtr_eq (r : ℕ) : schemeRtr r = 3 ^ schemeT r :=
  (triStep_inv (Nat.clog 2 (schemeTargetQ r)) (Nat.clog 2 (schemeTargetQ r) + 1)).1

private theorem schemeTargetQ_eq (r : ℕ) : schemeTargetQ r = 12288 * schemeM r ^ 5 := by
  dsimp only [schemeTargetQ, schemeKrs, schemeDecM]; ring

private theorem schemeTargetQ_ge (r : ℕ) : 2 ^ 100 ≤ schemeTargetQ r := by
  have hm : 2000 ^ 2 ≤ schemeM r := (Nat.pow_le_pow_left (by omega : 2000 ≤ r + 2000) 2).trans
    (schemeM_bounds r).1
  rw [schemeTargetQ_eq]
  have h1 : (2000 ^ 2 : ℕ) ^ 5 ≤ schemeM r ^ 5 := Nat.pow_le_pow_left hm 5
  omega

private theorem clog_schemeTargetQ_ge (r : ℕ) : 100 ≤ Nat.clog 2 (schemeTargetQ r) := by
  have h := Nat.clog_mono_right 2 (schemeTargetQ_ge r)
  rwa [Nat.clog_pow 2 100 Nat.one_lt_two] at h

private theorem clog_schemeTargetQ_le_schemeW (r : ℕ) :
    Nat.clog 2 (schemeTargetQ r) ≤ schemeW r := by
  set b := Nat.clog 2 (schemeTargetQ r)
  obtain ⟨hp2, _, hlt⟩ := triStep_inv b (b + 1)
  have hw : schemeW r = 2 * (findTrinomialPair b).2 := by
    rw [schemeW, ← schemeRtr_eq, schemeRtr]
  rw [hw]
  by_contra hlt'
  have h1 : (findTrinomialPair b).1 = b + 1 := hlt (Nat.lt_of_not_ge hlt')
  have h2 : b ≤ 2 * (findTrinomialPair b).2 := by
    dsimp only [findTrinomialPair] at hp2 h1 ⊢
    rw [hp2, h1]
    exact (le_two_mul_three_pow b).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ b)))
  omega

private theorem schemeT_ge_one (r : ℕ) : 1 ≤ schemeT r := by
  have h1 := clog_schemeTargetQ_ge r
  have h2 := clog_schemeTargetQ_le_schemeW r
  have h3 : schemeW r = 2 * 3 ^ schemeT r := rfl
  by_contra h0
  have ht0 : schemeT r = 0 := by omega
  rw [ht0] at h3
  omega

private theorem schemeW_lt_three_mul_clog (r : ℕ) :
    schemeW r < 3 * Nat.clog 2 (schemeTargetQ r) := by
  set b := Nat.clog 2 (schemeTargetQ r)
  obtain ⟨_, hprev, _⟩ := triStep_inv b (b + 1)
  have ht : 1 ≤ schemeT r := schemeT_ge_one r
  rcases hprev with h0 | hlt
  · exact absurd h0 (by change schemeT r ≠ 0; omega)
  · have hlt' : 2 * 3 ^ (schemeT r - 1) < b := hlt
    have hpow : 3 ^ schemeT r = 3 * 3 ^ (schemeT r - 1) := by
      conv_lhs => rw [show schemeT r = (schemeT r - 1) + 1 by omega, pow_succ']
    have hw : schemeW r = 2 * 3 ^ schemeT r := rfl
    rw [hw, hpow]
    omega

private theorem schemeTargetQ_le_two_pow_schemeW (r : ℕ) :
    schemeTargetQ r ≤ 2 ^ schemeW r :=
  (Nat.le_pow_clog Nat.one_lt_two _).trans
    (Nat.pow_le_pow_right two_pos (clog_schemeTargetQ_le_schemeW r))

private theorem two_pow_schemeW_lt_targetQ_cube (r : ℕ) :
    2 ^ schemeW r < schemeTargetQ r ^ 3 := by
  set b := Nat.clog 2 (schemeTargetQ r)
  obtain ⟨_, hprev, _⟩ := triStep_inv b (b + 1)
  have ht : 1 ≤ schemeT r := schemeT_ge_one r
  rcases hprev with h0 | hlt
  · exact absurd h0 (by change schemeT r ≠ 0; omega)
  · have hlt' : 2 * 3 ^ (schemeT r - 1) < b := hlt
    have h1 : 2 ^ (2 * 3 ^ (schemeT r - 1)) < schemeTargetQ r := by
      have hpred : 2 * 3 ^ (schemeT r - 1) ≤ Nat.clog 2 (schemeTargetQ r) - 1 := by omega
      have hb_pos : 1 < schemeTargetQ r :=
        lt_of_lt_of_le (by decide : 1 < 2 ^ 100) (schemeTargetQ_ge r)
      have hclog : 2 ^ (Nat.clog 2 (schemeTargetQ r) - 1) < schemeTargetQ r := by
        simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 hb_pos
      exact (Nat.pow_le_pow_right two_pos hpred).trans_lt hclog
    have hw : schemeW r = 3 * (2 * 3 ^ (schemeT r - 1)) := by
      rw [schemeW]
      conv_lhs => rw [show schemeT r = (schemeT r - 1) + 1 by omega, pow_succ']
      ring
    rw [hw, mul_comm 3, pow_mul]
    exact Nat.pow_lt_pow_left h1 (by decide)

private theorem two_pow_schemeN_lt_targetQ_pow_six (r : ℕ) :
    2 ^ schemeN r < schemeTargetQ r ^ 6 := by
  have h := two_pow_schemeW_lt_targetQ_cube r
  have hn : 2 ^ schemeN r = (2 ^ schemeW r) ^ 2 := by
    rw [schemeN, ← schemeW, mul_comm 2, pow_mul]
  rw [hn, show (6 : ℕ) = 3 * 2 by decide, pow_mul]
  exact Nat.pow_lt_pow_left h (by decide)

private theorem clog_schemeTargetQ_le (r : ℕ) :
    Nat.clog 2 (schemeTargetQ r) ≤ 24 + 10 * Nat.clog 2 (r + 2000) := by
  have hm := (schemeM_bounds r).2
  have hq : schemeTargetQ r ≤ 2 ^ 24 * (r + 2000) ^ 10 := by
    rw [schemeTargetQ_eq]
    calc 12288 * schemeM r ^ 5
        ≤ 12288 * (4 * (r + 2000) ^ 2) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 5)
      _ = 12288 * 1024 * (r + 2000) ^ 10 := by ring
      _ ≤ 2 ^ 24 * (r + 2000) ^ 10 := Nat.mul_le_mul_right _ (by decide)
  have hle : schemeTargetQ r ≤ 2 ^ (24 + 10 * Nat.clog 2 (r + 2000)) := by
    refine hq.trans ?_
    rw [pow_add, mul_comm 10, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) 10)
  exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hle

private theorem schemeN_le_linear_clog (r : ℕ) :
    schemeN r ≤ 144 + 60 * Nat.clog 2 (r + 2000) := by
  have h1 := schemeW_lt_three_mul_clog r
  have h2 := clog_schemeTargetQ_le r
  rw [schemeN, ← schemeW]
  omega

private theorem sixty_clog_add_lt_two_pow_pred (k : ℕ) (hk : 11 ≤ k) :
    144 + 60 * k < 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    simp only [Nat.add_sub_cancel]
    omega

private theorem schemeN_le_schemeQ (r : ℕ) : schemeN r ≤ schemeQ r := by
  have hk : 11 ≤ Nat.clog 2 (r + 2000) := by
    have h2 : 10 < Nat.clog 2 (r + 2000) :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    omega
  have hlt1 : 144 + 60 * Nat.clog 2 (r + 2000) < 2 ^ (Nat.clog 2 (r + 2000) - 1) :=
    sixty_clog_add_lt_two_pow_pred _ hk
  have hlt2 : 2 ^ (Nat.clog 2 (r + 2000) - 1) < r + 2000 := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < r + 2000)
  have hlt3 : r + 2000 < schemeQ r := (schemeQ_spec r).2.1
  have hle : schemeN r ≤ 144 + 60 * Nat.clog 2 (r + 2000) := schemeN_le_linear_clog r
  omega

@[fun_prop]
private theorem computableInPolyTime_schemeQ :
    ComputableInPolyTime schemeQ encUnary encUnary :=
  unary_bertrandPrime (by polytime)

@[fun_prop]
private theorem computableInPolyTime_schemeM :
    ComputableInPolyTime schemeM encUnary encUnary := by
  polytime [schemeM]

@[fun_prop]
private theorem computableInPolyTime_schemeDecM :
    ComputableInPolyTime schemeDecM encUnary encUnary := by
  polytime [schemeDecM]

@[fun_prop]
private theorem computableInPolyTime_schemeKrs :
    ComputableInPolyTime schemeKrs encUnary encUnary := by
  polytime [schemeKrs]

@[fun_prop]
private theorem computableInPolyTime_schemeL :
    ComputableInPolyTime schemeL encUnary encUnary := by
  polytime [schemeL]

@[fun_prop]
private theorem computableInPolyTime_schemeTargetQ :
    ComputableInPolyTime schemeTargetQ encUnary encUnary := by
  polytime [schemeTargetQ]

private theorem computableInPolyTime_findTrinomialPair :
    ComputableInPolyTime findTrinomialPair encUnary (encProd encUnary encUnary) := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ => triStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encProd encUnary encUnary)) encUnary)
      (encProd encUnary encUnary) := by
    polytime [triStep]
  have hfold := (foldlWith_spec (encIn := encUnary) (encA := encUnary)
    (encB := encProd encUnary encUnary) (encL := encList encUnary) (encP := encUnary)
    (par := fun b => b) (list := fun b => List.range (b + 1)) (init := fun _ => (0, 1))
    (step := triStep)
    (by polytime) (by polytime) (by polytime) hstep
    (fun b l st => st.1 ≤ l.length ∧ st.2 ≤ 3 * (b + 1))
    (fun _ => by simp; omega)
    (fun b l st _ _ hst => by
      unfold triStep
      split_ifs with h
      · exact ⟨by simp; omega, by omega⟩
      · exact ⟨by simp; omega, hst.2⟩)
    (size := fun b => 2 * (b + 1) + 3 * (b + 1) + 1)
    (by growth_poly)
    (fun b l st hpref hinv => by
      have hlen : l.length ≤ b + 1 := by simpa using hpref.length_le
      enc_len)).1
  exact hfold.of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_schemeRtr :
    ComputableInPolyTime schemeRtr encUnary encUnary := by
  have hF := computableInPolyTime_findTrinomialPair
  polytime [schemeRtr]

@[fun_prop]
private theorem computableInPolyTime_schemeW :
    ComputableInPolyTime schemeW encUnary encUnary := by
  have h : ComputableInPolyTime (fun r => 2 * schemeRtr r) encUnary encUnary := by polytime
  exact h.of_enc_eq fun r => by simp only [encUnary_apply, schemeW, schemeRtr_eq]

@[fun_prop]
private theorem computableInPolyTime_schemeN :
    ComputableInPolyTime schemeN encUnary encUnary := by
  have h : ComputableInPolyTime (fun r => 2 * schemeW r) encUnary encUnary := by polytime
  exact h.of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_schemeMsgLen :
    ComputableInPolyTime schemeMsgLen encUnary encUnary := by
  have h : ComputableInPolyTime (fun r => schemeKrs r * schemeW r) encUnary encUnary := by polytime
  exact h.of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_schemeEll :
    ComputableInPolyTime schemeEll encUnary encUnary := by
  polytime [schemeEll]

private theorem computableInPolyTime_two_pow_schemeW :
    ComputableInPolyTime (fun r => 2 ^ schemeW r) encUnary encUnary := by
  refine binary_to_unary_bounded (binary_two_pow.comp computableInPolyTime_schemeW)
    (by polytime : ComputableInPolyTime (fun r => schemeTargetQ r ^ 3) encUnary encUnary)
    (fun r => (two_pow_schemeW_lt_targetQ_cube r).le)

private theorem computableInPolyTime_two_pow_schemeN :
    ComputableInPolyTime (fun r => 2 ^ schemeN r) encUnary encUnary := by
  refine binary_to_unary_bounded (binary_two_pow.comp computableInPolyTime_schemeN)
    (by polytime : ComputableInPolyTime (fun r => schemeTargetQ r ^ 6) encUnary encUnary)
    (fun r => (two_pow_schemeN_lt_targetQ_pow_six r).le)

private def zRowWord (r : ℕ) (zBits : List Bool) (i : ℕ) : List Bool :=
  let q := schemeQ r
  (List.range (schemeN r)).map fun j =>
    zBits.getD (j * q + (i / q + (i % q) * j) % q) false

private theorem generator_concreteDesign_rsHadamard_apply (t k_rs M q : ℕ) (hq : q.Prime)
    (hn : 2 * (2 * 3 ^ t) ≤ q) (xBits zBits : List Bool) (i : Fin (q ^ 2)) :
    generator (concreteDesign (2 * (2 * 3 ^ t)) q hq hn)
        ((rsHadamardListCode t k_rs M).encode (BitString.ofList (k_rs * (2 * 3 ^ t)) xBits))
        (BitString.ofList (2 * (2 * 3 ^ t) * q) zBits) i =
      rsHadamardEncodeWord (3 ^ t) k_rs xBits
        ((List.range (2 * (2 * 3 ^ t))).map fun j =>
          zBits.getD (j * q + (i.val / q + (i.val % q) * j) % q) false) := by
  rw [generator_apply]
  have hres :
      (concreteDesign (2 * (2 * 3 ^ t)) q hq hn).restrict i
        (BitString.ofList (2 * (2 * 3 ^ t) * q) zBits) =
      BitString.ofList (2 * (2 * 3 ^ t))
        ((List.range (2 * (2 * 3 ^ t))).map fun j =>
          zBits.getD (j * q + (i.val / q + (i.val % q) * j) % q) false) := by
    ext x
    rw [concreteDesign_restrict_getD]
    simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range x.isLt, Option.map_some, Option.getD_some]
  rw [hres]
  exact rsHadamardEncode_eq_rsHadamardEncodeWord t k_rs xBits _

private theorem computableInPolyTime_zRowWord :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => zRowWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encUnary) encBits := by
  let encP := encProd (encProd encUnary encBits) encUnary
  have hbody : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × ℕ) × ℕ =>
        x.1.1.2.getD (x.2 * schemeQ x.1.1.1 +
          (x.1.2 / schemeQ x.1.1.1 + x.1.2 % schemeQ x.1.1.1 * x.2) % schemeQ x.1.1.1) false)
      (encProd encP encUnary) encBool :=
    bitsGetDWithInput (by polytime) (by polytime) false
  exact (mapToBitsWithInput (by polytime) hbody).of_enc_eq fun _ => rfl

private theorem sudanHadamard_polyTime_decode :
    ComputableInPolyTime
      (fun rtk : ℕ × List Bool × ℕ =>
        let r := rtk.1
        let table := rtk.2.1
        let k := rtk.2.2
        let f : (Fin (schemeN r) → Bool) → Bool := fun x =>
          table.getD (BitString.equivFin (schemeN r) x).val false
        if hk : k < schemeL r then
          List.ofFn ((rsHadamardListCode (schemeT r) (schemeKrs r) (schemeDecM r)).decode f ⟨k, hk⟩)
        else [])
      (encProd encUnary (encProd encBits encUnary)) encBits := by
  let encIn := encProd encUnary (encProd encBits encUnary)
  have h2W : ComputableInPolyTime (fun rtk : ℕ × List Bool × ℕ => 2 ^ schemeW rtk.1)
      encIn encUnary := computableInPolyTime_two_pow_schemeW.comp (by polytime)
  have h2N : ComputableInPolyTime (fun rtk : ℕ × List Bool × ℕ => 2 ^ schemeN rtk.1)
      encIn encUnary := computableInPolyTime_two_pow_schemeN.comp (by polytime)
  have htbl : ComputableInPolyTime
      (fun rtk : ℕ × List Bool × ℕ =>
        (rtk.2.1 ++ List.replicate (2 ^ schemeN rtk.1) false).take (2 ^ schemeN rtk.1))
      encIn encBits :=
    bitsTakeWithInput (bitsAppend (by polytime) ((bitsReplicate false).comp' h2N)) h2N
  let fDec : ℕ × List Bool × ℕ → List Bool := fun rtk =>
    rsHadamardDecodeWord (schemeRtr rtk.1) (2 ^ schemeW rtk.1) (schemeKrs rtk.1)
      (schemeDecM rtk.1)
      ((rtk.2.1 ++ List.replicate (2 ^ schemeN rtk.1) false).take (2 ^ schemeN rtk.1))
      rtk.2.2
  have hdec : ComputableInPolyTime fDec encIn encBits :=
    computableInPolyTime_rsHadamardDecodeWord (by polytime) h2W (by polytime) (by polytime) htbl
      (by polytime) (fun rtk => ⟨schemeT rtk.1, schemeRtr_eq rtk.1, rfl⟩)
  have hmsg : ComputableInPolyTime (fun rtk : ℕ × List Bool × ℕ => schemeMsgLen rtk.1)
      encIn encUnary := by polytime
  have hcond : ComputableInPolyTime
      (fun rtk : ℕ × List Bool × ℕ => decide (rtk.2.2 < schemeL rtk.1)) encIn encBool := by
    have _ : ComputableInPolyTime (fun rtk : ℕ × List Bool × ℕ => schemeL rtk.1) encIn encUnary :=
      computableInPolyTime_schemeL.comp (by polytime)
    exact (unary_lt.comp' (show ComputableInPolyTime
      (fun rtk : ℕ × List Bool × ℕ => (rtk.2.2, schemeL rtk.1)) encIn (encProd encUnary encUnary)
      by polytime)).of_enc_eq fun _ => by dsimp only
  have hfull : ComputableInPolyTime
      (fun rtk : ℕ × List Bool × ℕ =>
        if decide (rtk.2.2 < schemeL rtk.1) then
          (fDec rtk ++ List.replicate (schemeMsgLen rtk.1) false).take (schemeMsgLen rtk.1)
        else [])
      encIn encBits :=
    ite' hcond (bitsTakeWithInput (bitsAppend hdec ((bitsReplicate false).comp' hmsg)) hmsg)
      (const [])
  refine hfull.of_enc_eq fun ⟨r, table, k⟩ => ?_
  dsimp only [encBits_apply, fDec]
  by_cases hk' : k < schemeL r
  · simp only [hk', decide_true, ↓reduceIte, ↓reduceDIte, rsHadamardListCode, rsHadamardDecode,
      schemeRtr_eq]
    dsimp only [schemeN, schemeW, schemeMsgLen]
    rw [BitString.ofFn_ofList_eq_take]
    refine congrArg (fun tbl => List.take (schemeKrs r * (2 * 3 ^ schemeT r))
      (rsHadamardDecodeWord (3 ^ schemeT r) (2 ^ (2 * 3 ^ schemeT r)) (schemeKrs r) (schemeDecM r)
        tbl k ++ List.replicate (schemeKrs r * (2 * 3 ^ schemeT r)) false)) ?_
    rw [← BitString.ofFn_ofList_eq_take]
    exact congrArg List.ofFn (funext fun i =>
      congrArg (fun x => table.getD x.val false) (Equiv.apply_symm_apply _ i))
  · simp [hk']

private theorem sudanHadamard_polyTime_generator :
    ComputableInPolyTime
      (fun rxz : ℕ × List Bool × List Bool =>
        let r := rxz.1
        let x : BitString (schemeMsgLen r) := BitString.ofList (schemeMsgLen r) rxz.2.1
        let z : Fin (schemeEll r) → Bool := BitString.ofList (schemeEll r) rxz.2.2
        List.ofFn (generator
          (concreteDesign (schemeN r) (schemeQ r) (schemeQ_spec r).1 (schemeN_le_schemeQ r))
          ((rsHadamardListCode (schemeT r) (schemeKrs r) (schemeDecM r)).encode x) z))
      (encProd encUnary (encProd encBits encBits)) encBits := by
  let encIn := encProd encUnary (encProd encBits encBits)
  let encP := encProd encIn encUnary
  have hproj : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ => ((p.1.1, p.1.2.2), p.2))
      encP (encProd (encProd encUnary encBits) encUnary) := by
    polytime
  have hZ : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ => zRowWord p.1.1 p.1.2.2 p.2)
      encP encBits :=
    (computableInPolyTime_zRowWord.comp' hproj).of_enc_eq fun _ => by dsimp only
  have hbit : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ =>
        rsHadamardEncodeWord (schemeRtr p.1.1) (schemeKrs p.1.1) p.1.2.1
          (zRowWord p.1.1 p.1.2.2 p.2))
      encP encBool :=
    computableInPolyTime_rsHadamardEncodeWord (by polytime) (by polytime) (by polytime) hZ
  have hlist : ComputableInPolyTime
      (fun rxz : ℕ × List Bool × List Bool =>
        (List.range (schemeM rxz.1)).map fun i =>
          rsHadamardEncodeWord (schemeRtr rxz.1) (schemeKrs rxz.1) rxz.2.1
            (zRowWord rxz.1 rxz.2.2 i))
      encIn (encList encBool) :=
    mapWithInput (by polytime) hbit
  refine (listToBits.comp hlist).of_enc_eq fun ⟨r, xBits, zBits⟩ => ?_
  dsimp only [Function.comp_apply, encBits_apply]
  refine List.ext_getElem (by simp [schemeM]) fun i hi _ => ?_
  have hi_lt : i < schemeQ r ^ 2 := by simpa [schemeM] using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, schemeRtr_eq]
  exact generator_concreteDesign_rsHadamard_apply (schemeT r) (schemeKrs r) (schemeDecM r)
    (schemeQ r) (schemeQ_spec r).1 (schemeN_le_schemeQ r) xBits zBits ⟨i, hi_lt⟩

/-- Concrete compressing `PolyTimeNWScheme` pairing `concreteDesign` (over primes
`Cslib.bertrandPrime (r + 2000)`) with the concatenated RS ∘ Hadamard list code
`rsHadamardListCode` over `Cslib.TrinomialField`. -/
noncomputable def sudanHadamardNWScheme : PolyTimeNWScheme where
  msgLen := schemeMsgLen
  ℓ := schemeEll
  n := schemeN
  a := fun _ => 1
  m := schemeM
  L := schemeL
  hm_pos r := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < r + 2000)) (schemeM_bounds r).1
  scaleBound := Polynomial.X
  le_scaleBound r := by
    have hm := (schemeM_bounds r).1
    simp only [Polynomial.eval_X]
    nlinarith
  D r := concreteDesign (schemeN r) (schemeQ r) (schemeQ_spec r).1 (schemeN_le_schemeQ r)
  C r := rsHadamardListCode (schemeT r) (schemeKrs r) (schemeDecM r)
  polyTime_m := computableInPolyTime_schemeM
  polyTime_L := computableInPolyTime_schemeL
  polyTime_ℓ := computableInPolyTime_schemeEll
  polyTime_n := computableInPolyTime_schemeN
  polyTime_two_pow_n := computableInPolyTime_two_pow_schemeN
  polyTime_overlaps :=
    computableInPolyTime_allOverlapCoords_concreteDesign
      computableInPolyTime_schemeN computableInPolyTime_schemeQ
      (fun r => (schemeQ_spec r).1) schemeN_le_schemeQ
  polyTime_decode := sudanHadamard_polyTime_decode
  polyTime_generator := sudanHadamard_polyTime_generator

/-- Output length bounds for `sudanHadamardNWScheme`: `(r + 2000)^2 ≤ m r ≤ 4 * (r + 2000)^2`. -/
theorem sudanHadamardNWScheme_m_bounds (r : ℕ) :
    (r + 2000) ^ 2 ≤ sudanHadamardNWScheme.m r ∧
      sudanHadamardNWScheme.m r ≤ 4 * (r + 2000) ^ 2 :=
  schemeM_bounds r

/-- Pairwise block overlap of `sudanHadamardNWScheme` is `1`. -/
theorem sudanHadamardNWScheme_a (r : ℕ) : sudanHadamardNWScheme.a r = 1 := by rfl

/-- Block size upper bound `n r ≤ 144 + 60 * Nat.clog 2 (r + 2000)`. -/
theorem sudanHadamardNWScheme_n_le (r : ℕ) :
    sudanHadamardNWScheme.n r ≤ 144 + 60 * Nat.clog 2 (r + 2000) :=
  schemeN_le_linear_clog r

/-- Seed length upper bound `ℓ r ≤ (144 + 60 * Nat.clog 2 (r + 2000)) * (2 * (r + 2000))`. -/
theorem sudanHadamardNWScheme_ℓ_le (r : ℕ) :
    sudanHadamardNWScheme.ℓ r ≤ (144 + 60 * Nat.clog 2 (r + 2000)) * (2 * (r + 2000)) :=
  Nat.mul_le_mul (schemeN_le_linear_clog r) (schemeQ_spec r).2.2

/-- List size upper bound `L r ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3`. -/
theorem sudanHadamardNWScheme_L_le (r : ℕ) :
    sudanHadamardNWScheme.L r ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3 := by
  have hm := (schemeM_bounds r).2
  change 4 * (4 * schemeM r) ^ 3 ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3
  calc 4 * (4 * schemeM r) ^ 3 = 256 * schemeM r ^ 3 := by ring
    _ ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 3)

/-- Message length lower bound `3 * m r * Nat.clog 2 (12288 * m r ^ 5) ≤ msgLen r`. -/
theorem sudanHadamardNWScheme_msgLen_ge (r : ℕ) :
    3 * sudanHadamardNWScheme.m r * Nat.clog 2 (12288 * sudanHadamardNWScheme.m r ^ 5) ≤
      sudanHadamardNWScheme.msgLen r := by
  change 3 * schemeM r * Nat.clog 2 (12288 * schemeM r ^ 5) ≤ 3 * schemeM r * schemeW r
  rw [← schemeTargetQ_eq]
  exact Nat.mul_le_mul_left _ (clog_schemeTargetQ_le_schemeW r)

/-- Message length upper bound `msgLen r ≤ 9 * m r * Nat.clog 2 (12288 * m r ^ 5)`. -/
theorem sudanHadamardNWScheme_msgLen_le (r : ℕ) :
    sudanHadamardNWScheme.msgLen r ≤
      9 * sudanHadamardNWScheme.m r * Nat.clog 2 (12288 * sudanHadamardNWScheme.m r ^ 5) := by
  change 3 * schemeM r * schemeW r ≤ 9 * schemeM r * Nat.clog 2 (12288 * schemeM r ^ 5)
  rw [← schemeTargetQ_eq]
  calc 3 * schemeM r * schemeW r
      ≤ 3 * schemeM r * (3 * Nat.clog 2 (schemeTargetQ r)) :=
        Nat.mul_le_mul_left _ (schemeW_lt_three_mul_clog r).le
    _ = 9 * schemeM r * Nat.clog 2 (schemeTargetQ r) := by ring

/-- List-decoding guarantee for `sudanHadamardNWScheme` at radius `1 / 2 - 1 / (4 * m r)`. -/
theorem listDecodes_sudanHadamardNWScheme (r : ℕ) :
    (sudanHadamardNWScheme.C r).ListDecodes (1 / 2 - 1 / (4 * sudanHadamardNWScheme.m r)) := by
  have hm_pos : 1 ≤ schemeM r :=
    lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < r + 2000)) (schemeM_bounds r).1
  have hM : 2 ≤ schemeDecM r := by dsimp only [schemeDecM]; omega
  have hQ_large : 16 * max 1 (schemeKrs r - 1) * schemeDecM r ^ 4 ≤ 2 ^ (2 * 3 ^ schemeT r) := by
    have hk : max 1 (schemeKrs r - 1) ≤ schemeKrs r := by dsimp only [schemeKrs]; omega
    calc 16 * max 1 (schemeKrs r - 1) * schemeDecM r ^ 4
        ≤ 16 * schemeKrs r * schemeDecM r ^ 4 := by gcongr
      _ = schemeTargetQ r := rfl
      _ ≤ 2 ^ schemeW r := schemeTargetQ_le_two_pow_schemeW r
      _ = 2 ^ (2 * 3 ^ schemeT r) := rfl
  have hdec := listDecodes_rsHadamardListCode hM hQ_large
  have hrad : (schemeDecM r : ℝ) = 4 * (sudanHadamardNWScheme.m r : ℝ) := by
    change ((4 * schemeM r : ℕ) : ℝ) = 4 * (schemeM r : ℝ)
    push_cast; rfl
  rw [hrad] at hdec
  exact hdec

end Cslib.Kolmogorov.KtNonBlackBox
