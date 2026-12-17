/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting

/-!
# Internal multi-prime CRT coefficient bounds and modular reduction lemmas

Internal coefficient-magnitude bounds (`toIntMvPolynomial_coeff_lt`), modular-reduction semantics
(`reduceMod_wellFormed`, `reduceMod_toMvPolynomial`), and Chebyshev prime-product estimates
(`two_pow_crtNumPrimes_le_prod_primesLE`) backing
`Cslib.Algorithms.WordRAM.ROABP.toRatMvPolynomial_eq_zero_iff_forall_prime_le`.

Imported privately by `SparseRazShpilka` so none of these internal lemmas enter
`CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka`'s public API.

## Implementation notes

* `toIntMvPolynomial_coeff_lt` expresses each monomial coefficient as a product of integer
  layer-coefficient matrices via `Cslib.Circuits.Arithmetic.coeff_roabpProd`, bounding the
  magnitude strictly below `2 ^ crtNumPrimes inst`.
* Named helpers `intSparseToRatLayers` and `intSparseVarOrder` avoid repeating `let` bindings
  inside theorem statements.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP.Internal

open Cslib.Algorithms.WordRAM.ROABP Cslib.Circuits.Arithmetic MvPolynomial

/-! ## Modular reduction semantics -/

/-- `IntSparseROABP.reduceMod` preserves structural well-formedness. -/
theorem reduceMod_wellFormed {inst : IntSparseROABP} (hwf : inst.WellFormed) (p : ℕ) :
    (inst.reduceMod p).WellFormed where
  src_lt := hwf.src_lt
  snk_lt := hwf.snk_lt
  order_length_eq := by simpa [IntSparseROABP.reduceMod] using hwf.order_length_eq
  order_nodup := hwf.order_nodup
  order_lt := hwf.order_lt
  terms_lt := by
    intro L hL t ht
    simp only [IntSparseROABP.reduceMod, List.mem_map] at hL
    obtain ⟨L₀, hL₀, rfl⟩ := hL
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact hwf.terms_lt L₀ hL₀ t₀ ht₀

private theorem reduceMod_layer_map {n w p : ℕ} (hp : 0 < p) (v : ℕ)
    (L : List SparseIntCellTerm) :
    sparseNatLayerMvMatrix p n w v
        (L.map fun t =>
          { row := t.row, col := t.col, exp := t.exp, coeff := (t.coeff % (p : ℤ)).toNat }) =
      (MvPolynomial.map (Int.castRingHom (ZMod p))).mapMatrix
        (sparseIntLayerMvMatrix n w v L) := by
  refine Matrix.ext fun r c => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sparseNatLayerMvMatrix,
    sparseIntLayerMvMatrix]
  by_cases hv : v < n
  · simp only [hv, ↓reduceDIte, Matrix.map_apply, evalSparseNatLayer, evalSparseIntLayer]
    simp only [Matrix.of_apply, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    change (Polynomial.aeval (X ⟨v, hv⟩ : MvPolynomial (Fin n) (ZMod p))) _ = _
    by_cases hrc : t.row = r.val ∧ t.col = c.val
    · have hcast : (((t.coeff % (p : ℤ)).toNat : ℕ) : ZMod p) = (t.coeff : ZMod p) := by
        rw [← Int.cast_natCast (R := ZMod p),
          Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne')),
          ZMod.intCast_mod]
      simp [hrc, Polynomial.single_eq_monomial, Polynomial.aeval_monomial, algebraMap_eq, hcast]
    · simp [hrc]
  · simp only [hv, ↓reduceDIte, Matrix.one_apply]
    split_ifs <;> simp

theorem reduceMod_toMvPolynomial {inst : IntSparseROABP} {p : ℕ} (hp : 0 < p) :
    (inst.reduceMod p).toMvPolynomial =
      MvPolynomial.map (Int.castRingHom (ZMod p)) inst.toIntMvPolynomial := by
  unfold ModSparseROABP.toMvPolynomial IntSparseROABP.toIntMvPolynomial IntSparseROABP.reduceMod
  dsimp only
  by_cases h : inst.src < inst.width ∧ inst.snk < inst.width
  · simp only [h.left, h.right, and_self, ↓reduceDIte]
    have hmat :
        ((inst.order.zip (inst.layers.map (List.map fun t =>
          { row := t.row, col := t.col, exp := t.exp, coeff := (t.coeff % (p : ℤ)).toNat }))).map
            fun pair => sparseNatLayerMvMatrix p inst.numVars inst.width pair.fst pair.snd).prod =
        (MvPolynomial.map (Int.castRingHom (ZMod p))).mapMatrix
          ((inst.order.zip inst.layers).map fun pair =>
            sparseIntLayerMvMatrix inst.numVars inst.width pair.fst pair.snd).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 _ => ?_
      simp only [List.getElem_map, List.getElem_zip, Function.comp_apply]
      exact reduceMod_layer_map hp _ _
    have hent := congrFun (congrFun hmat ⟨inst.src, h.left⟩) ⟨inst.snk, h.right⟩
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using hent
  · simp only [h, ↓reduceDIte, map_zero]

/-! ## Coefficient magnitude bounds -/

private theorem sum_natAbs_lt_two_pow_size (xs : List ℕ) :
    xs.sum < 2 ^ (xs.map fun a => a.size + 1).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.map_cons, pow_add]
    have ha : a < 2 ^ a.size := Nat.lt_size_self a
    have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (xs.map fun a => a.size + 1).sum := Nat.one_le_two_pow
    rw [pow_succ]
    have hmul : 2 ^ a.size + 2 ^ (xs.map fun a => a.size + 1).sum ≤
        2 ^ a.size * 2 * 2 ^ (xs.map fun a => a.size + 1).sum := by
      nlinarith
    exact lt_of_lt_of_le (Nat.add_lt_add ha ih) hmul

private theorem evalSparseIntLayer_coeff_natAbs_lt (inst : IntSparseROABP)
    {L : List SparseIntCellTerm} (hL : L ∈ inst.layers) (r c : Fin inst.width) (e : ℕ) :
    ((evalSparseIntLayer inst.width L r c).coeff e).natAbs < 2 ^ intCoeffBitBudget inst := by
  simp only [evalSparseIntLayer, Matrix.of_apply, Polynomial.coeff_list_sum]
  have hsum_le :
      ((L.map fun t : SparseIntCellTerm => if t.row = r.val ∧ t.col = c.val then
        Polynomial.monomial t.exp t.coeff else 0).map
        fun p : Polynomial ℤ => p.coeff e).sum.natAbs ≤
      (L.map fun t : SparseIntCellTerm => t.coeff.natAbs).sum := by
    clear hL
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : ((if t.row = r.val ∧ t.col = c.val then
          Polynomial.monomial t.exp t.coeff else 0).coeff e).natAbs ≤ t.coeff.natAbs := by
        split_ifs
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs <;> omega
        · simp
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hterm ih)
  have hlt_L : (L.map fun t => t.coeff.natAbs).sum <
      2 ^ (L.map fun t => t.coeff.natAbs.size + 1).sum := by
    simpa [List.map_map, Function.comp_def] using
      sum_natAbs_lt_two_pow_size (L.map fun t => t.coeff.natAbs)
  have hle_B : (L.map fun t => t.coeff.natAbs.size + 1).sum ≤ intCoeffBitBudget inst :=
    List.le_sum_of_mem (List.mem_map_of_mem hL)
  exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hlt_L (Nat.pow_le_pow_right (by decide) hle_B))

private theorem matrixList_prod_natAbs_lt {w B : ℕ}
    (As : List (Matrix (Fin w) (Fin w) ℤ))
    (hAs : ∀ A ∈ As, ∀ r c, (A r c).natAbs < 2 ^ B) (r c : Fin w) :
    (As.prod r c).natAbs < 2 ^ (As.length * (w.size + B) + 1) := by
  induction As generalizing r c with
  | nil =>
    simp only [List.prod_nil, List.length_nil, zero_mul, zero_add, pow_one, Matrix.one_apply]
    split_ifs <;> decide
  | cons A Bs ih =>
    have hA := hAs A List.mem_cons_self
    have hBs := fun q => ih (fun X hX => hAs X (List.mem_cons_of_mem A hX)) q c
    rw [List.prod_cons, Matrix.mul_apply, List.length_cons]
    have habs : (∑ q : Fin w, A r q * Bs.prod q c).natAbs ≤
        ∑ q : Fin w, (A r q).natAbs * (Bs.prod q c).natAbs :=
      (Int.natAbs_sum_le _ _).trans (by simp [Int.natAbs_mul])
    have hsum_le :
        (∑ q : Fin w, (A r q).natAbs * (Bs.prod q c).natAbs) ≤
        w * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) := by
      calc ∑ q : Fin w, (A r q).natAbs * (Bs.prod q c).natAbs
          ≤ ∑ _q : Fin w, (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) :=
            Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hA r q).le (hBs q).le
        _ = w * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) := by simp
    calc (∑ q : Fin w, A r q * Bs.prod q c).natAbs
        ≤ w * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) := habs.trans hsum_le
      _ < 2 ^ w.size * (2 ^ B * 2 ^ (Bs.length * (w.size + B) + 1)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self w) (by positivity)
      _ = 2 ^ ((Bs.length + 1) * (w.size + B) + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring

/-! ## Rational ROABP bridge and CRT zero criterion -/

private noncomputable def intSparseToRatLayers (inst : IntSparseROABP) :
    Fin inst.numVars → Matrix (Fin inst.width) (Fin inst.width) (Polynomial ℚ) :=
  fun i =>
    if i.val ∈ inst.order then
      (evalSparseIntLayer inst.width (inst.layers.getD (inst.order.idxOf i.val) [])).map
        (Polynomial.map (Int.castRingHom ℚ))
    else 1

private def intSparseVarOrder (inst : IntSparseROABP) (hwf : inst.WellFormed) :
    List (Fin inst.numVars) :=
  inst.order.attach.map fun x => ⟨x.val, hwf.order_lt x.val x.property⟩

private theorem intSparseVarOrder_nodup (inst : IntSparseROABP) (hwf : inst.WellFormed) :
    (intSparseVarOrder inst hwf).Nodup :=
  List.Nodup.map (fun _ _ hab => Subtype.ext (congrArg Fin.val hab))
    (List.nodup_attach.mpr hwf.order_nodup)

private theorem toRatMvPolynomial_eq_roabpProd (inst : IntSparseROABP) (hwf : inst.WellFormed) :
    inst.toRatMvPolynomial =
      roabpProd (intSparseToRatLayers inst) (intSparseVarOrder inst hwf)
        ⟨inst.src, hwf.src_lt⟩ ⟨inst.snk, hwf.snk_lt⟩ := by
  simp only [IntSparseROABP.toRatMvPolynomial, IntSparseROABP.toIntMvPolynomial,
    hwf.src_lt, hwf.snk_lt, and_self, ↓reduceDIte, roabpProd]
  have hlen1 : (inst.order.zip inst.layers).length = inst.order.length := by
    rw [List.length_zip, hwf.order_length_eq, Nat.min_self]
  have hmat :
      (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix
        ((inst.order.zip inst.layers).map fun pair =>
          sparseIntLayerMvMatrix inst.numVars inst.width pair.fst pair.snd).prod =
      ((intSparseVarOrder inst hwf).map fun i => (intSparseToRatLayers inst i).map
        (Polynomial.aeval (X i : MvPolynomial (Fin inst.numVars) ℚ))).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.ext_getElem (by simp [hlen1, intSparseVarOrder]) fun k hk1 _ => ?_
    have hk : k < inst.order.length := by simpa [hlen1] using hk1
    have hkL : k < inst.layers.length := hwf.order_length_eq ▸ hk
    have hmem : inst.order[k] ∈ inst.order := List.getElem_mem hk
    have hv : inst.order[k] < inst.numVars := hwf.order_lt _ hmem
    have hidx : inst.order.idxOf inst.order[k] = k := hwf.order_nodup.idxOf_getElem k hk
    simp only [List.getElem_map, List.getElem_zip, intSparseVarOrder, List.getElem_attach,
      Function.comp_apply]
    refine Matrix.ext fun r c => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply]
    simp only [sparseIntLayerMvMatrix, hv, ↓reduceDIte, Matrix.map_apply]
    simp only [intSparseToRatLayers, hmem, ↓reduceIte, hidx]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some,
      Matrix.map_apply]
    generalize evalSparseIntLayer inst.width inst.layers[k] r c = p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | monomial e a => simp [Polynomial.aeval_monomial, algebraMap_eq]
  have hent := congrFun (congrFun hmat ⟨inst.src, hwf.src_lt⟩) ⟨inst.snk, hwf.snk_lt⟩
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using hent

theorem toIntMvPolynomial_coeff_lt (inst : IntSparseROABP) (hwf : inst.WellFormed)
    (m : Fin inst.numVars →₀ ℕ) :
    (inst.toIntMvPolynomial.coeff m).natAbs < 2 ^ crtNumPrimes inst := by
  let Mq := intSparseToRatLayers inst
  let lFin := intSparseVarOrder inst hwf
  have hcast_coeff : ((inst.toIntMvPolynomial.coeff m : ℤ) : ℚ) =
      (roabpProd Mq lFin ⟨inst.src, hwf.src_lt⟩ ⟨inst.snk, hwf.snk_lt⟩).coeff m := by
    rw [← toRatMvPolynomial_eq_roabpProd inst hwf, IntSparseROABP.toRatMvPolynomial,
      MvPolynomial.coeff_map]
    rfl
  by_cases hall : ∀ i ∉ lFin, m i = 0
  · -- When `m` is supported on `lFin`, realize the coefficient as an integer matrix product.
    rw [coeff_roabpProd Mq (intSparseVarOrder_nodup inst hwf) m hall] at hcast_coeff
    let As : List (Matrix (Fin inst.width) (Fin inst.width) ℤ) :=
      (inst.order.zip inst.layers).map fun pair =>
        if hv : pair.fst < inst.numVars then
          (evalSparseIntLayer inst.width pair.snd).map fun p => p.coeff (m ⟨pair.fst, hv⟩)
        else 0
    have hAs_len : As.length = inst.layers.length := by simp [As, hwf.order_length_eq]
    have hAs_eq : ((As.prod ⟨inst.src, hwf.src_lt⟩ ⟨inst.snk, hwf.snk_lt⟩ : ℤ) : ℚ) =
        (lFin.map fun i => layerCoeff Mq i (m i)).prod
          ⟨inst.src, hwf.src_lt⟩ ⟨inst.snk, hwf.snk_lt⟩ := by
      have hmat :
          (Int.castRingHom ℚ).mapMatrix As.prod =
            (lFin.map fun i => layerCoeff Mq i (m i)).prod := by
        rw [map_list_prod]
        congr 1
        have hlen1 : (inst.order.zip inst.layers).length = inst.order.length := by
          rw [List.length_zip, hwf.order_length_eq, Nat.min_self]
        refine List.ext_getElem (by simp [As, hlen1, lFin, intSparseVarOrder]) fun k hk1 _ => ?_
        have hk : k < inst.order.length := by simpa [As, hlen1] using hk1
        have hkL : k < inst.layers.length := hwf.order_length_eq ▸ hk
        have hmem : inst.order[k] ∈ inst.order := List.getElem_mem hk
        have hv : inst.order[k] < inst.numVars := hwf.order_lt _ hmem
        have hidx : inst.order.idxOf inst.order[k] = k := hwf.order_nodup.idxOf_getElem k hk
        simp only [As, lFin, intSparseVarOrder, List.getElem_map, List.getElem_zip,
          List.getElem_attach]
        refine Matrix.ext fun r c => ?_
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, layerCoeff]
        simp only [hv, ↓reduceDIte, Matrix.map_apply]
        simp only [Mq, intSparseToRatLayers, hmem, ↓reduceIte, hidx]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some,
          Matrix.map_apply, Polynomial.coeff_map]
      have hent := congrFun (congrFun hmat ⟨inst.src, hwf.src_lt⟩) ⟨inst.snk, hwf.snk_lt⟩
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using hent
    rw [Int.cast_injective (hcast_coeff.trans hAs_eq.symm)]
    have hbd := matrixList_prod_natAbs_lt As (fun A hA r c => by
      obtain ⟨⟨v, L⟩, hvL, rfl⟩ := List.mem_map.mp hA
      have hv : v < inst.numVars := hwf.order_lt v (List.of_mem_zip hvL).1
      simp only [hv, ↓reduceDIte, Matrix.map_apply]
      exact evalSparseIntLayer_coeff_natAbs_lt inst (List.of_mem_zip hvL).2 r c (m ⟨v, hv⟩))
      ⟨inst.src, hwf.src_lt⟩ ⟨inst.snk, hwf.snk_lt⟩
    simpa only [hAs_len, crtNumPrimes] using hbd
  · -- Outside the variables visited by `lFin`, the coefficient vanishes identically.
    push Not at hall
    obtain ⟨i, hi, hmi⟩ := hall
    rw [coeff_roabpProd_eq_zero Mq lFin hi hmi] at hcast_coeff
    have h0 : inst.toIntMvPolynomial.coeff m = 0 :=
      Int.cast_injective (by simpa only [Int.cast_zero] using hcast_coeff)
    rw [h0, Int.natAbs_zero]
    positivity

theorem toRatMvPolynomial_eq_zero_iff_toIntMvPolynomial (inst : IntSparseROABP) :
    inst.toRatMvPolynomial = 0 ↔ inst.toIntMvPolynomial = 0 := by
  constructor
  · intro h
    ext m
    have hm : ((inst.toIntMvPolynomial.coeff m : ℤ) : ℚ) = 0 := by
      have h1 := MvPolynomial.coeff_map (Int.castRingHom ℚ) inst.toIntMvPolynomial m
      have h2 := congrArg (fun f : MvPolynomial (Fin inst.numVars) ℚ => f.coeff m) h
      have h3 : (MvPolynomial.map (Int.castRingHom ℚ) inst.toIntMvPolynomial).coeff m = 0 := by
        simpa [IntSparseROABP.toRatMvPolynomial] using h2
      simpa [Int.coe_castRingHom] using h1.symm.trans h3
    exact Int.cast_injective (by
      simpa only [AddMonoidAlgebra.coeff_zero, zero_apply, Int.cast_zero] using hm)
  · intro h
    simp [IntSparseROABP.toRatMvPolynomial, h]

theorem two_pow_crtNumPrimes_le_prod_primesLE (inst : IntSparseROABP) :
    2 ^ crtNumPrimes inst ≤ ∏ p ∈ Nat.primesLE (crtPrimeBound inst), p := by
  have hcard := Nat.le_card_primesLE_mul_log (crtNumPrimes inst)
  calc 2 ^ crtNumPrimes inst
      ≤ 2 ^ (Nat.primesLE (crtPrimeBound inst)).card :=
        Nat.pow_le_pow_right (by decide) hcard
    _ = ∏ _p ∈ Nat.primesLE (crtPrimeBound inst), 2 := by simp
    _ ≤ ∏ p ∈ Nat.primesLE (crtPrimeBound inst), p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primesLE hp).two_le

end Cslib.Algorithms.WordRAM.ROABP.Internal
