/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import Mathlib.Analysis.SpecialFunctions.Exp
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaSize
public import CslibFrontier.Logics.Propositional.Pigeonhole.Bit
import CslibFrontier.Logics.Propositional.Algebraic.BitPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Annihilator

/-!
# Size of semantic `ΣΠΣ` refutations of the bit pigeonhole principle

**Theorem 3.2** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. For `ℓ ≥ 12` and
`k = ⌊2 ^ ℓ / (192 ℓ)⌋`, every semantic `ΣΠΣ` refutation of the bit pigeonhole formula has more
than `exp (k ^ 2 / m) / 4` distinct non-zero product terms
(`exp_div_four_lt_ncard_productTerms_bitPigeonhole`). The report states the same bound as
`2 ^ Ω(n ^ 2 / (m ℓ ^ 2))` and, once `k ≥ n / (384 ℓ)`, as
`(1 / 4) exp(n ^ 2 / (384 ^ 2 m ℓ ^ 2))`. This file states the bound the proof gives. `ℓ ≥ 12` is
exactly the range in which `k ≥ 1`, that is `192 ℓ ≤ 2 ^ ℓ`. For `m ≤ 2 ^ ℓ` the formula is
satisfiable, so the existence of a refutation already forces `m > 2 ^ ℓ`.

If there were fewer product terms, Lemma 3.6 would supply a non-zero pigeon-linear `p` of degree at
most `k` annihilating every product term of rank greater than `3 ℓ (k + 1)`. Polynomial calculus on
the cube then derives `p` in degree `3 D`, with `D = 4 ℓ (k + 1)`. A maximum-degree monomial of `p`
names `t ≤ k` pigeons. Sending those pigeons to holes outside the quadrant of addresses whose first
two bits are `0`, and every other pigeon into that quadrant, leaves a copy of `BPHP` on `m - t`
pigeons and `2 ^ (ℓ - 2)` holes. Summing the pulled-back derivations cancels every monomial of `p`
except that maximum one. The constant `1` is therefore cube-derivable in degree `3 D`, so
`2 ^ (ℓ - 2) ≤ 6 D`, which the choice of `k` forbids. The size counts distinct non-zero
product-term functions, and each unordered pair of pigeons occurs once. A semantic line may
also be the whole
cube.

## Main results

* `Cslib.Logic.PL.SemanticPC.exp_div_four_lt_ncard_productTerms_bitPigeonhole`: Theorem 3.2.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Theorem 3.2 and its proof (pp. 20–23).
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Finsupp Module Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC

/-! ### Pigeon-linear expansion -/

private theorem eq_sum_monomial_of_mem_pigeonLinear {m ℓ k : ℕ}
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ pigeonLinear m ℓ k) :
    ∃ s : Finset (Finset (Fin m × Fin ℓ)),
      (∀ S ∈ s, IsPigeonSet k S) ∧ p = ∑ S ∈ s, monomial (ZMod 2) S := by
  classical
  obtain ⟨l, hl, rfl⟩ := (mem_span_image_iff_linearCombination (R := ZMod 2)
    (v := monomial (ZMod 2)) (s := {S | IsPigeonSet k S})).1 hp
  exact ⟨l.support, fun S hS => (Finsupp.mem_supported _ _).1 hl hS,
    (linearCombination_apply _ l).trans <| Finset.sum_congr rfl fun S hS => by
      simp [eq_one_of_ne_zero _ (mem_support_iff.mp hS)]⟩

/-! ### Hole labels outside the quadrant -/

private def partner {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : Fin ℓ :=
  if a.val = 0 then ⟨1, hℓ⟩ else ⟨0, by omega⟩

private theorem partner_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : partner hℓ a ≠ a := by
  by_cases h : a.val = 0 <;> simp [partner, h, Fin.ext_iff, eq_comm]

private def quadrantBit {ℓ : ℕ} (extra : Fin (ℓ - 2) → Bool) (s : Fin ℓ) : Bool :=
  if h : s.val < 2 then false else extra ⟨s.val - 2, by omega⟩

private theorem quadrantBit_blocks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (extra : Fin (ℓ - 2) → Bool) :
    quadrantBit extra ⟨0, by omega⟩ = false ∧ quadrantBit extra ⟨1, by omega⟩ = false := by
  constructor <;> simp [quadrantBit]

private theorem quadrantBit_injective {ℓ : ℕ} :
    Function.Injective (quadrantBit : (Fin (ℓ - 2) → Bool) → Fin ℓ → Bool) := fun _ _ h =>
  funext fun u => by simpa [quadrantBit] using congrFun h ⟨u.val + 2, by omega⟩

/-- An address whose first two bits are `0` is the quadrant bitstring of its remaining bits. -/
private theorem eq_quadrantBit {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : Fin ℓ → Bool}
    (h0 : a ⟨0, by omega⟩ = false) (h1 : a ⟨1, by omega⟩ = false) :
    a = quadrantBit (fun u => a ⟨u.val + 2, by omega⟩) :=
  funext fun ⟨s, hs⟩ => if h2 : s < 2 then by
    interval_cases s <;> simp [quadrantBit, h0, h1]
  else by
    rw [quadrantBit, dite_eq_right (show ¬ (⟨s, hs⟩ : Fin ℓ).val < 2 from h2)]
    exact congrArg a (Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt h2)).symm)

private theorem card_openAt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) :
    #{f : Fin ℓ → Bool | f a = false ∧ f (partner hℓ a) = true} = 2 ^ (ℓ - 2) := by
  classical
  have hne := partner_ne hℓ a
  let e : {f : Fin ℓ → Bool // f a = false ∧ f (partner hℓ a) = true} ≃
      (((univ.erase a).erase (partner hℓ a)) → Bool) :=
    ⟨fun f i => f.val i.val,
     fun g => ⟨fun j => if hj : j = a then false else if hj' : j = partner hℓ a then true
       else g ⟨j, mem_erase.2 ⟨hj', mem_erase.2 ⟨hj, mem_univ _⟩⟩⟩, by constructor <;> simp [hne]⟩,
     fun f => Subtype.ext <| funext fun j => by
       by_cases hj : j = a <;> by_cases hj' : j = partner hℓ a <;> simp [hj, hj', hne, f.property],
     fun g => funext fun i => by
       simp [(mem_erase.mp (mem_erase.mp i.property).2).1, (mem_erase.mp i.property).1]⟩
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    card_erase_of_mem (mem_erase.2 ⟨hne, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.sub_sub] using
    (Fintype.card_subtype _).symm.trans (Fintype.card_congr e)

/-- An injective assignment of hole addresses outside the `00`-quadrant for queried variables `M`,
varying only at each variable's queried bit. -/
private structure GoodAddr {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (M : Finset (Fin m × Fin ℓ)) where
  fn : Fin m × Fin ℓ → Bool → Fin ℓ → Bool
  bit : ∀ {p}, p ∈ M → ∀ b, fn p b p.2 = b
  partner_true : ∀ {p}, p ∈ M → ∀ b, fn p b (partner hℓ p.2) = true
  stable : ∀ {p}, p ∈ M → ∀ b s, s ≠ p.2 → fn p b s = fn p false s
  inj : ∀ {p}, p ∈ M → ∀ b {q}, q ∈ M → ∀ c, fn p b = fn q c → p = q ∧ b = c

private theorem exists_goodAddr {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hc : 2 * #M ≤ 2 ^ (ℓ - 2)) : Nonempty (GoodAddr hℓ M) := by
  classical
  induction M using Finset.induction with
  | empty => exact ⟨⟨fun _ _ _ => false, by simp, by simp, by simp, by simp⟩⟩
  | @insert r M hr ih =>
    rw [card_insert_of_notMem hr, Nat.mul_succ] at hc
    obtain ⟨A⟩ := ih (by omega)
    obtain ⟨f, hfO, hfB⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (t := {g : Fin ℓ → Bool | g r.2 = false ∧ g (partner hℓ r.2) = true})
      (s := (M ×ˢ (univ : Finset Bool)).image fun x => Function.update (A.fn x.1 x.2) r.2 false) <|
      (card_image_le.trans <| by
        simp only [card_product, card_univ, Fintype.card_bool, mul_comm, le_refl]).trans_lt
        ((card_openAt hℓ r.2).symm ▸ (by omega : 2 * #M < 2 ^ (ℓ - 2)))
    have hfA := (mem_filter.mp hfO).2
    have hne {x} (hx : x ∈ M) : x ≠ r := fun e => hr (e ▸ hx)
    refine ⟨⟨Function.update A.fn r (Function.update f r.2),
      fun {_} hp b => (mem_insert.mp hp).elim (fun h => by simp [h])
        fun h => by simp [hne h, A.bit h],
      fun {_} hp b => (mem_insert.mp hp).elim
        (fun h => by simp [h, Function.update_of_ne (partner_ne hℓ r.2), hfA.2])
        fun h => by simp [hne h, A.partner_true h],
      fun {_} hp b s hs => (mem_insert.mp hp).elim
        (fun h => by simp [h, Function.update_of_ne (h ▸ hs)])
        fun h => by simp [hne h, A.stable h b s hs],
      fun {_} hp b {_} hq c hEq => ?_⟩⟩
    have hno {x} (hx : x ∈ M) (c b) (h : Function.update f r.2 b = A.fn x c) : False :=
      hfB (mem_image.mpr ⟨(x, c), mem_product.mpr ⟨hx, mem_univ _⟩, funext fun s => by
        by_cases hs : s = r.2 <;> simp [hs, ← h, hfA.1]⟩)
    rcases mem_insert.mp hp with hp | hp <;> rcases mem_insert.mp hq with hq | hq
    · exact ⟨hp.trans hq.symm, by simpa [hp, hq] using congrFun hEq r.2⟩
    · exact (hno hq c b (by simpa [hp, hne hq] using hEq)).elim
    · exact (hno hp b c (by simpa [hq, hne hp] using hEq.symm)).elim
    · exact A.inj hp b hq c (by simpa [hne hp, hne hq] using hEq)

/-! ### The quadrant embedding -/

/-- Bundled data for a quadrant embedding fixing queried pigeons `M` outside the `00`-quadrant. -/
private structure QuadCfg (m ℓ : ℕ) where
  hℓ : 2 ≤ ℓ
  M : Finset (Fin m × Fin ℓ)
  hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ))
  A : GoodAddr hℓ M

private theorem QuadCfg.unique_hit {m ℓ : ℕ} (C : QuadCfg m ℓ) {i : Fin m}
    (h : ∃ p ∈ C.M, p.1 = i) : ∃! p, p ∈ C.M ∧ p.1 = i :=
  let ⟨p, hp, hp1⟩ := h
  ⟨p, ⟨hp, hp1⟩, fun _ ⟨hq, hq1⟩ => C.hM hq hp (hq1.trans hp1.symm)⟩

private noncomputable def QuadCfg.freeOrder {m ℓ : ℕ} (C : QuadCfg m ℓ) :=
  ((C.M.image Prod.fst)ᶜ).orderIsoOfFin (by rw [card_compl, Fintype.card_fin])

private noncomputable def QuadCfg.picked {m ℓ : ℕ} (C : QuadCfg m ℓ) {i : Fin m}
    (h : ∃ p ∈ C.M, p.1 = i) : {p // p ∈ C.M} :=
  ⟨C.M.choose (fun p => p.1 = i) (C.unique_hit h), C.M.choose_mem _ _⟩

private theorem QuadCfg.picked_fst {m ℓ : ℕ} (C : QuadCfg m ℓ) {i : Fin m}
    (h : ∃ p ∈ C.M, p.1 = i) : (C.picked h).val.1 = i :=
  (C.M.choose_spec (fun p => p.1 = i) (C.unique_hit h)).2

private theorem QuadCfg.picked_eq {m ℓ : ℕ} (C : QuadCfg m ℓ) {i : Fin m}
    (h : ∃ p ∈ C.M, p.1 = i) {p : Fin m × Fin ℓ} (hp : p ∈ C.M) (hp1 : p.1 = i) :
    C.picked h = ⟨p, hp⟩ :=
  Subtype.ext ((C.unique_hit h).unique ⟨(C.picked h).property, C.picked_fst h⟩ ⟨hp, hp1⟩)

private noncomputable def QuadCfg.freeIdx {m ℓ : ℕ} (C : QuadCfg m ℓ) {i : Fin m}
    (h : ¬ ∃ p ∈ C.M, p.1 = i) : Fin (m - #(C.M.image Prod.fst)) :=
  C.freeOrder.symm ⟨i, mem_compl.2 (by simpa [mem_image] using h)⟩

private noncomputable def QuadCfg.embed {m ℓ : ℕ} (C : QuadCfg m ℓ)
    (β : {p // p ∈ C.M} → Bool)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) (v : Fin m × Fin ℓ) : Bool :=
  if h : ∃ p ∈ C.M, p.1 = v.1 then C.A.fn (C.picked h).val (β (C.picked h)) v.2
  else quadrantBit (fun u => σ (C.freeIdx h, u)) v.2

private theorem QuadCfg.embed_queried {m ℓ : ℕ} (C : QuadCfg m ℓ) (β σ) {i : Fin m}
    (h : ∃ p ∈ C.M, p.1 = i) (s : Fin ℓ) :
    C.embed β σ (i, s) = C.A.fn (C.picked h).val (β (C.picked h)) s := by
  simp [QuadCfg.embed, QuadCfg.picked, h]

private theorem QuadCfg.embed_free {m ℓ : ℕ} (C : QuadCfg m ℓ) (β σ) {i : Fin m}
    (h : ¬ ∃ p ∈ C.M, p.1 = i) (s : Fin ℓ) :
    C.embed β σ (i, s) = quadrantBit (fun u => σ (C.freeIdx h, u)) s := by
  simp [QuadCfg.embed, h]

private theorem sum_prod_bit_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ β : ι → Bool, ∏ i, bitVal (ZMod 2) (β i) = 1 := by
  classical
  rw [Fintype.sum_eq_single (fun _ : ι => true) fun β hβ =>
    let ⟨i, hi⟩ := Function.ne_iff.1 hβ
    Finset.prod_eq_zero (mem_univ i) (by cases h : β i <;> simp [bitVal, h] at hi ⊢)]
  simp [bitVal]

private noncomputable def bitAxioms (m ℓ : ℕ) : Set ((Fin m × Fin ℓ → Bool) → ZMod 2) :=
  evalCubeHom (Fin m × Fin ℓ) (ZMod 2) '' {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}

private theorem bitAxioms_degree {m ℓ : ℕ} {f : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hf : f ∈ bitAxioms m ℓ) : f ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) (2 * ℓ) :=
  let ⟨_, hp, h1⟩ := hf
  let ⟨_, hc, h2⟩ := List.mem_map.1 hp
  let ⟨_, _, _, _, h3⟩ := CNF.mem_bitPigeonhole.1 hc
  (lowDegree_eq_map_restrictTotalDegree (R := ZMod 2) (ι := Fin m × Fin ℓ) (2 * ℓ)).symm ▸
    Submodule.mem_map.2 ⟨_, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
      ((Clause.totalDegree_toBoolPoly_le _).trans (by simp [h3, CNF.length_bitHoleClause])),
      h2.symm ▸ h1⟩

private theorem cube_of_refutation {m ℓ D k : ℕ}
    (hD : k + 3 * ℓ * (k + 1) ≤ D) {t : ℕ}
    {π : Fin t → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' bitAxioms m ℓ)
      (fun j => {x | (π j).eval x = 0}))
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) k)
    (hann : ∀ j, ∀ T ∈ π j, 3 * ℓ * (k + 1) < T.rank → T.eval * p = 0) :
    p ∈ cubeDerivable (bitAxioms m ℓ) (3 * D) :=
  cubeDerivable_mono subset_rfl
    (Nat.mul_le_mul_left 3 ((Nat.add_le_add_left
      (max_le (by nlinarith : 2 * ℓ ≤ 3 * ℓ * (k + 1)) le_rfl) k).trans hD))
    (by
      simpa using mem_cubeDerivableModulo_of_mul_lines (I := ⊥) (Ω := Set.univ)
        (fun _ _ => Set.mem_univ _) (d₀ := 2 * ℓ) (d := 3 * ℓ * (k + 1))
        (fun g hg => ⟨g, bitAxioms_degree hg, by simp⟩) hp
        (fun j => ⟨lowDegree_mono (by omega)
          (mul_eval_mem_lowDegree hp (π j) fun T hT hr => hann j T hT hr), by simp⟩)
        (Set.image_image _ _ _ ▸ hπ.preimage
          (Subtype.val : ↥(Set.univ : Set (Fin m × Fin ℓ → Bool)) → _)))

private theorem QuadCfg.embed_trichotomy {m ℓ : ℕ} (C : QuadCfg m ℓ)
    (β : {p // p ∈ C.M} → Bool) (v : Fin m × Fin ℓ) :
    (fun σ => bitVal (ZMod 2) (C.embed β σ v)) = 0 ∨
      (fun σ => bitVal (ZMod 2) (C.embed β σ v)) = 1 ∨
      ∃ u, ∀ σ, bitVal (ZMod 2) (C.embed β σ v) = bitVal (ZMod 2) (σ u) := by
  classical
  by_cases h : ∃ p ∈ C.M, p.1 = v.1
  · cases hbit : C.A.fn (C.picked h).val (β (C.picked h)) v.2 <;>
      simp [funext_iff, C.embed_queried β _ h, hbit]
  · by_cases hs : v.2.val < 2
    · exact Or.inl (funext fun σ => by simp [C.embed_free β σ h, quadrantBit, hs])
    · exact Or.inr (Or.inr ⟨(C.freeIdx h, ⟨v.2.val - 2, by omega⟩),
        fun σ => by simp [C.embed_free β σ h, quadrantBit, hs]⟩)

private theorem eval_hole {m ℓ : ℕ} (i i' : Fin m) (a : Fin ℓ → Bool)
    (x : Fin m × Fin ℓ → Bool) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) x =
      if (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a then 1 else 0 := by
  by_cases h : (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a <;>
    simp [evalCubeHom_apply, Clause.eval_toBoolPoly, CNF.eval_bitHoleClause, h]

private theorem QuadCfg.embed_is_quadrant {m ℓ : ℕ} (C : QuadCfg m ℓ) (β σ) {i : Fin m}
    (hi : ¬ ∃ p ∈ C.M, p.1 = i) :
    C.embed β σ (i, ⟨0, Nat.zero_lt_of_lt C.hℓ⟩) = false ∧
      C.embed β σ (i, ⟨1, C.hℓ⟩) = false := by
  simpa only [C.embed_free β σ hi] using quadrantBit_blocks C.hℓ _

private theorem QuadCfg.axiom_embed {m ℓ : ℕ} (C : QuadCfg m ℓ) (β : {p // p ∈ C.M} → Bool)
    {f : (Fin m × Fin ℓ → Bool) → ZMod 2} (hf : f ∈ bitAxioms m ℓ) :
    (fun σ => f (C.embed β σ)) = 0 ∨
      (fun σ => f (C.embed β σ)) ∈ bitAxioms (m - #(C.M.image Prod.fst)) (ℓ - 2) := by
  classical
  have hℓ := C.hℓ
  obtain ⟨_, hpoly, rfl⟩ := hf
  obtain ⟨_, hc, rfl⟩ := List.mem_map.1 hpoly
  obtain ⟨i, i', a, hlt, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  have hzero (h : ∀ σ, ¬ ((fun t => C.embed β σ (i, t)) = a ∧ (fun t => C.embed β σ (i', t)) = a)) :
      (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (C.embed β σ)) = 0 :=
    funext fun σ => by rw [Pi.zero_apply, eval_hole, ite_eq_right fun hc => (h σ hc).elim]
  have hmix {u v : Fin m} (hu : ∃ p ∈ C.M, p.1 = u) (hv : ¬ ∃ p ∈ C.M, p.1 = v) (σ)
      (hrows : (fun t => C.embed β σ (u, t)) = fun t => C.embed β σ (v, t)) : False := by
    have hp := C.A.partner_true (C.picked hu).property (β (C.picked hu))
    have heq := (C.embed_queried β σ hu _).symm.trans
      (congrFun hrows (partner hℓ (C.picked hu).val.2))
    unfold partner at hp heq
    split_ifs at hp heq <;> simp [hp, C.embed_is_quadrant β σ hv] at heq
  by_cases hi : ∃ p ∈ C.M, p.1 = i <;> by_cases hi' : ∃ p ∈ C.M, p.1 = i'
  · exact Or.inl <| hzero fun σ ⟨h₁, h₂⟩ => hlt.ne <| (C.picked_fst hi).symm.trans <|
      (congrArg Prod.fst (C.A.inj (C.picked hi).property _ (C.picked hi').property _
        (funext fun s => by
          simpa only [C.embed_queried β σ hi, C.embed_queried β σ hi'] using
            congrFun (h₁.trans h₂.symm) s)).1).trans (C.picked_fst hi')
  · exact Or.inl <| hzero fun σ ⟨h₁, h₂⟩ => hmix hi hi' σ (h₁.trans h₂.symm)
  · exact Or.inl <| hzero fun σ ⟨h₁, h₂⟩ => hmix hi' hi σ (h₂.trans h₁.symm)
  · by_cases ha : a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = false
    · have hrow {r} (hr : ¬ ∃ p ∈ C.M, p.1 = r) (σ) : (fun s => C.embed β σ (r, s)) = a ↔
          (fun u => σ (C.freeIdx hr, u)) = fun u => a ⟨u.val + 2, by omega⟩ :=
        funext (C.embed_free β σ hr) ▸ (eq_quadrantBit hℓ ha.1 ha.2).symm ▸
          quadrantBit_injective.eq_iff
      exact Or.inr ⟨_, List.mem_map.mpr ⟨_, CNF.mem_bitPigeonhole.2 ⟨C.freeIdx hi, C.freeIdx hi',
        fun u => a ⟨u.val + 2, by omega⟩, C.freeOrder.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hlt),
        rfl⟩, rfl⟩, funext fun σ => by simp only [eval_hole, hrow hi σ, hrow hi' σ]⟩
    · exact Or.inl <| hzero fun σ ⟨h₁, _⟩ => ha (h₁ ▸ C.embed_is_quadrant β σ hi)

private theorem QuadCfg.monomial_agrees {m ℓ : ℕ} (C : QuadCfg m ℓ)
    {S : Finset (Fin m × Fin ℓ)} {q : Fin m × Fin ℓ} (hq : q ∈ C.M) (hqS : q ∉ S)
    (β : {p // p ∈ C.M} → Bool)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) S (C.embed (Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)) σ) =
      monomial (ZMod 2) S (C.embed β σ) := by
  classical
  refine Finset.prod_congr rfl fun i hi => ?_
  by_cases hhit : ∃ p ∈ C.M, p.1 = i.1
  · rw [C.embed_queried _ σ hhit i.2, C.embed_queried β σ hhit i.2]
    by_cases hqfst : q.1 = i.1
    · have hne : i.2 ≠ q.2 := fun hs => hqS (Prod.ext hqfst.symm hs ▸ hi)
      rw [C.picked_eq hhit hq hqfst, Function.update_self, C.A.stable hq (!β ⟨q, hq⟩) _ hne,
        C.A.stable hq (β ⟨q, hq⟩) _ hne]
    · rw [Function.update_of_ne (show C.picked hhit ≠ ⟨q, hq⟩ from fun h =>
        hqfst ((congrArg (Prod.fst ∘ Subtype.val) h).symm.trans (C.picked_fst hhit)))]
  · rw [C.embed_free _ σ hhit i.2, C.embed_free β σ hhit i.2]

private theorem QuadCfg.monomial_max {m ℓ : ℕ} (C : QuadCfg m ℓ) (β : {p // p ∈ C.M} → Bool)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) C.M (C.embed β σ) = ∏ p : {x // x ∈ C.M}, bitVal (ZMod 2) (β p) := by
  classical
  rw [monomial, ← Finset.prod_attach, ← Finset.univ_eq_attach]
  exact Finset.prod_congr rfl fun p _ => by
    rw [C.embed_queried β σ ⟨p.val, p.property, rfl⟩ p.val.2, C.picked_eq _ p.property rfl,
      C.A.bit p.property]

private theorem QuadCfg.orbit_zero {m ℓ : ℕ} (C : QuadCfg m ℓ)
    {S : Finset (Fin m × Fin ℓ)} (hmax : #S ≤ #C.M) (hSM : S ≠ C.M)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    ∑ β : {x // x ∈ C.M} → Bool, monomial (ZMod 2) S (C.embed β σ) = 0 := by
  classical
  obtain ⟨q, hq, hqS⟩ := Finset.not_subset.mp fun h => hSM (eq_of_subset_of_card_le h hmax).symm
  exact Finset.sum_involution (s := univ) (g := fun β _ => Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩))
    (fun β _ => by rw [C.monomial_agrees hq hqS, CharTwo.add_self_eq_zero])
    (fun β _ _ h => by simpa using congrFun h ⟨q, hq⟩) (fun _ _ => mem_univ _)
    (fun β _ => funext fun x => by by_cases hx : x = ⟨q, hq⟩ <;> simp [hx, Function.update_of_ne])

private theorem QuadCfg.sum_embed_eq_one {m ℓ : ℕ} (C : QuadCfg m ℓ)
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} {support : Finset (Finset (Fin m × Fin ℓ))}
    (hsump : p = ∑ S ∈ support, monomial (ZMod 2) S) (hMmem : C.M ∈ support)
    (hmax : ∀ S ∈ support, #S ≤ #C.M) :
    ∑ β : {x // x ∈ C.M} → Bool, (fun σ => p (C.embed β σ)) = 1 := by
  classical
  funext σ
  simp only [hsump, Finset.sum_apply, Pi.one_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single C.M
    (fun S hS hSM => C.orbit_zero (hmax S hS) hSM σ) (fun h => absurd hMmem h)]
  simpa only [C.monomial_max] using sum_prod_bit_eq_one (ι := {x // x ∈ C.M})

/-- **Theorem 3.2**, in the explicit form proved in the report. For `ℓ ≥ 12` and
`k = ⌊2 ^ ℓ / (192 ℓ)⌋`, every semantic `ΣΠΣ` refutation of the bit pigeonhole formula has more
than `exp (k ^ 2 / m) / 4` distinct non-zero product terms. `m ≤ 2 ^ ℓ` is impossible: the formula
is then satisfiable. -/
theorem exp_div_four_lt_ncard_productTerms_bitPigeonhole {m ℓ : ℕ} (hℓ : 12 ≤ ℓ) {len : ℕ}
    {π : Fin len → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
            {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0})) :
    Real.exp (((2 ^ ℓ / (192 * ℓ) : ℕ) : ℝ) ^ 2 / m) / 4 < (productTerms π).ncard := by
  by_contra hle
  classical
  set k := 2 ^ ℓ / (192 * ℓ)
  have hlt : 192 * ℓ < 2 ^ ℓ := Nat.le_induction (by decide) (fun n hn ih => by
    have : 192 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn)
    rw [pow_succ]
    omega) ℓ hℓ
  have h4 : 4 * 2 ^ (ℓ - 2) = 2 ^ ℓ := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, show 2 + (ℓ - 2) = ℓ by omega]
  have hdiv : 192 * ℓ * k ≤ 2 ^ ℓ := Nat.mul_div_le (2 ^ ℓ) (192 * ℓ)
  let S := (finite_productTerms π).toFinset.filter fun g =>
    ∃ T : PiSigma (Fin m × Fin ℓ), T.eval = g ∧ 3 * ℓ * (k + 1) < T.rank
  have hw (g : {x // x ∈ S}) := (mem_filter.mp g.property).2
  obtain ⟨p, hp, hp0, hann⟩ := exists_pigeonLinear_annihilator
    (S.attach.image fun g => Classical.choose (hw g))
    (fun _ hf => (mem_image.mp hf).elim fun g ⟨_, h⟩ => h ▸ (Classical.choose_spec (hw g)).2)
    ((Nat.cast_le.mpr <| (Set.ncard_eq_toFinset_card _ (finite_productTerms π)).symm ▸
      (card_image_le.trans_eq card_attach).trans (card_filter_le _ _)).trans (not_lt.mp hle))
  have hder := cube_of_refutation (show k + 3 * ℓ * (k + 1) ≤ 4 * ℓ * (k + 1) by nlinarith)
    hπ (pigeonLinear_le_lowDegree m ℓ k hp) fun j T hT hbig =>
      have hmem : T.eval ∈ S := mem_filter.mpr ⟨(finite_productTerms π).mem_toFinset.mpr
        ⟨fun h0 => Nat.not_lt_zero _ (by rwa [PiSigma.rank, ite_eq_left h0] at hbig),
          j, T, hT, rfl⟩, T, rfl, hbig⟩
      by simpa only [(Classical.choose_spec (hw ⟨T.eval, hmem⟩)).1] using
        hann _ (mem_image.mpr ⟨⟨T.eval, hmem⟩, mem_attach _ _, rfl⟩)
  obtain ⟨support, hset, hsump⟩ := eq_sum_monomial_of_mem_pigeonLinear hp
  obtain ⟨M, hMmem, hmax⟩ := support.exists_max_image (fun S => #S)
    (Finset.ne_empty_iff_nonempty.1 fun hempty => hp0 (by simpa [hempty] using hsump))
  obtain ⟨A⟩ := exists_goodAddr (by omega)
    ((Nat.mul_le_mul_left 2 (hset M hMmem).2).trans (by nlinarith : 2 * k ≤ 2 ^ (ℓ - 2)))
  let C : QuadCfg m ℓ := ⟨by omega, M, (hset M hMmem).1, A⟩
  exact Nat.not_le.2 (by nlinarith : 2 * (3 * (4 * ℓ * (k + 1))) < 2 ^ (ℓ - 2)) <|
    two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole
      (m := m - #(M.image Prod.fst)) (ℓ := ℓ - 2) (e := 3 * (4 * ℓ * (k + 1))) (by omega) <|
      (C.sum_embed_eq_one hsump hMmem hmax) ▸
        Submodule.sum_mem (cubeDerivable (bitAxioms _ _) (3 * (4 * ℓ * (k + 1)))) fun β _ =>
          cubeDerivable_comp (C.embed β) (C.embed_trichotomy β) (fun _ hf => C.axiom_embed β hf)
            hder

end Cslib.Logic.PL.SemanticPC
