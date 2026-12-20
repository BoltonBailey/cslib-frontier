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

/-! ### Arithmetic -/

private theorem lt_pow_192 {ℓ : ℕ} (hℓ : 12 ≤ ℓ) : 192 * ℓ < 2 ^ ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h192 : 192 ≤ 2 ^ n := Nat.le_trans (by norm_num : 192 ≤ 2 ^ 12)
      (Nat.pow_le_pow_right (by decide) hn)
    calc
      192 * (n + 1) = 192 * n + 192 := by ring
      _ < 2 ^ n + 2 ^ n := Nat.add_lt_add_of_lt_of_le ih h192
      _ = 2 ^ (n + 1) := by rw [← two_mul, pow_succ, mul_comm]

private theorem six_mul_degree_lt {ℓ : ℕ} (hℓ : 12 ≤ ℓ) :
    let k := 2 ^ ℓ / (192 * ℓ)
    6 * (4 * ℓ * (k + 1)) < 2 ^ (ℓ - 2) := by
  intro k
  have hdiv : k * (192 * ℓ) ≤ 2 ^ ℓ := Nat.div_mul_le_self _ _
  have hlt : 192 * ℓ < 2 ^ ℓ := lt_pow_192 hℓ
  have h4 : 4 * 2 ^ (ℓ - 2) = 2 ^ ℓ := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]
    congr 1
    omega
  nlinarith

private theorem two_mul_k_le_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * (2 ^ ℓ / (192 * ℓ)) ≤ 2 ^ (ℓ - 2) := by
  set k := 2 ^ ℓ / (192 * ℓ)
  have hdiv : k * (192 * ℓ) ≤ 2 ^ ℓ := Nat.div_mul_le_self _ _
  have h4 : 4 * 2 ^ (ℓ - 2) = 2 ^ ℓ := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]
    congr 1
    omega
  nlinarith

private theorem rank_le_degree {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    k + 3 * ℓ * (k + 1) ≤ 4 * ℓ * (k + 1) := by
  nlinarith

/-! ### Pigeon-linear expansion -/

private theorem eq_sum_monomial_of_mem_pigeonLinear {m ℓ k : ℕ}
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ pigeonLinear m ℓ k) :
    ∃ s : Finset (Finset (Fin m × Fin ℓ)),
      (∀ S ∈ s, IsPigeonSet k S) ∧ p = ∑ S ∈ s, monomial (ZMod 2) S := by
  classical
  obtain ⟨l, hl, hcomb⟩ := (mem_span_image_iff_linearCombination (R := ZMod 2)
    (v := fun S : Finset (Fin m × Fin ℓ) => monomial (ZMod 2) S)
    (s := {S | IsPigeonSet k S})).1 hp
  rw [linearCombination_apply] at hcomb
  refine ⟨l.support, fun S hS => ?_, ?_⟩
  · rw [Finsupp.mem_supported] at hl
    exact hl hS
  · rw [← hcomb, sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [eq_one_of_ne_zero _ (mem_support_iff.mp hS), one_smul]

/-! ### Hole labels outside the quadrant -/

private def partner {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : Fin ℓ :=
  if a.val = 0 then ⟨1, hℓ⟩ else ⟨0, by omega⟩

private theorem partner_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : partner hℓ a ≠ a := by
  by_cases h : a.val = 0 <;> simp [partner, h, Fin.ext_iff, eq_comm]

private theorem partner_blocks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) {f : Fin ℓ → Bool}
    (hf : f (partner hℓ a) = true) :
    ¬ (f ⟨0, by omega⟩ = false ∧ f ⟨1, by omega⟩ = false) := by
  intro h
  unfold partner at hf
  split at hf <;> simp [hf] at h

private def quadrantBit {ℓ : ℕ} (extra : Fin (ℓ - 2) → Bool) (s : Fin ℓ) : Bool :=
  if h : s.val < 2 then false else extra ⟨s.val - 2, by
        have := s.isLt
        omega⟩

private theorem quadrantBit_lt {ℓ : ℕ} (extra : Fin (ℓ - 2) → Bool) {s : Fin ℓ}
    (hs : s.val < 2) : quadrantBit extra s = false := by
  simp [quadrantBit, hs]

private theorem quadrantBit_blocks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (extra : Fin (ℓ - 2) → Bool) :
    quadrantBit extra ⟨0, by omega⟩ = false ∧ quadrantBit extra ⟨1, by omega⟩ = false := by
  constructor <;> simp [quadrantBit]

private theorem quadrantBit_leftInverse {ℓ : ℕ} :
    Function.LeftInverse (fun a u => a ⟨u.val + 2, by
    have := u.isLt
    omega⟩)
      (quadrantBit : (Fin (ℓ - 2) → Bool) → Fin ℓ → Bool) := by
  intro extra
  funext u
  simp [quadrantBit]

private theorem quadrantBit_injective {ℓ : ℕ} :
    Function.Injective (quadrantBit : (Fin (ℓ - 2) → Bool) → Fin ℓ → Bool) :=
  quadrantBit_leftInverse.injective

/-- An address whose first two bits are `0` is the quadrant bitstring of its remaining bits. -/
private theorem eq_quadrantBit {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : Fin ℓ → Bool}
    (h0 : a ⟨0, by omega⟩ = false) (h1 : a ⟨1, by omega⟩ = false) :
    a = quadrantBit (fun u => a ⟨u.val + 2, by
    have := u.isLt
    omega⟩) := by
  funext s
  by_cases hs : s.val < 2
  · rw [quadrantBit_lt _ hs]
    obtain ⟨n, hn⟩ := s
    interval_cases n <;> simp [h0, h1]
  · rw [quadrantBit, dite_eq_right hs]
    congr 1
    ext
    simp only
    omega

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
  fn : {p // p ∈ M} → Bool → Fin ℓ → Bool
  bit : ∀ p b, fn p b p.val.2 = b
  partner_true : ∀ p b, fn p b (partner hℓ p.val.2) = true
  stable : ∀ p b s, s ≠ p.val.2 → fn p b s = fn p false s
  inj : ∀ p b q c, fn p b = fn q c → p = q ∧ b = c

private theorem exists_goodAddr {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hc : 2 * #M ≤ 2 ^ (ℓ - 2)) : Nonempty (GoodAddr hℓ M) := by
  classical
  induction M using Finset.induction with
  | empty =>
    exact ⟨⟨fun p => (notMem_empty _ p.property).elim, fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim, fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim⟩⟩
  | @insert r M hr ih =>
    obtain ⟨A⟩ := ih (by rw [card_insert_of_notMem hr] at hc; omega)
    let used : Finset (Fin ℓ → Bool) :=
      (univ : Finset ({p // p ∈ M} × Bool)).image fun x => A.fn x.1 x.2
    let openAt := univ.filter fun g : Fin ℓ → Bool => g r.2 = false ∧ g (partner hℓ r.2) = true
    let bad := used.image fun u => Function.update u r.2 false
    have hroom : #bad < #openAt := by
      have hused : #used ≤ 2 * #M := card_image_le.trans <| by
        rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
        omega
      rw [card_insert_of_notMem hr, Nat.mul_succ] at hc
      exact (card_image_le.trans hused).trans_lt ((card_openAt hℓ r.2).symm ▸ by omega)
    obtain ⟨f, hfO, hfB⟩ := Finset.exists_mem_notMem_of_card_lt_card hroom
    have hfA : f r.2 = false ∧ f (partner hℓ r.2) = true := (mem_filter.mp hfO).2
    have hfresh (b) : Function.update f r.2 b ∉ used := fun hmem =>
      hfB (mem_image.mpr ⟨Function.update f r.2 b, hmem, funext fun s => by
        by_cases hs : s = r.2 <;> simp [hs, hfA.1]⟩)
    let old (p : {p // p ∈ insert r M}) (h : p.val ≠ r) : {p // p ∈ M} :=
      ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩
    let fn' (p : {p // p ∈ insert r M}) (b : Bool) : Fin ℓ → Bool :=
      if h : p.val = r then Function.update f r.2 b else A.fn (old p h) b
    refine ⟨⟨fn', fun p b => ?_, fun p b => ?_, fun p b s hs => ?_, fun p b q c hEq => ?_⟩⟩
    · by_cases h : p.val = r
      · simp [fn', h, Function.update_self]
      · simpa [fn', h] using A.bit (old p h) b
    · by_cases h : p.val = r
      · simp [fn', h, Function.update_of_ne (partner_ne hℓ r.2), hfA.2]
      · simpa [fn', h] using A.partner_true (old p h) b
    · by_cases h : p.val = r
      · simp [fn', h, Function.update_of_ne (by simpa [h] using hs)]
      · simpa [fn', h] using A.stable (old p h) b s hs
    · by_cases hp : p.val = r <;> by_cases hq : q.val = r
      · exact ⟨Subtype.ext (hp.trans hq.symm), by
          simpa [fn', hp, hq, Function.update_self] using congrFun hEq r.2⟩
      · exact (hfresh b (mem_image.mpr ⟨(old q hq, c), mem_univ _, by
          simpa [fn', hp, hq] using hEq.symm⟩)).elim
      · exact (hfresh c (mem_image.mpr ⟨(old p hp, b), mem_univ _, by
          simpa [fn', hp, hq] using hEq⟩)).elim
      · have hold := A.inj (old p hp) b (old q hq) c (by simpa [fn', hp, hq] using hEq)
        exact ⟨Subtype.ext (by simpa [old] using congrArg Subtype.val hold.1), hold.2⟩

/-! ### The quadrant embedding -/

/-- Bundled data for a quadrant embedding fixing queried pigeons `M` outside the `00`-quadrant. -/
private structure QuadCfg (m ℓ : ℕ) where
  hℓ : 2 ≤ ℓ
  M : Finset (Fin m × Fin ℓ)
  hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ))
  A : GoodAddr hℓ M

private theorem QuadCfg.unique_hit {m ℓ : ℕ} (C : QuadCfg m ℓ) {i : Fin m}
    (h : ∃ p ∈ C.M, p.1 = i) : ∃! p, p ∈ C.M ∧ p.1 = i := by
  obtain ⟨p, hp, hp1⟩ := h
  exact ⟨p, ⟨hp, hp1⟩, fun _ ⟨hq, hq1⟩ => C.hM hq hp (hq1.trans hp1.symm)⟩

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

private noncomputable def QuadCfg.embed {m ℓ : ℕ} (C : QuadCfg m ℓ)
    (β : {p // p ∈ C.M} → Bool)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) (v : Fin m × Fin ℓ) : Bool :=
  if h : ∃ p ∈ C.M, p.1 = v.1 then
    C.A.fn (C.picked h) (β (C.picked h)) v.2
  else
    quadrantBit (fun u => σ (C.freeOrder.symm ⟨v.1, mem_compl.2 (by
      simpa [mem_image] using h)⟩, u)) v.2

private theorem QuadCfg.embed_queried {m ℓ : ℕ} (C : QuadCfg m ℓ) (β σ) {i : Fin m}
    (h : ∃ p ∈ C.M, p.1 = i) (s : Fin ℓ) :
    C.embed β σ (i, s) = C.A.fn (C.picked h) (β (C.picked h)) s := by
  simp [QuadCfg.embed, QuadCfg.picked, h]

private theorem QuadCfg.embed_free {m ℓ : ℕ} (C : QuadCfg m ℓ) (β σ) {i : Fin m}
    (h : ¬ ∃ p ∈ C.M, p.1 = i) (s : Fin ℓ) :
    C.embed β σ (i, s) =
      quadrantBit (fun u => σ (C.freeOrder.symm ⟨i, mem_compl.2 (by
        simpa [mem_image] using h)⟩, u)) s := by
  simp [QuadCfg.embed, h]

private theorem sum_prod_bit_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ β : ι → Bool, ∏ i, bitVal (ZMod 2) (β i) = 1 := by
  classical
  let f : (ι → Bool) → ZMod 2 := fun β => ∏ i, bitVal (ZMod 2) (β i)
  suffices ∑ β, f β = f (fun _ => true) by simpa [f, bitVal] using this
  refine Finset.sum_eq_single (fun _ => true) (fun β _ hβ => ?_) (fun h => absurd (mem_univ _) h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
  refine Finset.prod_eq_zero (mem_univ i) ?_
  cases hβi : β i <;> simp [bitVal, hβi] at hi ⊢

private noncomputable def bitAxioms (m ℓ : ℕ) : Set ((Fin m × Fin ℓ → Bool) → ZMod 2) :=
  evalCubeHom (Fin m × Fin ℓ) (ZMod 2) '' {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}

private theorem bitAxioms_degree {m ℓ : ℕ} {f : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hf : f ∈ bitAxioms m ℓ) : f ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) (2 * ℓ) := by
  obtain ⟨_, hp, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rw [lowDegree_eq_map_restrictTotalDegree]
  refine ⟨c.toBoolPoly (ZMod 2), (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_, rfl⟩
  obtain ⟨i, i', a, -, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  exact (Clause.totalDegree_toBoolPoly_le _).trans (by simp [CNF.length_bitHoleClause])

private theorem cube_of_refutation {m ℓ D k : ℕ}
    (hD : k + 3 * ℓ * (k + 1) ≤ D) {t : ℕ}
    {π : Fin t → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' bitAxioms m ℓ)
      (fun j => {x | (π j).eval x = 0}))
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) k)
    (hann : ∀ j, ∀ T ∈ π j, 3 * ℓ * (k + 1) < T.rank → T.eval * p = 0) :
    p ∈ cubeDerivable (bitAxioms m ℓ) (3 * D) := by
  have hmul := mem_cubeDerivableModulo_of_mul_lines (I := ⊥) (Ω := Set.univ)
    (fun _ _ => Set.mem_univ _) (d₀ := 2 * ℓ) (d := 3 * ℓ * (k + 1))
    (fun g hg => ⟨g, bitAxioms_degree hg, by simp⟩) hp
    (fun j => ⟨lowDegree_mono (by omega)
      (mul_eval_mem_lowDegree hp (π j) fun T hT hr => hann j T hT hr), by simp⟩)
    (Set.image_image _ _ _ ▸ hπ.preimage
      (Subtype.val : ↥(Set.univ : Set (Fin m × Fin ℓ → Bool)) → _))
  exact cubeDerivable_mono subset_rfl
    (show 3 * (k + max (2 * ℓ) (3 * ℓ * (k + 1))) ≤ 3 * D by
      rw [max_eq_right (by nlinarith : 2 * ℓ ≤ 3 * ℓ * (k + 1))]
      omega)
    (by simpa using hmul)

private theorem QuadCfg.embed_trichotomy {m ℓ : ℕ} (C : QuadCfg m ℓ)
    (β : {p // p ∈ C.M} → Bool) (v : Fin m × Fin ℓ) :
    (fun σ => bitVal (ZMod 2) (C.embed β σ v)) = 0 ∨
      (fun σ => bitVal (ZMod 2) (C.embed β σ v)) = 1 ∨
      ∃ u, ∀ σ, bitVal (ZMod 2) (C.embed β σ v) = bitVal (ZMod 2) (σ u) := by
  classical
  by_cases h : ∃ p ∈ C.M, p.1 = v.1
  · match hbit : C.A.fn (C.picked h) (β (C.picked h)) v.2 with
    | false => exact Or.inl (funext fun σ => by simp [C.embed_queried β σ h, hbit])
    | true => exact Or.inr (Or.inl (funext fun σ => by simp [C.embed_queried β σ h, hbit]))
  · by_cases hs : v.2.val < 2
    · exact Or.inl (funext fun σ => by simp [C.embed_free β σ h, quadrantBit_lt _ hs])
    · refine Or.inr (Or.inr ⟨(C.freeOrder.symm ⟨v.1, mem_compl.2 (by simpa [mem_image] using h)⟩,
        ⟨v.2.val - 2, by have := v.2.isLt; omega⟩), fun σ => ?_⟩)
      simp [C.embed_free β σ h, quadrantBit, hs]

private theorem eval_hole {m ℓ : ℕ} (i i' : Fin m) (a : Fin ℓ → Bool)
    (x : Fin m × Fin ℓ → Bool) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) x =
      if (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a then 1 else 0 := by
  rw [evalCubeHom_apply, Clause.eval_toBoolPoly]
  simp only [CNF.eval_bitHoleClause]
  by_cases h : (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a <;> simp [h]

private theorem QuadCfg.embed_not_quadrant {m ℓ : ℕ} (C : QuadCfg m ℓ) (β σ) {i : Fin m}
    (hi : ∃ p ∈ C.M, p.1 = i) :
    ¬ (C.embed β σ (i, ⟨0, by have := C.hℓ; omega⟩) = false ∧
        C.embed β σ (i, ⟨1, by have := C.hℓ; omega⟩) = false) := by
  have hrow : (fun s => C.embed β σ (i, s)) = C.A.fn (C.picked hi) (β (C.picked hi)) :=
    funext fun s => C.embed_queried β σ hi s
  have hblock := partner_blocks C.hℓ (C.picked hi).val.2
    (C.A.partner_true (C.picked hi) (β (C.picked hi)))
  simpa [← hrow] using hblock

private theorem QuadCfg.embed_is_quadrant {m ℓ : ℕ} (C : QuadCfg m ℓ) (β σ) {i : Fin m}
    (hi : ¬ ∃ p ∈ C.M, p.1 = i) :
    C.embed β σ (i, ⟨0, by have := C.hℓ; omega⟩) = false ∧
      C.embed β σ (i, ⟨1, by have := C.hℓ; omega⟩) = false := by
  simp only [C.embed_free β σ hi]
  exact quadrantBit_blocks C.hℓ _

private theorem QuadCfg.axiom_embed {m ℓ : ℕ} (C : QuadCfg m ℓ) (β : {p // p ∈ C.M} → Bool)
    {f : (Fin m × Fin ℓ → Bool) → ZMod 2} (hf : f ∈ bitAxioms m ℓ) :
    (fun σ => f (C.embed β σ)) = 0 ∨
      (fun σ => f (C.embed β σ)) ∈ bitAxioms (m - #(C.M.image Prod.fst)) (ℓ - 2) := by
  classical
  have hℓ := C.hℓ
  obtain ⟨_, hpoly, rfl⟩ := hf
  obtain ⟨_, hc, rfl⟩ := List.mem_map.1 hpoly
  obtain ⟨i, i', a, hlt, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  have hne_zero (hne : ∀ σ, (fun t => C.embed β σ (i, t)) ≠ fun t => C.embed β σ (i', t)) :
      (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (C.embed β σ)) = 0 := funext fun σ => by
    rw [Pi.zero_apply, eval_hole, ite_eq_right_iff]
    exact fun h => (hne σ (h.1.trans h.2.symm)).elim
  have hmix {u v : Fin m} (hu : ∃ p ∈ C.M, p.1 = u) (hv : ¬ ∃ p ∈ C.M, p.1 = v) (σ)
      (hrows : (fun t => C.embed β σ (u, t)) = fun t => C.embed β σ (v, t)) : False :=
    have hf := C.embed_is_quadrant β σ hv
    C.embed_not_quadrant β σ hu ⟨(congrFun hrows _).trans hf.1, (congrFun hrows _).trans hf.2⟩
  by_cases hi : ∃ p ∈ C.M, p.1 = i <;> by_cases hi' : ∃ p ∈ C.M, p.1 = i'
  · refine Or.inl (hne_zero fun σ hrows => hlt.ne ?_)
    have heq : C.A.fn (C.picked hi) (β (C.picked hi)) =
        C.A.fn (C.picked hi') (β (C.picked hi')) := funext fun s => by
      rw [← C.embed_queried β σ hi s, ← C.embed_queried β σ hi' s]
      exact congrFun hrows s
    exact (C.picked_fst hi).symm.trans
      ((congrArg (Prod.fst ∘ Subtype.val) (C.A.inj _ _ _ _ heq).1).trans (C.picked_fst hi'))
  · exact Or.inl (hne_zero fun σ hrows => hmix hi hi' σ hrows)
  · exact Or.inl (hne_zero fun σ hrows => hmix hi' hi σ hrows.symm)
  · by_cases ha : a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = false
    · right
      let j := C.freeOrder.symm ⟨i, mem_compl.2 (by simpa [mem_image] using hi)⟩
      let j' := C.freeOrder.symm ⟨i', mem_compl.2 (by simpa [mem_image] using hi')⟩
      let tail : Fin (ℓ - 2) → Bool := fun u => a ⟨u.val + 2, by have := u.isLt; omega⟩
      have hrow_eq {r : Fin m} (hr : ¬ ∃ p ∈ C.M, p.1 = r) (σ) :
          (fun s => C.embed β σ (r, s)) = a ↔
            (fun u => σ (C.freeOrder.symm ⟨r, mem_compl.2 (by simpa [mem_image] using hr)⟩, u)) =
              tail := by
        rw [funext fun s => C.embed_free β σ hr s]
        nth_rw 1 [eq_quadrantBit hℓ ha.1 ha.2]
        exact quadrantBit_injective.eq_iff
      refine ⟨(CNF.bitHoleClause j j' tail).toBoolPoly (ZMod 2), List.mem_map.mpr ⟨_,
        CNF.mem_bitPigeonhole.2 ⟨j, j', tail, C.freeOrder.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hlt),
          rfl⟩, rfl⟩, funext fun σ => ?_⟩
      rw [eval_hole, eval_hole]
      congr 1
      rw [hrow_eq hi σ, hrow_eq hi' σ]
    · refine Or.inl (funext fun σ => ?_)
      rw [Pi.zero_apply, eval_hole, ite_eq_right_iff]
      intro ⟨hrow, _⟩
      have hq := C.embed_is_quadrant β σ hi
      exact (ha ⟨by simpa [← hrow] using hq.1, by simpa [← hrow] using hq.2⟩).elim

private theorem QuadCfg.monomial_agrees {m ℓ : ℕ} (C : QuadCfg m ℓ)
    {S : Finset (Fin m × Fin ℓ)} {q : Fin m × Fin ℓ} (hq : q ∈ C.M) (hqS : q ∉ S)
    (β : {p // p ∈ C.M} → Bool)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) S (C.embed (Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)) σ) =
      monomial (ZMod 2) S (C.embed β σ) := by
  classical
  simp only [monomial]
  refine Finset.prod_congr rfl fun i hi => ?_
  by_cases hhit : ∃ p ∈ C.M, p.1 = i.1
  · rw [C.embed_queried _ σ hhit i.2, C.embed_queried β σ hhit i.2]
    by_cases hqfst : q.1 = i.1
    · have hsub := C.picked_eq hhit hq hqfst
      have hbitne : i.2 ≠ q.2 := fun hs => hqS ((Prod.ext hqfst.symm hs) ▸ hi)
      rw [hsub, Function.update_self, C.A.stable ⟨q, hq⟩ (!β ⟨q, hq⟩) i.2 hbitne,
        C.A.stable ⟨q, hq⟩ (β ⟨q, hq⟩) i.2 hbitne]
    · have hne : C.picked hhit ≠ ⟨q, hq⟩ := fun h =>
        hqfst ((congrArg (Prod.fst ∘ Subtype.val) h).symm.trans (C.picked_fst hhit))
      simp [Function.update_of_ne hne]
  · rw [C.embed_free _ σ hhit i.2, C.embed_free β σ hhit i.2]

private theorem QuadCfg.monomial_max {m ℓ : ℕ} (C : QuadCfg m ℓ) (β : {p // p ∈ C.M} → Bool)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) C.M (C.embed β σ) = ∏ p : {x // x ∈ C.M}, bitVal (ZMod 2) (β p) := by
  classical
  rw [monomial, ← Finset.prod_attach, ← Finset.univ_eq_attach]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hhit : ∃ q ∈ C.M, q.1 = p.val.1 := ⟨p.val, p.property, rfl⟩
  rw [C.embed_queried β σ hhit p.val.2, C.picked_eq hhit p.property rfl, C.A.bit]

private theorem QuadCfg.orbit_zero {m ℓ : ℕ} (C : QuadCfg m ℓ)
    {S : Finset (Fin m × Fin ℓ)} (hmax : #S ≤ #C.M) (hSM : S ≠ C.M)
    (σ : Fin (m - #(C.M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    ∑ β : {x // x ∈ C.M} → Bool, monomial (ZMod 2) S (C.embed β σ) = 0 := by
  classical
  obtain ⟨q, hq, hqS⟩ : ∃ q ∈ C.M, q ∉ S := by
    by_contra! h
    exact hSM (eq_of_subset_of_card_le h hmax).symm
  let g : ({x // x ∈ C.M} → Bool) → ({x // x ∈ C.M} → Bool) :=
    fun β => Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)
  refine Finset.sum_involution (s := univ) (g := fun β _ => g β)
    (fun β _ => by rw [C.monomial_agrees hq hqS]; exact CharTwo.add_self_eq_zero _)
    (fun β _ _ h => by have := congrFun h ⟨q, hq⟩; simp [g, Function.update_self] at this)
    (fun _ _ => mem_univ _)
    (fun β _ => by ext x; by_cases hx : x = ⟨q, hq⟩ <;> simp [g, hx, Function.update_of_ne])

private theorem QuadCfg.sum_embed_eq_one {m ℓ : ℕ} (C : QuadCfg m ℓ)
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} {support : Finset (Finset (Fin m × Fin ℓ))}
    (hsump : p = ∑ S ∈ support, monomial (ZMod 2) S) (hMmem : C.M ∈ support)
    (hmax : ∀ S ∈ support, #S ≤ #C.M) :
    ∑ β : {x // x ∈ C.M} → Bool, (fun σ => p (C.embed β σ)) = 1 := by
  classical
  funext σ
  rw [hsump]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm,
    Finset.sum_eq_single C.M (fun S hS hSM => C.orbit_zero (hmax S hS) hSM σ)
      (fun h => absurd hMmem h)]
  simp only [C.monomial_max]
  simpa using sum_prod_bit_eq_one (ι := {x // x ∈ C.M})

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
  set D := 4 * ℓ * (k + 1)
  let S := (finite_productTerms π).toFinset.filter fun g =>
    ∃ T : PiSigma (Fin m × Fin ℓ), T.eval = g ∧ 3 * ℓ * (k + 1) < T.rank
  have hw (g : {x // x ∈ S}) :
      ∃ T : PiSigma (Fin m × Fin ℓ), T.eval = ↑g ∧ 3 * ℓ * (k + 1) < T.rank :=
    (mem_filter.mp g.property).2
  let circuits := S.attach.image fun g => Classical.choose (hw g)
  have hrank : ∀ f ∈ circuits, 3 * ℓ * (k + 1) < f.rank := fun f hf => by
    obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact (Classical.choose_spec (hw g)).2
  have hcard : (#circuits : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4 := by
    have hN : #circuits ≤ (productTerms π).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (finite_productTerms π)]
      exact ((card_image_le : #circuits ≤ #S.attach).trans_eq card_attach).trans
        (card_filter_le _ _)
    exact (Nat.cast_le.mpr hN).trans (not_lt.mp hle)
  obtain ⟨p, hp, hp0, hann⟩ := exists_pigeonLinear_annihilator circuits hrank hcard
  have hder := cube_of_refutation (rank_le_degree (by omega))
    (by simpa [bitAxioms] using hπ) (pigeonLinear_le_lowDegree m ℓ k hp) fun j T hT hbig => by
      have hmem : T.eval ∈ S := mem_filter.mpr
        ⟨(finite_productTerms π).mem_toFinset.mpr ⟨fun h0 => by
            rw [PiSigma.rank, ite_eq_left h0] at hbig
            omega, j, T, hT, rfl⟩, T, rfl, hbig⟩
      rw [← show (Classical.choose (hw ⟨T.eval, hmem⟩)).eval = T.eval from
        (Classical.choose_spec (hw ⟨T.eval, hmem⟩)).1]
      exact hann _ (mem_image.mpr ⟨⟨T.eval, hmem⟩, mem_attach _ _, rfl⟩)
  obtain ⟨support, hset, hsump⟩ := eq_sum_monomial_of_mem_pigeonLinear hp
  obtain ⟨M, hMmem, hmax⟩ := support.exists_max_image (fun S => #S)
    (Finset.ne_empty_iff_nonempty.1 fun hempty => hp0 (by simpa [hempty] using hsump))
  obtain ⟨A⟩ := exists_goodAddr (by omega)
    ((Nat.mul_le_mul_left 2 (hset M hMmem).2).trans (two_mul_k_le_pow (by omega)))
  let C : QuadCfg m ℓ := ⟨by omega, M, (hset M hMmem).1, A⟩
  have hone : (1 : (Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) → ZMod 2) ∈
      cubeDerivable (bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)) (3 * D) := by
    rw [← C.sum_embed_eq_one hsump hMmem hmax]
    exact Submodule.sum_mem _ fun β _ =>
      cubeDerivable_comp (C.embed β) (C.embed_trichotomy β) (fun _ hf => C.axiom_embed β hf) hder
  have hbound := two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole
    (m := m - #(M.image Prod.fst)) (ℓ := ℓ - 2) (e := 3 * D)
    (by omega) (by simpa [bitAxioms] using hone)
  have hsix : 6 * D < 2 ^ (ℓ - 2) := six_mul_degree_lt hℓ
  omega

end Cslib.Logic.PL.SemanticPC
