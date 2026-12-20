/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Single
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Dyadic worst-case zero-retry bidirectional simulation

Multi-limb dyadic simulation (`multi_execRandBounded_two_pow_core`) and bidirectional worst-case
zero-retry lifting (`compileCodeRand_execRandBounded_two_pow`) supporting unrestricted draws when
`w₁ ≤ w₂` and dyadic draws when `w₂ < w₁`.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_execRandBounded_two_pow`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open scoped ENNReal

private structure MultiTwoPowPost (r d base S w₁ w₂ F K slack : ℕ) (tailMem baseMem : ℕ → ℕ)
    (m₀ : ProbComp (Data r × ℕ)) (m' : ProbComp (Data (multiRegs r d) × ℕ)) : Prop where
  trace : ∀ z' q', HasTrace m' z' q' →
    ∃ z q, HasTrace m₀ z q ∧
      (MultiRel r d base S w₁ w₂ z.1 z'.1 ∧ (∀ j, S ≤ j → z.1.mem j = tailMem j) ∧
        ∀ j < base, z'.1.mem j = baseMem j) ∧
      (z'.2 + slack ≤ F * z.2 ∧ q' ≤ K * q)
  dist : (Prod.fst <$> m').eval.map (decodeMultiData r d base S w₁ w₂ tailMem) =
    (Prod.fst <$> m₀).eval

private structure BindPairRel {α : Type} (m₁ : ProbComp (α × ℕ)) (m₂ : α → ProbComp (α × ℕ))
    (extra : ℕ) (z' : α × ℕ) (q' : ℕ) (z₁ z₂ : α × ℕ) (q₁ q₂ : ℕ) : Prop where
  h₁ : HasTrace m₁ z₁ q₁
  h₂ : HasTrace (m₂ z₁.1) z₂ q₂
  hz : z' = (z₂.1, z₁.2 + z₂.2 + extra)
  hq : q' = q₁ + q₂

private theorem hasTrace_bind_pair_mp {α : Type} {m₁ : ProbComp (α × ℕ)} {m₂ : α → ProbComp (α × ℕ)}
    {extra : ℕ} {z' : α × ℕ} {q' : ℕ}
    (h : HasTrace (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra)) z' q') :
    ∃ z₁ z₂ q₁ q₂, BindPairRel m₁ m₂ extra z' q' z₁ z₂ q₁ q₂ := by
  obtain ⟨z₁', q₁', _, h1, hrest⟩ := hasTrace_bind_iff.mp h
  obtain ⟨hrest, rfl⟩ := hrest
  obtain ⟨z₂', q₂, _, h2, hp⟩ := hasTrace_bind_iff.mp hrest
  obtain ⟨hp, rfl⟩ := hp
  cases hp
  exact ⟨z₁', z₂', q₁', q₂, ⟨h1, h2, rfl, rfl⟩⟩

private theorem hasTrace_pure_seq_mp {α : Type} {a : α × ℕ} {m₂ : ProbComp (α × ℕ)}
    {z' : α × ℕ} {q' : ℕ}
    (h : HasTrace (pure a >>= fun z₁ => m₂ >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)) z' q') :
    ∃ z₂', HasTrace m₂ z₂' q' ∧ z' = (z₂'.1, a.2 + z₂'.2) := by
  rw [pure_bind, hasTrace_bind_iff] at h
  obtain ⟨z₂', _, _, h2, hrest⟩ := h
  rcases hrest with ⟨⟨⟩, rfl⟩
  exact ⟨z₂', by simpa using h2, rfl⟩

private theorem multi_two_pow_prepend_cond {r d base S w₁ w₂ L F K : ℕ} {tailMem : ℕ → ℕ}
    {cond : Cond r} {body : Code .exact (multiRegs r d)} {src : Data r}
    {tgt : Data (multiRegs r d)} {m : ProbComp (Data r × ℕ)} (hw₂ : 2 ≤ w₂)
    (hpos : ∀ z ∈ m.support, 1 ≤ z.2)
    (hrel : MultiRel r d base S w₁ w₂ src tgt)
    (hinner : ∀ yc, MultiRel r d base S w₁ w₂ src yc → MultiLoopSynced r d cond src yc →
      ∃ m', ExecRandBounded w₂ L body yc m' ∧
        MultiTwoPowPost r d base S w₁ w₂ F K (6 * d + 5) tailMem yc.mem m m') :
    ∃ m', ExecRandBounded w₂ L (.seq (compileCondMulti r d cond) body) tgt m' ∧
      MultiTwoPowPost r d base S w₁ w₂ F K 0 tailMem tgt.mem m m' := by
  obtain ⟨yc, hyc, hryc, hrestC⟩ := compileCondMulti_execBounded (L := L) (by omega) cond hrel
  obtain ⟨nc, hnc, hec⟩ := hyc
  obtain ⟨hmyc, hone, _, hcond⟩ := hrestC
  obtain ⟨m', hm', hp⟩ := hinner yc hryc ⟨hone, hcond⟩
  have hseq := ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact hec) (m₂ := fun _ => m')
      fun u hu => by
    supp_cases hu
    exact hm'
  refine ⟨_, hseq, fun z' q' htr => ?_, ?_⟩
  · obtain ⟨z₀', h2, rfl⟩ := hasTrace_pure_seq_mp htr
    obtain ⟨z, q, hzt, hrelz, hbd⟩ := hp.trace z₀' q' h2
    obtain ⟨hzr, hztail, hzm⟩ := hrelz
    have _ := hpos z hzt.mem_support
    exact ⟨z, q, hzt, ⟨hzr, hztail, fun j hj => (hzm j hj).trans (congrFun hmyc j)⟩,
      ⟨by grind [hbd.1], hbd.2⟩⟩
  · simpa [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind] using hp.dist

private theorem multiTwoPow_branch {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (takePos : Bool) (cond : Cond r) (pos neg : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {mb : ProbComp (Data r × ℕ)}
    (hc : if takePos then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (ih : ∀ yc, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x yc →
      ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
            (if takePos then pos else neg)) yc m' ∧
        MultiTwoPowPost r (3 * oversampleCap C a) base S w₁ w₂
          (randMultiFirstTryFactor C a maxBits) (oversampleDigits (3 * C) a) 0 tailMem yc.mem
          mb m') :
    let step := if takePos then 1 else 2
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
          (.branch cond pos neg)) tgt m' ∧
      MultiTwoPowPost r (3 * oversampleCap C a) base S w₁ w₂
        (randMultiFirstTryFactor C a maxBits) (oversampleDigits (3 * C) a) 0 tailMem tgt.mem
        ((fun z => (z.1, z.2 + step)) <$> mb) m' := by
  let D := 3 * oversampleCap C a
  have hFcond : 6 * D + 7 ≤ randMultiFirstTryFactor C a maxBits :=
    randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨yc, hyc, hryc, hrestC⟩ :=
    compileCondMulti_execBounded (L := base + packedWords S w₁ w₂) (by omega) cond hrel
  obtain ⟨nc, hnc, hec⟩ := hyc
  obtain ⟨hmyc, hone, _, hcond⟩ := hrestC
  obtain ⟨m', hm', hp⟩ := ih yc hryc
  let step : ℕ := if takePos then 1 else 2
  have hbr : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a)
        (.branch cond pos neg)) tgt
      (pure (yc, nc) >>= fun z₁ => ((fun z => (z.1, z.2 + step)) <$> m') >>= fun z₂ =>
        pure (z₂.1, z₁.2 + z₂.2)) := by
    rw [compileCodeMultiWithRand_branch]
    refine ExecRandBounded.seq (m₂ := fun _ => (fun z => (z.1, z.2 + step)) <$> m')
      (ExecRandBounded.of_execBoundedExact hec) fun _ hu => ?_
    supp_cases hu
    cases takePos with
    | true =>
      dsimp only [↓reduceIte, step] at hc hm' ⊢
      exact hm'.branch_pos (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (neg := compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) neg)
        (by simp [Cond.Holds, D, hone, hcond.mpr hc])
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte, step] at hc hm' ⊢
      exact hm'.branch_neg (cond := .eq (multiCondReg r D) (multiOneReg r D))
        (pos := compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) pos)
        (by simp [Cond.Holds, D, hone, mt hcond.mp hc])
  refine ⟨_, hbr, fun _ _ htr => ?_, by
    simpa only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def] using hp.dist⟩
  obtain ⟨_, h2, rfl⟩ := hasTrace_pure_seq_mp htr
  obtain ⟨w', htw', rfl⟩ := hasTrace_map_iff.mp h2
  obtain ⟨z, q, hzt, hrelz, hbd⟩ := hp.trace w' _ htw'
  obtain ⟨hzr, hztail, hzm⟩ := hrelz
  have hs : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
  exact ⟨(z.1, z.2 + step), q, hasTrace_map_iff.mpr ⟨z, hzt, rfl⟩,
    ⟨hzr, hztail, fun j hj => (hzm j hj).trans (congrFun hmyc j)⟩,
    ⟨by
        have hs' := hbd.1
        dsimp only [D] at hFcond
        nlinarith,
      hbd.2⟩⟩

private theorem multiTwoPow_loopExit {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then cond.Holds x else ¬cond.Holds x)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt) :
    let D := 3 * oversampleCap C a
    let k : ℕ := if isU then 1 else 2
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (multiLoopCode C a isU cond body) tgt m' ∧
      MultiTwoPowPost r D base S w₁ w₂ (randMultiFirstTryFactor C a maxBits)
        (oversampleDigits (3 * C) a) (6 * D + 5) tailMem tgt.mem (pure (x, k)) m' := by
  have hFcond := randMultiFirstTryFactor_ge_cond C a maxBits
  obtain ⟨hone, hcond⟩ := hsy
  refine ⟨pure (tgt, if isU then 1 else 2), ?_, fun _ _ htr => by
      cases htr
      exact ⟨(x, if isU then 1 else 2), 0, .pure _, ⟨hrel, htail, fun _ _ => rfl⟩,
        ⟨by cases isU <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith [hFcond],
          by omega⟩⟩,
    by simp [decodeMulti_eq hrel htail]⟩
  cases isU
  · exact ExecRandBounded.loop_exit (fun he => mt hcond.mp hc (he.trans hone))
  · exact ExecRandBounded.loopUntil_exit ((hcond.mpr hc).trans hone.symm)

private theorem multiTwoPow_bodyCond {isExact : Bool} {C a r base S w₁ w₂ F K : ℕ}
    (hw₂ : 2 ≤ w₂) (cond : Cond r) (body : Code (wordBasis isExact) r) {tailMem : ℕ → ℕ}
    {x : Data r} {m₁ : ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (h₁ : ExecRandBounded w₁ S body x m₁) {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    {mb' : ProbComp (Data (multiRegs r (3 * oversampleCap C a)) × ℕ)}
    (hmb' : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt mb')
    (hpb : MultiTwoPowPost r (3 * oversampleCap C a) base S w₁ w₂ F K 0 tailMem tgt.mem m₁ mb') :
    let D := 3 * oversampleCap C a
    ∃ mbc, ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (.seq (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body)
          (compileCondMulti r D cond)) tgt mbc ∧
      (∀ u qu, HasTrace mbc u qu →
        ∃ z₁ q₁, HasTrace m₁ z₁ q₁ ∧
          (MultiRel r D base S w₁ w₂ z₁.1 u.1 ∧ MultiLoopSynced r D cond z₁.1 u.1 ∧
            (∀ j, S ≤ j → z₁.1.mem j = tailMem j) ∧ ∀ j < base, u.1.mem j = tgt.mem j) ∧
          (u.2 ≤ F * z₁.2 + (6 * D + 5) ∧ qu ≤ K * q₁)) ∧
      (Prod.fst <$> mbc).eval.map (decodeMultiData r D base S w₁ w₂ tailMem) =
        (Prod.fst <$> m₁).eval := by
  let D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  obtain ⟨addC, haddC⟩ := traceSim_bind_pick (decodeMultiData r D base S w₁ w₂ tailMem)
    (fun z u => z ∈ m₁.support ∧ MultiRel r D base S w₁ w₂ z.1 u)
    (fun s u (p : ProbComp (Data (multiRegs r D) × ℕ)) => ∃ y t, p = pure (y, t) ∧
      (t ≤ 6 * D + 5 ∧ ExecBoundedExact w₂ L (compileCondMulti r D cond) u y t) ∧
      MultiRel r D base S w₁ w₂ s y ∧ y.mem = u.mem ∧ MultiLoopSynced r D cond s y)
    (fun z u hzu => (decodeMulti_eq hzu.2 (tailOf z hzu.1)).symm)
    (fun z u hzu =>
      let ⟨y, hy, hry, hrest⟩ := compileCondMulti_execBounded (L := L) (by omega) cond hzu.2
      let ⟨t, ht, hex⟩ := hy
      let ⟨hym, hone, _, hcd⟩ := hrest
      ⟨pure (y, t), y, t, rfl, ⟨ht, hex⟩, hry, hym, hone, hcd⟩)
    (fun u => pure (u, 0))
  refine ⟨mb' >>= fun z₁ => addC z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2),
    ExecRandBounded.seq hmb' (m₂ := addC) fun u hu => by
      obtain ⟨qb, hqb⟩ := exists_hasTrace_of_mem_support hu
      obtain ⟨z, _, hzt, hrelz, -⟩ := hpb.trace u qb hqb
      obtain ⟨_, _, hp, hce, -⟩ := haddC z u.1 ⟨hzt.mem_support, hrelz.1⟩
      rw [hp]
      exact ExecRandBounded.of_execBoundedExact hce.2,
    fun u qu htu => by
      obtain ⟨z₁, _, q₁, _, hbp⟩ := hasTrace_bind_pair_mp (extra := 0) htu
      obtain ⟨z, q, hzt, hrelz, hbd⟩ := hpb.trace z₁ q₁ hbp.h₁
      obtain ⟨hzr, hztail, hzm⟩ := hrelz
      obtain ⟨y, t, hpe, hce, hrestC⟩ := haddC z z₁.1 ⟨hzt.mem_support, hzr⟩
      obtain ⟨hry, hym, hsy⟩ := hrestC
      have huc : HasTrace (pure (y, t)) _ _ := hpe ▸ hbp.h₂
      cases huc
      rw [hbp.hz, hbp.hq]
      exact ⟨z, q, hzt, ⟨hry, hsy, hztail,
        fun j hj => (congrFun hym j).trans (hzm j hj)⟩,
        ⟨by grind [hbd.1, hce.1], by grind [hbd.2]⟩⟩, ?_⟩
  rw [← hpb.dist]
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ub hub => ?_
  obtain ⟨qb, hqb⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hub)
  obtain ⟨z, _, hzt, hrelz, -⟩ := hpb.trace ub qb hqb
  obtain ⟨hzr, hztail, -⟩ := hrelz
  obtain ⟨y, t, hpe, _, hrestC⟩ := haddC z ub.1 ⟨hzt.mem_support, hzr⟩
  simp only [hpe, ProbComp.eval_pure, PMF.pure_bind, Function.comp_apply]
  exact congrArg PMF.pure
    ((decodeMulti_eq hrestC.1 hztail).trans (decodeMulti_eq hzr hztail).symm)

private theorem multiTwoPow_loopIter {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (isU : Bool) (cond : Cond r) (body : Code (wordBasis isExact) r)
    {tailMem : ℕ → ℕ} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    (hc : if isU then ¬cond.Holds x else cond.Holds x) (h₁ : ExecRandBounded w₁ S body x m₁)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    (_ : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hsy : MultiLoopSynced r (3 * oversampleCap C a) cond x tgt)
    (ihb : ∃ mb', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) body) tgt mb' ∧
      MultiTwoPowPost r (3 * oversampleCap C a) base S w₁ w₂
        (randMultiFirstTryFactor C a maxBits) (oversampleDigits (3 * C) a) 0 tailMem tgt.mem m₁ mb')
    (ihl : ∀ z₁ ∈ m₁.support, ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 u →
      MultiLoopSynced r (3 * oversampleCap C a) cond z₁.1 u →
      ∃ m₂', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
          (multiLoopCode C a isU cond body) u m₂' ∧
        MultiTwoPowPost r (3 * oversampleCap C a) base S w₁ w₂
          (randMultiFirstTryFactor C a maxBits) (oversampleDigits (3 * C) a)
          (6 * (3 * oversampleCap C a) + 5) tailMem u.mem (m₂ z₁.1) m₂') :
    let D := 3 * oversampleCap C a
    let mL := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2)
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (multiLoopCode C a isU cond body) tgt m' ∧
      MultiTwoPowPost r D base S w₁ w₂ (randMultiFirstTryFactor C a maxBits)
        (oversampleDigits (3 * C) a) (6 * D + 5) tailMem tgt.mem mL m' := by
  let D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  set F := randMultiFirstTryFactor C a maxBits
  set K := oversampleDigits (3 * C) a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  have hFcond : 6 * D + 7 ≤ F := randMultiFirstTryFactor_ge_cond C a maxBits
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  obtain ⟨mb', hmb', hpb⟩ := ihb
  obtain ⟨mbc, hmbc, hstep_sup, hbc_map⟩ := multiTwoPow_bodyCond hw₂ cond body htail h₁ hmb' hpb
  obtain ⟨pick, hpick⟩ := traceSim_bind_pick dec
    (fun z u => z ∈ m₁.support ∧ MultiRel r D base S w₁ w₂ z.1 u ∧
      MultiLoopSynced r D cond z.1 u)
    (fun s u p => ExecRandBounded w₂ L (multiLoopCode C a isU cond body) u p ∧
      MultiTwoPowPost r D base S w₁ w₂ F K (6 * D + 5) tailMem u.mem (m₂ s) p)
    (fun z u hzu => (decodeMulti_eq hzu.2.1 (tailOf z hzu.1)).symm)
    (fun z u hzu => ihl z hzu.1 u hzu.2.1 hzu.2.2)
    (fun u => pure (u, 0))
  have hpk (u : Data (multiRegs r D)) {z₁ : Data r × ℕ} (hz₁ : z₁ ∈ m₁.support)
      (hru : MultiRel r D base S w₁ w₂ z₁.1 u) (hsy' : MultiLoopSynced r D cond z₁.1 u) :=
    hpick z₁ u ⟨hz₁, hru, hsy'⟩
  have hcont : ∀ u ∈ mbc.support,
      ExecRandBounded w₂ L (multiLoopCode C a isU cond body) u.1 (pick u.1) := fun u hu => by
    obtain ⟨qu, hqu⟩ := exists_hasTrace_of_mem_support hu
    obtain ⟨_, _, hzt, hrel, -⟩ := hstep_sup u qu hqu
    obtain ⟨hzr, hsy', -, -⟩ := hrel
    exact (hpk u.1 hzt.mem_support hzr hsy').1
  refine ⟨mbc >>= fun z₁ => pick z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + 2), by
      cases isU with
      | false =>
        simp only [multiLoopCode, Bool.false_eq_true, ↓reduceIte] at hc hcont ⊢
        exact ExecRandBounded.loop_iter (m₂ := pick)
          (by simp [Cond.Holds, hsy.1, hsy.2.mpr hc]) hmbc hcont
      | true =>
        simp only [multiLoopCode, ↓reduceIte] at hc hcont ⊢
        exact ExecRandBounded.loopUntil_iter (m₂ := pick)
          (by simp [Cond.Holds, hsy.1, mt hsy.2.mp hc]) hmbc hcont,
    fun z' q' htr => ?_, ?_⟩
  · obtain ⟨u₁, u₂, q₁, q₂, hbp⟩ := hasTrace_bind_pair_mp htr
    obtain ⟨z₁, r₁, hzt₁, hrel₁, hbd₁⟩ := hstep_sup u₁ q₁ hbp.h₁
    obtain ⟨hzr₁, hsy₁, -, hmb₁⟩ := hrel₁
    obtain ⟨z₂, r₂, hzt₂, hrel₂, hbd₂⟩ := (hpk u₁.1 hzt₁.mem_support hzr₁ hsy₁).2.trace u₂ q₂ hbp.h₂
    obtain ⟨hzr₂, htail₂, hmb₂⟩ := hrel₂
    rw [hbp.hz, hbp.hq]
    exact ⟨(z₂.1, z₁.2 + z₂.2 + 2), r₁ + r₂, hasTrace_bind_iff.mpr
      ⟨z₁, r₁, r₂, hzt₁, hasTrace_bind_iff.mpr ⟨z₂, r₂, 0, hzt₂, .pure _, rfl⟩, rfl⟩,
      ⟨hzr₂, htail₂, fun j hj => (hmb₂ j hj).trans (hmb₁ j hj)⟩,
      ⟨by
          have h1s := hbd₁.1
          have h2s := hbd₂.1
          dsimp only [D] at hFcond h2s ⊢
          nlinarith,
        by nlinarith [hbd₁.2, hbd₂.2]⟩⟩
  · simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun u => (Prod.fst <$> m₂ (dec u.1)).eval)
      fun u hu => by
        obtain ⟨qu, hqu⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hu)
        obtain ⟨z₁, _, hzt, hrel, -⟩ := hstep_sup u qu hqu
        obtain ⟨hzr, hsy', htail', -⟩ := hrel
        have h := (hpk u.1 hzt.mem_support hzr hsy').2.dist
        rw [show z₁.1 = dec u.1 from (decodeMulti_eq hzr htail').symm] at h
        simpa only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dec, D] using h]
    simpa [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      congrArg (fun ν => ν.bind fun s => (Prod.fst <$> m₂ s).eval) hbc_map

private theorem multiTwoPow_seq {isExact : Bool} {C a r base S w₁ w₂ F K : ℕ}
    {tailMem : ℕ → ℕ} {c₁ c₂ : Code (wordBasis isExact) r} {x : Data r}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k) (h₁ : ExecRandBounded w₁ S c₁ x m₁)
    (tgt : Data (multiRegs r (3 * oversampleCap C a)))
    {m₁' : ProbComp (Data (multiRegs r (3 * oversampleCap C a)) × ℕ)}
    (hm₁' : ExecRandBounded w₂ (base + packedWords S w₁ w₂)
      (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₁) tgt m₁')
    (hp₁ : MultiTwoPowPost r (3 * oversampleCap C a) base S w₁ w₂ F K 0 tailMem tgt.mem m₁ m₁')
    (ih₂ : ∀ z₁ ∈ m₁.support, ∀ u, MultiRel r (3 * oversampleCap C a) base S w₁ w₂ z₁.1 u →
      ∃ m₂', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
          (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u m₂' ∧
        MultiTwoPowPost r (3 * oversampleCap C a) base S w₁ w₂ F K 0 tailMem u.mem (m₂ z₁.1) m₂') :
    let D := 3 * oversampleCap C a
    let m := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) (.seq c₁ c₂)) tgt
          m' ∧
      MultiTwoPowPost r D base S w₁ w₂ F K 0 tailMem tgt.mem m m' := by
  let D := 3 * oversampleCap C a
  set dec := decodeMultiData r D base S w₁ w₂ tailMem
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.support) (j : ℕ) (hj : S ≤ j) :=
    (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj)
  obtain ⟨pick, hpick⟩ := traceSim_bind_pick dec
    (fun z u => z ∈ m₁.support ∧ MultiRel r D base S w₁ w₂ z.1 u)
    (fun s u p => ExecRandBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact (oversampleCap C a) (multiRandCode C a) c₂) u p ∧
      MultiTwoPowPost r D base S w₁ w₂ F K 0 tailMem u.mem (m₂ s) p)
    (fun z u hzu => (decodeMulti_eq hzu.2 (tailOf z hzu.1)).symm)
    (fun z u hzu => ih₂ z hzu.1 u hzu.2)
    (fun u => pure (u, 0))
  obtain ⟨hc₂, hts, hds⟩ := traceSim_seq (extra := 0) (F := F) (K := K)
    (Rel := fun s u => MultiRel r D base S w₁ w₂ s u ∧ (∀ j, S ≤ j → s.mem j = tailMem j) ∧
      ∀ j < base, u.mem j = tgt.mem j) (dec := dec) (fun _ _ hr => decodeMulti_eq hr.1 hr.2.1)
    (fun z' q' htr =>
      let ⟨z, q, hzt, hrelz, hbd⟩ := hp₁.trace z' q' htr
      ⟨z, q, hzt, hrelz, by simpa only [Nat.add_zero] using hbd.1, hbd.2⟩)
    hp₁.dist (fun u ⟨z₁, hz₁, hru⟩ => (hpick z₁ u ⟨hz₁, hru.1⟩).1)
    (fun u z₁ hz₁ hru z' q' htr =>
      let ⟨z, q, hzt, hrelz, hbd⟩ := (hpick z₁ u ⟨hz₁, hru.1⟩).2.trace z' q' htr
      let ⟨hzr, hztail, hzm⟩ := hrelz
      ⟨z, q, hzt, ⟨hzr, hztail, fun j hj => (hzm j hj).trans (hru.2.2 j hj)⟩,
        by simpa only [Nat.add_zero] using hbd.1, hbd.2⟩)
    (fun u z₁ hz₁ hru => (hpick z₁ u ⟨hz₁, hru.1⟩).2.dist) (by omega)
  exact ⟨_, by
      rw [compileCodeMultiWithRand_seq]
      exact ExecRandBounded.seq hm₁' hc₂,
    fun z' q' htr =>
      let ⟨z, q, h1, h2, hbd⟩ := hts z' q' htr
      ⟨z, q, by simpa using h1, h2, ⟨by simpa using hbd.1, hbd.2⟩⟩,
    by simpa using hds⟩

private theorem multiTwoPow_rand {isExact : Bool} {C a r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r) {tailMem : ℕ → ℕ} {x : Data r}
    (htail : ∀ k, S ≤ k → x.mem k = tailMem k)
    {tgt : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ x tgt)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t)
      (ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1))) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let L := base + packedWords S w₁ w₂
    let m : ProbComp (Data r × ℕ) :=
      ProbComp.unifFin (x.regs s) >>= fun k => pure (x.set d k.val, 1)
    ∃ m', ExecRandBounded w₂ L
        (compileCodeMultiWithRand isExact cap (multiRandCode C a) (.rand d s)) tgt m' ∧
      MultiTwoPowPost r D base S w₁ w₂ (randMultiFirstTryFactor C a maxBits)
        (oversampleDigits (3 * C) a) 0 tailMem tgt.mem m m' := by
  let D := 3 * oversampleCap C a
  have hFrand : multiRandFirstTrySteps C a ≤ randMultiFirstTryFactor C a maxBits := le_max_right _ _
  obtain ⟨t, ht⟩ : ∃ t, x.regs s + 1 = 2 ^ t :=
    (OracleComp.QueriesSatisfy.liftBind_iff.mp (queriesSatisfy_bind_inv hpow).1).1
  obtain ⟨m', hm', hqm', hsup', hlaw'⟩ :=
    multiRandCode_execRandBounded_two_pow (L := base + packedWords S w₁ w₂) hw₂ hC d s hrel ht
  refine ⟨m', by simpa only [compileCodeMultiWithRand_rand] using hm', fun z' q' htr => ?_, ?_⟩
  · obtain ⟨hst, hmm, k, hrelk⟩ := hsup' z' htr.mem_support
    exact ⟨(x.set d k.val, 1), 1,
      hasTrace_bind_iff.mpr ⟨k, 1, 0, .step k (.pure k), .pure _, rfl⟩,
      ⟨hrelk, htail, fun j _ => congrFun hmm j⟩,
      ⟨by omega, (isQueryBounded_iff_hasTrace.mp hqm' z' q' htr).trans (by omega)⟩⟩
  · rw [Cslib.Probability.PMF.map_congr_on_support _ _ (decodeMultiData r D base S w₁ w₂ x.mem)
      fun u hu => by
        supp_cases hu with ⟨z', hz', rfl⟩
        obtain ⟨-, -, k, hrelk⟩ := hsup' z' (ProbComp.support_eval _ ▸ hz')
        exact (decodeMulti_eq hrelk htail).trans (decodeMulti_eq hrelk fun _ _ => rfl).symm, hlaw']
    simp [ProbComp.eval_map, PMF.map]

private theorem multi_execRandBounded_two_pow_core {isExact : Bool}
    {C a r base S w₁ w₂ maxBits : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {tailMem : ℕ → ℕ}
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits) {src : Data r}
    {m : ProbComp (Data r × ℕ)} (htail : ∀ k, S ≤ k → src.mem k = tailMem k)
    (h : ExecRandBounded w₁ S c src m)
    (hpow : OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let L := base + packedWords S w₁ w₂
    let F := randMultiFirstTryFactor C a maxBits
    let K := oversampleDigits (3 * C) a
    (∀ tgt, MultiRel r D base S w₁ w₂ src tgt →
      ∃ m', ExecRandBounded w₂ L (compileCodeMultiWithRand isExact cap (multiRandCode C a) c) tgt
        m' ∧ MultiTwoPowPost r D base S w₁ w₂ F K 0 tailMem tgt.mem m m') ∧
    (∀ isUntil cond body, c = (if isUntil then .loopUntil cond body else .loop cond body) →
      ∀ tgt, MultiRel r D base S w₁ w₂ src tgt → MultiLoopSynced r D cond src tgt →
        ∃ m', ExecRandBounded w₂ L (multiLoopCode C a isUntil cond body) tgt m' ∧
          MultiTwoPowPost r D base S w₁ w₂ F K (6 * D + 5) tailMem tgt.mem m m') := by
  classical
  intro cap D L F K
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  have mkLoop {x : Data r} {m₀ : ProbComp (Data r × ℕ)} (b : Bool) (cond : Cond r)
      (body : Code (wordBasis isExact) r) (hstep : ∀ z ∈ m₀.support, 1 ≤ z.2)
      (hi : ∀ tgt, MultiRel r D base S w₁ w₂ x tgt → MultiLoopSynced r D cond x tgt →
        ∃ m', ExecRandBounded w₂ L (multiLoopCode C a b cond body) tgt m' ∧
          MultiTwoPowPost r D base S w₁ w₂ F K (6 * D + 5) tailMem tgt.mem m₀ m') :
      (∀ tgt, MultiRel r D base S w₁ w₂ x tgt →
        ∃ m', ExecRandBounded w₂ L (compileCodeMultiWithRand isExact cap (multiRandCode C a)
          (if b then .loopUntil cond body else .loop cond body)) tgt m' ∧
          MultiTwoPowPost r D base S w₁ w₂ F K 0 tailMem tgt.mem m₀ m') ∧
      (∀ isUntil cond' body',
        (if b then Code.loopUntil cond body else Code.loop cond body) =
          (if isUntil then Code.loopUntil cond' body' else Code.loop cond' body') →
        ∀ tgt, MultiRel r D base S w₁ w₂ x tgt → MultiLoopSynced r D cond' x tgt →
          ∃ m', ExecRandBounded w₂ L (multiLoopCode C a isUntil cond' body') tgt m' ∧
            MultiTwoPowPost r D base S w₁ w₂ F K (6 * D + 5) tailMem tgt.mem m₀ m') :=
    ⟨fun tgt hrel => by
      cases b
      · exact compileCodeMultiWithRand_loop .. ▸ multi_two_pow_prepend_cond hw₂ hstep hrel hi
      · exact compileCodeMultiWithRand_loopUntil .. ▸ multi_two_pow_prepend_cond hw₂ hstep hrel hi,
     fun u _ _ heq => by
      cases b <;> cases u <;> cases heq
      all_goals exact hi⟩
  induction h with
  | @skip x =>
    refine ⟨fun tgt hrel => ⟨pure (tgt, 0),
      by simpa only [compileCodeMultiWithRand_skip] using ExecRandBounded.skip,
      fun _ _ htr => by
        cases htr
        exact ⟨(x, 0), 0, .pure _, ⟨hrel, htail, fun _ _ => rfl⟩, ⟨by omega, by omega⟩⟩,
      by simp [decodeMulti_eq hrel htail]⟩, fun u _ _ hc => by cases u <;> cases hc⟩
  | @op o x y hb ho =>
    refine ⟨fun tgt hrel => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨yt, ⟨ny, hny, hey⟩, hry, hmy⟩ :=
      compileOpMulti_execBounded hw₂ (cap_mul_le hC) hfit hbits hrel hb ho
    have hst : ∀ k, S ≤ k → y.mem k = tailMem k := fun k hk =>
      (execRandBounded_mem_tail (.op hb ho) (y, 1) rfl k hk).trans (htail k hk)
    exact ⟨pure (yt, ny), by simpa only [compileCodeMultiWithRand_op] using
      ExecRandBounded.of_execBoundedExact hey, fun _ _ htr => by
        cases htr
        exact ⟨(y, 1), 0, .pure _, ⟨hry, hst, hmy⟩, ⟨by nlinarith, by omega⟩⟩,
      by simp [D, cap, decodeMulti_eq hry hst]⟩
  | @rand d s x _ =>
    exact ⟨fun tgt hrel => multiTwoPow_rand hw₂ hC d s htail hrel hpow,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq _ _ _ _ _ h₁ _ ih₁ ih₂ =>
    refine ⟨fun tgt hrel => ?_, fun u _ _ hc => by cases u <;> cases hc⟩
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    obtain ⟨m₁', hm₁', hp₁'⟩ := (ih₁ (le_trans (le_max_left _ _) hbits) htail hp₁).1 tgt hrel
    exact multiTwoPow_seq htail h₁ tgt hm₁' hp₁' fun z₁ hz₁ =>
      (ih₂ z₁ hz₁ (le_trans (le_max_right _ _) hbits)
        (fun j hj => (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
        (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).1
  | @branch_pos cond pos neg _ _ hc _ ih | @branch_neg cond pos neg _ _ hc _ ih =>
    refine ⟨fun tgt hrel => ?_, fun u _ _ heq => by cases u <;> cases heq⟩
    first
      | exact multiTwoPow_branch hw₂ true cond pos neg hc tgt hrel fun yc hryc =>
          (ih (le_trans (le_max_left _ _) hbits) htail
            ((OracleComp.queriesSatisfy_map_iff _ _).mp hpow)).1 yc hryc
      | exact multiTwoPow_branch hw₂ false cond pos neg hc tgt hrel fun yc hryc =>
          (ih (le_trans (le_max_right _ _) hbits) htail
            ((OracleComp.queriesSatisfy_map_iff _ _).mp hpow)).1 yc hryc
  | @loop_exit cond body _ hc | @loopUntil_exit cond body _ hc =>
    first
      | exact mkLoop false cond body (fun _ hz => by simp_all)
          (multiTwoPow_loopExit false cond body htail hc)
      | exact mkLoop true cond body (fun _ hz => by simp_all)
          (multiTwoPow_loopExit true cond body htail hc)
  | @loop_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂
  | @loopUntil_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨hp₁, hp₂⟩ := queriesSatisfy_bind_inv hpow
    have hstep : ∀ z ∈ (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ =>
        pure (z₂.1, z₁.2 + z₂.2 + 2)).support, 1 ≤ z.2 := fun _ hz => by
      supp_cases hz with ⟨_, _, _, _, rfl⟩
      omega
    first
      | exact mkLoop false cond body hstep fun tgt hrel hsy =>
          multiTwoPow_loopIter hw₂ false cond body htail hc h₁ tgt hrel hsy
            ((ih₁ hbits htail hp₁).1 tgt hrel) fun z₁ hz₁ u hru hsy' =>
              (ih₂ z₁ hz₁ hbits (fun j hj =>
                (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
                (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).2 false cond body rfl u hru hsy'
      | exact mkLoop true cond body hstep fun tgt hrel hsy =>
          multiTwoPow_loopIter hw₂ true cond body htail hc h₁ tgt hrel hsy
            ((ih₁ hbits htail hp₁).1 tgt hrel) fun z₁ hz₁ u hru hsy' =>
              (ih₂ z₁ hz₁ hbits (fun j hj =>
                (execRandBounded_mem_tail h₁ _ hz₁ j hj).trans (htail j hj))
                (queriesSatisfy_bind_inv (hp₂ _ hz₁)).1).2 true cond body rfl u hru hsy'


/-- Zero-retry worst-case bidirectional simulation for full `ExecRandBounded` derivations (including
`Code.loopUntil`). On the growing fast path (`w₁ ≤ w₂`), holds for arbitrary (including non-dyadic)
draws with worst-case time `singleStepFactor * T + randBidirOverhead r C a` and at most `R` target
`rand` calls; on the shrinking path (`w₂ < w₁`), requires every executed source `rand` to have
dyadic range `b + 1 = 2 ^ t`. Valid for every oversampling exponent `a : ℕ` (including `a = 0`). -/
theorem compileCodeRand_execRandBounded_two_pow {isExact : Bool} {C a r base S w₁ w₂ T R : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m)
    (hpow : w₂ < w₁ → OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t) m)
    (hT : ∀ z ∈ m.support, z.2 ≤ T) (hR : m.IsQueryBounded R) :
    let D := 3 * oversampleCap C a
    let T_tgt := if w₁ ≤ w₂ then singleStepFactor * T + randBidirOverhead r C a
      else randMultiFirstTryFactor C a (maxConstBits c) * T + 2
    let R_tgt := if w₁ ≤ w₂ then R else oversampleDigits (3 * C) a * R
    ∃ m', ExecRandBounded w₂ (base + packedWords S w₁ w₂) (compileCodeRand isExact C a c) tgt m' ∧
      m'.IsQueryBounded R_tgt ∧
      (∀ z ∈ m'.support, z.2 ≤ T_tgt ∧ z.1.Bounded w₂ ∧
        (∀ addr < base, z.1.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.1.comap (Fin.castAdd r)))
          (z.1.comap (Fin.castAdd r))) ∧
      (Prod.fst <$> m').eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval := by
  set D := 3 * oversampleCap C a
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    obtain ⟨m', hm', htr, hd, -⟩ := single_bidir_execRandBounded hw₂ hle hC hfit htb hrel h
    refine ⟨m', hm', isQueryBounded_iff_hasTrace.mpr fun z' q' hq' => ?_, fun z' hz' => ?_, hd⟩
    · obtain ⟨z, q, hzt, -, hrest⟩ := htr z' q' hq'
      obtain ⟨-, -, -, -, hzq⟩ := hrest
      exact hzq.trans (isQueryBounded_iff_hasTrace.mp hR z q hzt)
    · obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
      obtain ⟨z, _, hzt, hzb, hrest⟩ := htr z' q' hq'
      obtain ⟨hzr, hztail, hzm, hzs, -⟩ := hrest
      have := hT z hzt.mem_support
      have hdk := decodeMulti_eq hzr hztail
      refine ⟨by nlinarith, hzb, hzm, hdk.symm ▸ hzr⟩
  · simp only [hle, ↓reduceIte]
    set L := base + packedWords S w₁ w₂
    set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    set t₁ := tgt.set wSlot w₂
    obtain ⟨h1, ht₁b, hrel₁, hwSlot, hrestW⟩ := bidir_exactWidth_step (L := L) htb hrel
    have hw₁eq := hrestW.1
    obtain ⟨mm, hmm, hpm⟩ :=
      (multi_execRandBounded_two_pow_core hw₂ hC hfit le_rfl (fun _ _ => rfl) h
        (hpow (Nat.lt_of_not_ge hle))).1 _ hrel₁
    have hinj := Fin.castAdd_injective (multiRegs r D) r
    have hfull := ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact h1) (m₂ := fun _ => _)
        fun _ hw => by
      supp_cases hw
      have hlt : t₁.regs wSlot < t₁.regs (Fin.castAdd r (multiWidthReg r D)) := by
        rw [hwSlot, hw₁eq]
        omega
      exact (hmm.rename hinj).branch_pos (cond := .lt wSlot (Fin.castAdd r (multiWidthReg r D)))
        (neg := Code.seq (unpackAllRegsCode r D)
          (Code.seq ((compileCodeSingleWithRand isExact (singleRandCode r) c).rename
            (bidirSingleMap r (oversampleCap C a)))
            (packAllRegsCode r D))) hlt
    rw [compileCodeRand_def, compileCodeWithRand_def]
    refine ⟨_, hfull, isQueryBounded_iff_hasTrace.mpr fun z' q' htr => ?_, fun z' hz' => ?_, ?_⟩
    · obtain ⟨_, hm1, rfl⟩ := hasTrace_pure_seq_mp htr
      obtain ⟨_, hm2, rfl⟩ := hasTrace_map_iff.mp hm1
      obtain ⟨z₀', hz₀', rfl⟩ := hasTrace_map_iff.mp hm2
      obtain ⟨z, q, hzt, -, hbd⟩ := hpm.trace z₀' _ hz₀'
      simpa using hbd.2.trans
        (Nat.mul_le_mul_left _ (isQueryBounded_iff_hasTrace.mp hR z q hzt))
    · supp_cases hz' with ⟨_, ⟨_, ⟨z₀', hz₀', rfl⟩, rfl⟩, rfl⟩
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz₀'
      obtain ⟨z, _, hzt, hrelz, hbd⟩ := hpm.trace z₀' q' hq'
      obtain ⟨hzr, hztail, hzm⟩ := hrelz
      have hmul := le_trans hbd.1 (Nat.mul_le_mul_left _ (hT z hzt.mem_support))
      exact ⟨by grind, Data.Bounded.extend hinj hzr.tgt_bounded ht₁b, hzm,
        (Data.comap_extend hinj ..).symm ▸ (decodeMulti_eq hzr hztail).symm ▸ hzr⟩
    · rw [← hpm.dist]
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.bind_map, PMF.pure_bind, PMF.pure_map, PMF.map_comp, Function.comp_def]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun z₀' _ =>
        congrArg (decodeMultiData r D base S w₁ w₂ src.mem) (Data.comap_extend hinj z₀'.1 t₁)


end Cslib.WordRAM.WordSize
