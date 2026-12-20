/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermAttractor
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Code
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# LP-Free SSG Phase 2: Monotonic Nested MAX-Attractor BFS

Realizes and specifies Phase 2 (`runNestedAttrBFS`) of the LP-free permutation-order Simple
Stochastic Game solver over `Cslib.WordRAM.Basis.exact`: computes `rank[0..n) = G.permRank π` and
an acyclic witness strategy `strat[0..n)` satisfying `IsAttrWitness G π σ ord` in
`O(n + m + r + 1)` Word-RAM operations.

## Main definitions and results

* `runNestedAttrBFS`, `RunAttrBFSSafe`, `AttrResultIntact`, `AttrResultIntact.of_modifies`.
* `realizes_runNestedAttrBFS`: `Basis.exact` realization certificate with zero local work.
* `runNestedAttrBFS_spec`: functional correctness and amortized linear
  `11 * n + 9 * m + 5 * (r + 1)` memory-cost bound across all `r + 1` attractor levels combined.

## Implementation notes

* The BFS verification is decoupled from Bareiss M-matrix theory (`Theory.BareissMMatrix`,
  `Theory.PermEval`) and relies solely on `Theory.PermAttractor`.
* `runNestedAttrBFS_spec` is decomposed by stage: `attrResetLoop_spec`, `seedSink1Loop_spec`,
  `attrEdgeStep_spec` (via `attrEdgeStep_min_all_in`, `attrEdgeStep_branch3`, `attrEdgeStep_skip`),
  `attrPopBody_spec`, `attrDrainQueue_spec` (with residual potential `attrPopPot`),
  `attrDrained_complete`, `attrLevelStep_zero_spec`, `attrLevelStep_pos_spec`, and
  `attrResultIntact_of_final_queue`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

/-! ## Phase 2 program and safety predicates -/

private def attrResetStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let s0 ← Memory.read (offAddr p u)
  let s1 ← Memory.read (offAddr p (u + 1))
  Memory.write (rankBase p + u) 0
  Memory.write (stratBase p + u) 0
  Memory.write (degBase p + u) (s1 - s0)
  pure (u + 1)

private def seedSink1Step (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let u := d.2.1
  let qTail := d.2.2
  let vt ← Memory.read (vtypeAddr u)
  if vt = 1 then
    Memory.write (rankBase p + u) (p.r + 1)
    Memory.write (queueBase p + qTail) u
    pure (u + 1, qTail + 1)
  else
    pure (u + 1, qTail)

private def attrEdgeStep (d : (SSGParams × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let cur := d.1.2.1
  let lvl := d.1.2.2
  let e := d.2.1
  let qTail := d.2.2
  let pred ← Memory.read (revEdgeBase p + e)
  let rk ← Memory.read (rankBase p + pred)
  if rk = 0 then
    let vt ← Memory.read (vtypeAddr pred)
    if vt = 2 then
      Memory.write (rankBase p + pred) lvl
      Memory.write (stratBase p + pred) cur
      Memory.write (queueBase p + qTail) pred
      pure (e + 1, qTail + 1)
    else if vt = 3 then
      let dg ← Memory.read (degBase p + pred)
      let dg' := dg - 1
      Memory.write (degBase p + pred) dg'
      if dg' = 0 then
        Memory.write (rankBase p + pred) lvl
        Memory.write (queueBase p + qTail) pred
        pure (e + 1, qTail + 1)
      else
        pure (e + 1, qTail)
    else
      pure (e + 1, qTail)
  else
    pure (e + 1, qTail)

private def attrPopBody (d : (SSGParams × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let lvl := d.1.2
  let qHead := d.2.1
  let qTail := d.2.2
  let cur ← Memory.read (queueBase p + qHead)
  let e0 ← Memory.read (revOffBase p + cur)
  let e1 ← Memory.read (revOffBase p + cur + 1)
  let res ← iterate attrEdgeStep (p, cur, lvl) (e1 - e0) (e0, qTail)
  pure (qHead + 1, res.2)

private def attrLevelStep (d : SSGParams × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let p := d.1
  let t := d.2.1
  let qHead := d.2.2.1
  let qTail := d.2.2.2
  let _ ← Memory.read 0
  let lvl := p.r + 1 - t
  if t = 0 then
    let seeded ← iterate seedSink1Step p p.n (0, qTail)
    let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, lvl) p.n (qHead, seeded.2)
    pure (t + 1, drained.1, drained.2)
  else
    let pi ← Memory.read (permBase p + (p.r - t))
    let a ← Memory.read (randBase p + pi)
    Memory.write (rankBase p + a) lvl
    Memory.write (queueBase p + qTail) a
    let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, lvl) p.n (qHead, qTail + 1)
    pure (t + 1, drained.1, drained.2)

/-- Phase 2 memory program: monotonic nested MAX-attractor BFS computing `rank[0..n)` and
`strat[0..n)` for the current permutation in `O(n + m + r + 1)` memory accesses. -/
def runNestedAttrBFS (p : SSGParams) : Memory.Prog Unit := do
  let _ ← iterate attrResetStep p p.n 0
  let _ ← iterate attrLevelStep p (p.r + 1) (0, 0, 0)
  pure ()

private abbrev AttrResetSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1))

private abbrev SeedSink1Safe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.n

private abbrev AttrEdgeSafe (w : ℕ) (d : (SSGParams × ℕ × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.m ∧ d.2.2 ≤ d.1.1.n ∧
    s.mem (revEdgeBase d.1.1 + d.2.1) < d.1.1.n ∧
    (s.mem (rankBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)) = 0 →
      s.mem (vtypeAddr (s.mem (revEdgeBase d.1.1 + d.2.1))) = 3 →
      1 ≤ s.mem (degBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)))

private abbrev AttrPopSafe (w : ℕ) (d : (SSGParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.n ∧ d.2.2 ≤ d.1.1.n ∧
    s.mem (queueBase d.1.1 + d.2.1) < d.1.1.n ∧
    let cur := s.mem (queueBase d.1.1 + d.2.1)
    s.mem (revOffBase d.1.1 + cur) ≤ s.mem (revOffBase d.1.1 + cur + 1) ∧
    s.mem (revOffBase d.1.1 + cur + 1) ≤ d.1.1.m ∧
    iterationSafe attrEdgeStep AttrEdgeSafe w (d.1.1, cur, d.1.2)
      (s.mem (revOffBase d.1.1 + cur + 1) - s.mem (revOffBase d.1.1 + cur))
      (s.mem (revOffBase d.1.1 + cur), d.2.2) s

private def AttrLevelSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let p := d.1
  let t := d.2.1
  let qh := d.2.2.1
  let qt := d.2.2.2
  let lvl := p.r + 1 - t
  ssgBaseSafe w p s ∧ t ≤ p.r ∧ qh ≤ p.n ∧ qt ≤ p.n ∧
    if t = 0 then
      let seeded := (Memory.spec 0).clientResult s (iterate seedSink1Step p p.n (0, qt))
      let s1 := (Memory.spec 0).clientState s (iterate seedSink1Step p p.n (0, qt))
      iterationSafe seedSink1Step SeedSink1Safe w p p.n (0, qt) s ∧
        whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe
          w (p, lvl) p.n (qh, seeded.2) s1
    else
      let pi := s.mem (permBase p + (p.r - t))
      let a := s.mem (randBase p + pi)
      pi < p.r ∧ a < p.n ∧ qt < p.n ∧
        let s1 : Memory.State :=
          ⟨Function.update (Function.update s.mem (rankBase p + a) lvl) (queueBase p + qt) a,
            s.frontier⟩
        whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe
          w (p, lvl) p.n (qh, qt + 1) s1

/-- Word-width and address safety precondition for `runNestedAttrBFS`. -/
def RunAttrBFSSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (iterate attrResetStep p p.n 0)
  ssgBaseSafe w p s ∧
    iterationSafe attrResetStep AttrResetSafe w p p.n 0 s ∧
    iterationSafe attrLevelStep AttrLevelSafe w p (p.r + 1) (0, 0, 0) s1

/-! ## Word-RAM realization certificates -/

private theorem realizes_attrResetStep :
    Realizes .exact attrResetStep WordEncoding.encode WordEncoding.encode
      AttrResetSafe (fun _ _ => 0) := by
  unfold attrResetStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, _, hle⟩ := h
    first
    | exact hle
    | exact hw.of_le (by wram_omega)

private theorem realizes_seedSink1Step :
    Realizes .exact seedSink1Step WordEncoding.encode WordEncoding.encode
      SeedSink1Safe (fun _ _ => 0) := by
  unfold seedSink1Step
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, _, _⟩ := h
    exact hw.of_le (by wram_omega)

private theorem realizes_attrEdgeStep :
    Realizes .exact attrEdgeStep WordEncoding.encode WordEncoding.encode
      AttrEdgeSafe (fun _ _ => 0) := by
  unfold attrEdgeStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, _, _, _, hdg⟩ := h
    first
    | exact hdg ‹_› ‹_›
    | exact hw.of_le (by wram_omega)

private theorem realizes_attrPopBody :
    Realizes .exact attrPopBody WordEncoding.encode WordEncoding.encode
      AttrPopSafe (fun _ _ => 0) := by
  unfold attrPopBody
  realize [realizes_attrEdgeStep]
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, _, _, _, hle, _, hiter⟩ := h
    first
    | exact hle
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by wram_omega)

private theorem realizes_attrLevelStep :
    Realizes .exact attrLevelStep WordEncoding.encode WordEncoding.encode
      AttrLevelSafe (fun _ _ => 0) := by
  unfold attrLevelStep
  realize [realizes_seedSink1Step, realizes_attrPopBody]
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, _, _, _, hbr⟩ := h
    first
    | omega
    | exact hw.of_le (by wram_omega)
    | (by_cases ht0 : d.2.1 = 0
       · rw [ite_eq_left ht0] at hbr
         first
         | omega
         | exact iterationSafe_imp hbr.1 (fun _ => rfl) (fun _ _ hx => hx)
         | exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
             (fun _ _ _ hx => ⟨⟨by omega, hw.of_le (by wram_omega)⟩, hx⟩) hbr.2
       · rw [ite_eq_right ht0] at hbr
         obtain ⟨_, _, _, hwh⟩ := hbr
         first
         | omega
         | exact hw.of_le (by wram_omega)
         | exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
             (fun _ _ _ hx => ⟨⟨by omega, hw.of_le (by wram_omega)⟩, hx⟩) hwh)

/-- Exact Word-RAM realization certificate for `runNestedAttrBFS`. -/
theorem realizes_runNestedAttrBFS :
    Realizes .exact runNestedAttrBFS WordEncoding.encode WordEncoding.encode
      RunAttrBFSSafe (fun _ _ => 0) := by
  unfold runNestedAttrBFS
  realize [realizes_attrResetStep, realizes_attrLevelStep]
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, h1, h2⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by wram_omega)

/-! ## Postcondition, BFS invariants, and pure combinatorics helpers -/

/-- Postcondition of `runNestedAttrBFS`: `rankBase` holds `G.permRank π` and `stratBase` induces an
exact `IsAttrWitness G π σ ord`. -/
structure AttrResultIntact (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (s : Memory.State) : Prop where
  /-- Rank array holds `G.permRank π` for every vertex. -/
  rank_eq : ∀ u : Fin inst.game.n,
    s.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  /-- Strategy array realizes an acyclic attractor witness `IsAttrWitness G π σ ord`. -/
  witness : ∃ (σ : Fin inst.game.n → Fin inst.game.n) (ord : Fin inst.game.n → ℕ),
    inst.game.IsAttrWitness π σ ord ∧
    ∀ u : Fin inst.game.n, inst.game.vtype u = .max → 0 < inst.game.permRank π u →
      s.mem (stratBase (pInst inst) + u.val) = (σ u).val

/-- Frame preservation for `AttrResultIntact` across modifications outside `[rankBase, degBase)`. -/
theorem AttrResultIntact.of_modifies {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {s t : Memory.State} {S : Set ℕ}
    (h : AttrResultIntact inst π s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < rankBase (pInst inst) ∨ degBase (pInst inst) ≤ a) :
    AttrResultIntact inst π t := by
  have heq : ∀ a, rankBase (pInst inst) ≤ a → a < degBase (pInst inst) → t.mem a = s.mem a :=
    fun a h1 h2 => hm.2 a (by wram_omega) fun hmem => by
      rcases hS _ hmem with h3 | h4 <;> omega
  obtain ⟨σ, ord, hw, hst⟩ := h.witness
  exact ⟨fun u => by
      have := u.isLt
      rw [heq _ (by wram_omega) (by wram_omega), h.rank_eq u],
    σ, ord, hw, fun u hvt hrk => by
      have := u.isLt
      rw [heq _ (by wram_omega) (by wram_omega), hst u hvt hrk]⟩

private abbrev inQPrefix (p : SSGParams) (k : ℕ) (s : Memory.State) (x : ℕ) : Prop :=
  ∃ i < k, s.mem (queueBase p + i) = x

private theorem inQPrefix_congr {p : SSGParams} {k x : ℕ} {s t : Memory.State}
    (h : ∀ i < k, t.mem (queueBase p + i) = s.mem (queueBase p + i)) :
    inQPrefix p k t x ↔ inQPrefix p k s x :=
  exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

private theorem inQPrefix_succ_of_congr {p : SSGParams} {k x : ℕ} {s t : Memory.State}
    (h : ∀ i < k, t.mem (queueBase p + i) = s.mem (queueBase p + i)) :
    inQPrefix p (k + 1) t x ↔ inQPrefix p k s x ∨ t.mem (queueBase p + k) = x := by
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, (h i hlt).symm.trans heq⟩
    · exact Or.inr heq
  · rintro (⟨i, hi, heq⟩ | heq)
    · exact ⟨i, Nat.lt_succ_of_lt hi, (h i hi).trans heq⟩
    · exact ⟨k, Nat.lt_succ_self k, heq⟩

private def revEdgePref (p : SSGParams) (s : Memory.State) (e0 d : ℕ) : List ℕ :=
  (List.range d).map fun j => s.mem (revEdgeBase p + (e0 + j))

private theorem revEdgePref_succ (p : SSGParams) (s : Memory.State) (e0 d : ℕ) :
    revEdgePref p s e0 (d + 1) =
      revEdgePref p s e0 d ++ [s.mem (revEdgeBase p + (e0 + d))] := by
  simp [revEdgePref, List.range_succ]

private structure AttrCoreInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh qt : ℕ) (t : Memory.State) : Prop where
  q_lt : ∀ i < qt, t.mem (queueBase (pInst inst) + i) < inst.game.n
  q_inj : ∀ i < qt, ∀ j < qt,
    t.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + j) → i = j
  rk_le : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1
  rk_pos_iff : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) ↔ inQPrefix (pInst inst) qt t u.val
  rk_ge_lvl : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) →
      inst.game.r + 1 - tLvl ≤ t.mem (rankBase (pInst inst) + u.val)
  rk_gt_iff : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) ↔
      inst.game.r + 1 - tLvl < inst.game.permRank π u
  rk_gt_popped : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) →
      inQPrefix (pInst inst) qh t u.val
  rk_sound : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) →
      t.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  deg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t.mem (rankBase (pInst inst) + u.val) = 0 →
      0 < t.mem (degBase (pInst inst) + u.val)
  max_witness : ∀ i < qt, ∀ u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
      ∃ w : Fin inst.game.n, t.mem (stratBase (pInst inst) + u.val) = w.val ∧
        w ∈ inst.game.adj u ∧
        t.mem (rankBase (pInst inst) + w.val) = t.mem (rankBase (pInst inst) + u.val) ∧
        inQPrefix (pInst inst) i t w.val
  min_witness : ∀ i < qt, ∀ u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
      ∀ w ∈ inst.game.adj u, inQPrefix (pInst inst) i t w.val
  max_popped_closed : ∀ i < qh, ∀ c u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
      c ∈ inst.game.adj u → 0 < t.mem (rankBase (pInst inst) + u.val)

private structure AttrQueueInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh qt : ℕ) (s : Memory.State) : Prop extends
    AttrCoreInv inst π tLvl qh qt s where
  qh_le : qh ≤ qt
  qt_le : qt ≤ inst.game.n
  deg_eq : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    s.mem (rankBase (pInst inst) + u.val) = 0 →
      s.mem (degBase (pInst inst) + u.val) =
        ((inst.game.adj u).filter fun w =>
          decide (¬inQPrefix (pInst inst) qh s w.val)).length

private structure AttrEdgeInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh : ℕ) (cur : Fin inst.game.n) (e0 : ℕ) (s : Memory.State)
    (d : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop extends
    AttrCoreInv inst π tLvl qh st.2 t where
  st1_eq : st.1 = e0 + d
  qh_lt : qh < st.2
  st2_le : st.2 ≤ inst.game.n
  q_pref : ∀ i < qh + 1, t.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + i)
  deg_eq : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t.mem (rankBase (pInst inst) + u.val) = 0 →
      t.mem (degBase (pInst inst) + u.val) + (revEdgePref (pInst inst) s e0 d).count u.val =
        ((inst.game.adj u).filter fun w =>
          decide (¬inQPrefix (pInst inst) qh s w.val)).length
  pref_closed : ∀ u : Fin inst.game.n, inst.game.vtype u = .max →
    u.val ∈ revEdgePref (pInst inst) s e0 d →
      0 < t.mem (rankBase (pInst inst) + u.val)
  rk_keep : ∀ u : Fin inst.game.n, 0 < s.mem (rankBase (pInst inst) + u.val) →
    t.mem (rankBase (pInst inst) + u.val) = s.mem (rankBase (pInst inst) + u.val)

private theorem framedTriple_boundedWhile_potential {δ σ : Type}
    {guard : δ → σ → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} {S : Set ℕ}
    (inv : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ) (pot : σ → Memory.State → ℕ)
    (hstep : ∀ a t, inv a t → guard d a →
      safe w (d, a) t ∧
        ∃ c, Memory.FramedTriple w t (body (d, a)) c S
          (fun a' t' => inv a' t' ∧ rank a' t' < rank a t ∧ c + pot a' t' ≤ pot a t))
    (hterm : ∀ a t, inv a t → rank a t = 0 → ¬guard d a)
    {N : ℕ} {a₀ : σ} {s₀ : Memory.State}
    (h₀ : inv a₀ s₀) (hr₀ : rank a₀ s₀ ≤ N) :
    whileSafe guard body safe w d N a₀ s₀ ∧
      ∃ c, Memory.FramedTriple w s₀ (boundedWhile guard body d N a₀) c S
        (fun a t => inv a t ∧ ¬guard d a ∧ c + pot a t ≤ pot a₀ s₀) := by
  obtain ⟨hws, hv, hng, hinv, hmod, hle⟩ :=
    boundedWhile_potential_spec guard body safe w d 0 inv rank pot S hterm
      (fun a t hI hg => by
        obtain ⟨hs, c, hft⟩ := hstep a t hI hg
        obtain ⟨hv', hc', hm', hinv', hr', hpot'⟩ := framedTriple_iff_realization.mp hft
        exact ⟨hs, hv', by omega, hm', hinv', hr'⟩)
      N a₀ s₀ h₀ hr₀
  exact ⟨hws, memoryCost (boundedWhile guard body d N a₀) s₀,
    framedTriple_iff_realization.mpr ⟨hv, le_rfl, hmod, hinv, hng, by simpa using hle⟩⟩

private theorem mem_permAttr_of_max_step {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {k : ℕ} {u w : Fin G.n} (hvt : G.vtype u = .max) (hw : w ∈ G.adj u)
    (hwA : w ∈ G.permAttr π k) : u ∈ G.permAttr π k := by
  unfold SimpleStochasticGame.permAttr at hwA ⊢
  rw [← G.maxAttr_fixed (G.permTarget π k)]
  refine (G.mem_maxAttrStep_iff _ u).mpr (Or.inr ?_)
  rw [hvt]
  exact ⟨w, hw, hwA⟩

private theorem mem_permAttr_of_min_step {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {k : ℕ} {u : Fin G.n} (hvt : G.vtype u = .min)
    (hall : ∀ w ∈ G.adj u, w ∈ G.permAttr π k) : u ∈ G.permAttr π k := by
  unfold SimpleStochasticGame.permAttr at hall ⊢
  rw [← G.maxAttr_fixed (G.permTarget π k)]
  refine (G.mem_maxAttrStep_iff _ u).mpr (Or.inr ?_)
  rw [hvt]
  exact hall

private theorem permRank_eq_of_mem_permAttr {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {tLvl : ℕ} (ht : tLvl ≤ G.r) {u : Fin G.n}
    (hnotgt : ¬(G.r + 1 - tLvl < G.permRank π u))
    (hmem : u ∈ G.permAttr π (G.r - tLvl)) :
    G.permRank π u = G.r + 1 - tLvl := by
  have hgt : G.r - tLvl < G.permRank π u :=
    (G.lt_permRank_iff_mem_permAttr π u (Nat.sub_le G.r tLvl)).mpr hmem
  omega

private theorem AttrCoreInv.qt_lt_of_rk_zero {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {tLvl qh qt : ℕ} {t : Memory.State}
    (hc : AttrCoreInv inst π tLvl qh qt t) (hqt_le : qt ≤ inst.game.n)
    {v : Fin inst.game.n} (hrk0 : t.mem (rankBase (pInst inst) + v.val) = 0) :
    qt < inst.game.n := by
  by_contra hge
  have hqt_eq : qt = inst.game.n := by omega
  let f : Fin inst.game.n → Fin inst.game.n := fun i =>
    ⟨t.mem (queueBase (pInst inst) + i.val), hc.q_lt i.val (by omega)⟩
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp fun i j hij =>
    Fin.ext (hc.q_inj i.val (by omega) j.val (by omega) (congrArg Fin.val hij))
  obtain ⟨i, hi⟩ := hf_surj v
  have := (hc.rk_pos_iff v).mpr ⟨i.val, by omega, congrArg Fin.val hi⟩
  omega

private theorem list_filter_length_split_single {α : Type*} [BEq α] [LawfulBEq α]
    (p q : α → Bool) {cur : α} (hpc : p cur = true) (hqc : q cur = false)
    (heq : ∀ x, x ≠ cur → p x = q x) (xs : List α) :
    (xs.filter p).length = (xs.filter q).length + xs.count cur := by
  have hpart := List.length_eq_countP_add_countP (· == cur) (l := xs.filter p)
  have hq : (xs.filter p).filter (fun a => decide (¬(a == cur) = true)) = xs.filter q := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases hx : x = cur
    · subst hx
      simp [hqc]
    · simp [beq_eq_false_iff_ne.mpr hx, heq x hx]
  rw [← List.count_eq_countP, List.count_filter hpc, List.countP_eq_length_filter, hq] at hpart
  omega

private theorem list_count_add_one_le_filter_length {α : Type*} [BEq α] [LawfulBEq α]
    (p : α → Bool) {cur w : α} (hwc : w ≠ cur) (hpc : p cur = true) (hpw : p w = true)
    {xs : List α} (hw : w ∈ xs) :
    xs.count cur + 1 ≤ (xs.filter p).length := by
  let q : α → Bool := fun x => p x && !(x == cur)
  have hsplit := list_filter_length_split_single p q hpc
    (by simp only [q, beq_self_eq_true, Bool.not_true, Bool.and_false])
    (fun x hx => by simp [q, beq_eq_false_iff_ne.mpr hx]) xs
  have hmem : w ∈ xs.filter q :=
    List.mem_filter.mpr ⟨hw, by simp [q, hpw, beq_eq_false_iff_ne.mpr hwc]⟩
  have hpos := List.length_pos_of_mem hmem
  omega

/-! ## Enqueue invariant preservation -/

private theorem adj_length_le_m (G : SimpleStochasticGame) (u : Fin G.n) :
    (G.adj u).length ≤ G.m := by
  have h1 := ssgOffset_succ G u.isLt
  have h2 := ssgOffset_le_m (G := G) (u := u.val + 1) u.isLt
  rw [Fin.eta u u.isLt] at h1
  omega

private theorem enqueue_mem_eq {inst : SSGInstance} {qt : ℕ} {v : Fin inst.game.n}
    {t t' : Memory.State} (hqt_lt : qt < inst.game.n)
    (hm_other : ∀ a, a ≠ queueBase (pInst inst) + qt → a ≠ rankBase (pInst inst) + v.val →
      a ≠ stratBase (pInst inst) + v.val → a ≠ degBase (pInst inst) + v.val →
      t'.mem a = t.mem a) :
    (∀ i < qt, t'.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i)) ∧
    (∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (rankBase (pInst inst) + u.val) = t.mem (rankBase (pInst inst) + u.val)) ∧
    (∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val)) ∧
    (∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (degBase (pInst inst) + u.val) = t.mem (degBase (pInst inst) + u.val)) := by
  have hv := v.isLt
  refine ⟨fun i hi => hm_other _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega),
    fun u huv => ?_, fun u huv => ?_, fun u huv => ?_⟩ <;>
  · have := u.isLt
    have := Fin.val_ne_of_ne huv
    exact hm_other _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)

private theorem enqueue_attr_core
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {t t' : Memory.State} {v : Fin inst.game.n}
    (hc : AttrCoreInv inst π tLvl qh qt t)
    (ht : tLvl ≤ inst.game.r) (hqh_le : qh ≤ qt) (hqt_lt : qt < inst.game.n)
    (hv_rk0 : t.mem (rankBase (pInst inst) + v.val) = 0)
    (hv_rk : inst.game.permRank π v = inst.game.r + 1 - tLvl)
    (hm_q_last : t'.mem (queueBase (pInst inst) + qt) = v.val)
    (hm_rk_eq : t'.mem (rankBase (pInst inst) + v.val) = inst.game.r + 1 - tLvl)
    (hm_other : ∀ a, a ≠ queueBase (pInst inst) + qt → a ≠ rankBase (pInst inst) + v.val →
      a ≠ stratBase (pInst inst) + v.val → a ≠ degBase (pInst inst) + v.val →
      t'.mem a = t.mem a)
    (hmax_new : inst.game.vtype v = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + v.val) = w.val ∧
        w ∈ inst.game.adj v ∧
        t.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        inQPrefix (pInst inst) qt t w.val)
    (hmin_new : inst.game.vtype v = .min →
      ∀ w ∈ inst.game.adj v, inQPrefix (pInst inst) qt t w.val) :
    AttrCoreInv inst π tLvl qh (qt + 1) t' := by
  obtain ⟨hm_q_lt, hm_rk_ne, hm_st_ne, hm_dg_ne⟩ := enqueue_mem_eq hqt_lt hm_other
  have hv_not_q : ∀ i < qt, t.mem (queueBase (pInst inst) + i) ≠ v.val := fun i hi heq => by
    have := (hc.rk_pos_iff v).mpr ⟨i, hi, heq⟩
    omega
  refine ⟨fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
      (fun hlt => hm_q_lt i hlt ▸ hc.q_lt i hlt) (fun h => h ▸ hm_q_last.symm ▸ v.isLt),
    ?_,
    fun u => by_cases (fun huv : u = v => huv ▸ hm_rk_eq.symm ▸ Nat.sub_le _ _)
      (fun huv => hm_rk_ne u huv ▸ hc.rk_le u),
    ?_,
    fun u hpos => by_cases (fun huv : u = v => huv ▸ hm_rk_eq.symm ▸ le_rfl)
      (fun huv => hm_rk_ne u huv ▸ hc.rk_ge_lvl u (hm_rk_ne u huv ▸ hpos)),
    fun u => by_cases (fun huv : u = v => by rw [huv, hm_rk_eq, hv_rk])
      (fun huv => hm_rk_ne u huv ▸ hc.rk_gt_iff u),
    fun u hgt => by_cases (fun huv : u = v => by
        rw [huv, hm_rk_eq] at hgt
        omega)
      (fun huv => (inQPrefix_congr fun i hi => hm_q_lt i (lt_of_lt_of_le hi hqh_le)).mpr
        (hc.rk_gt_popped u (hm_rk_ne u huv ▸ hgt))),
    fun u hpos => by_cases (fun huv : u = v => huv ▸ hm_rk_eq.trans hv_rk.symm)
      (fun huv => (hm_rk_ne u huv).trans (hc.rk_sound u (hm_rk_ne u huv ▸ hpos))),
    fun u hvt_u hrk_u => by
      have huv : u ≠ v := fun h => by
        rw [h, hm_rk_eq] at hrk_u
        omega
      exact hm_dg_ne u huv ▸ hc.deg_pos u hvt_u (hm_rk_ne u huv ▸ hrk_u),
    ?_, ?_,
    fun i hi c u hqi hvt_u hc_adj => by_cases
      (fun huv : u = v => huv ▸ hm_rk_eq.symm ▸ Nat.sub_pos_of_lt (Nat.lt_succ_of_le ht))
      (fun huv => hm_rk_ne u huv ▸ hc.max_popped_closed i hi c u
        ((hm_q_lt i (lt_of_lt_of_le hi hqh_le)).symm.trans hqi) hvt_u hc_adj)⟩
  · intro i hi j hj heq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact hc.q_inj i hi' j hj' (by rwa [hm_q_lt i hi', hm_q_lt j hj'] at heq)
    · exact absurd ((hm_q_lt i hi').symm.trans (heq.trans hm_q_last)) (hv_not_q i hi')
    · exact absurd ((hm_q_lt j hj').symm.trans (heq.symm.trans hm_q_last)) (hv_not_q j hj')
    · rfl
  · intro u
    rw [inQPrefix_succ_of_congr hm_q_lt, hm_q_last]
    by_cases huv : u = v
    · subst huv
      rw [hm_rk_eq]
      exact ⟨fun _ => Or.inr rfl, fun _ => by omega⟩
    · rw [hm_rk_ne u huv, hc.rk_pos_iff u]
      exact ⟨Or.inl, fun h => h.resolve_right (Fin.val_ne_of_ne huv).symm⟩
  · intro i hi u hqi hvt_u
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hm_q_lt i hlt] at hqi
      have huv : u ≠ v := fun h => hv_not_q i hlt (h ▸ hqi)
      obtain ⟨w', hsw, hwa, hrw, hqw⟩ := hc.max_witness i hlt u hqi hvt_u
      have hwv : w' ≠ v := fun h => by
        obtain ⟨j, hj, hqj⟩ := hqw
        exact hv_not_q j (lt_trans hj hlt) (h ▸ hqj)
      exact ⟨w', (hm_st_ne u huv).trans hsw, hwa,
        (hm_rk_ne w' hwv).trans (hrw.trans (hm_rk_ne u huv).symm),
        (inQPrefix_congr fun j hj => hm_q_lt j (lt_trans hj hlt)).mpr hqw⟩
    · have huv : u = v := Fin.ext (hm_q_last.symm.trans hqi).symm
      subst huv
      obtain ⟨w', hsw, hwa, hrw, j, hj, hqj⟩ := hmax_new hvt_u
      have hwv : w' ≠ u := fun h => hv_not_q j hj (h ▸ hqj)
      exact ⟨w', hsw, hwa, (hm_rk_ne w' hwv).trans (hrw.trans hm_rk_eq.symm),
        j, hj, (hm_q_lt j hj).trans hqj⟩
  · intro i hi u hqi hvt_u w' hw'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (inQPrefix_congr fun j hj => hm_q_lt j (lt_trans hj hlt)).mpr
        (hc.min_witness i hlt u ((hm_q_lt i hlt).symm.trans hqi) hvt_u w' hw')
    · have huv : u = v := Fin.ext (hm_q_last.symm.trans hqi).symm
      subst huv
      exact (inQPrefix_congr hm_q_lt).mpr (hmin_new hvt_u w' hw')

private theorem AttrQueueInv.enqueue
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {t t' : Memory.State} {v : Fin inst.game.n}
    (hq : AttrQueueInv inst π tLvl qh qt t)
    (ht : tLvl ≤ inst.game.r) (hqt_lt : qt < inst.game.n)
    (hv_rk0 : t.mem (rankBase (pInst inst) + v.val) = 0)
    (hv_rk : inst.game.permRank π v = inst.game.r + 1 - tLvl)
    (hm_q_last : t'.mem (queueBase (pInst inst) + qt) = v.val)
    (hm_rk_eq : t'.mem (rankBase (pInst inst) + v.val) = inst.game.r + 1 - tLvl)
    (hm_other : ∀ a, a ≠ queueBase (pInst inst) + qt → a ≠ rankBase (pInst inst) + v.val →
      a ≠ stratBase (pInst inst) + v.val → a ≠ degBase (pInst inst) + v.val →
      t'.mem a = t.mem a)
    (hmax_new : inst.game.vtype v = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + v.val) = w.val ∧
        w ∈ inst.game.adj v ∧
        t.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        inQPrefix (pInst inst) qt t w.val)
    (hmin_new : inst.game.vtype v = .min →
      ∀ w ∈ inst.game.adj v, inQPrefix (pInst inst) qt t w.val) :
    AttrQueueInv inst π tLvl qh (qt + 1) t' := by
  obtain ⟨hm_q_lt, hm_rk_ne, _, hm_dg_ne⟩ := enqueue_mem_eq hqt_lt hm_other
  refine ⟨enqueue_attr_core hq.toAttrCoreInv ht hq.qh_le hqt_lt hv_rk0 hv_rk hm_q_last hm_rk_eq
    hm_other hmax_new hmin_new, Nat.le_succ_of_le hq.qh_le, hqt_lt, fun u hvt_u hrk_u => ?_⟩
  have huv : u ≠ v := fun h => by
    rw [h, hm_rk_eq] at hrk_u
    omega
  rw [hm_dg_ne u huv, hq.deg_eq u hvt_u (hm_rk_ne u huv ▸ hrk_u)]
  have hq_congr (w : Fin inst.game.n) :
      inQPrefix (pInst inst) qh t' w.val ↔ inQPrefix (pInst inst) qh t w.val :=
    inQPrefix_congr fun i hi => hm_q_lt i (lt_of_lt_of_le hi hq.qh_le)
  simp only [hq_congr]

private theorem AttrEdgeInv.enqueue
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t t' : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (ht : tLvl ≤ inst.game.r) (hst2_lt : st.2 < inst.game.n)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hrk0 : t.mem (rankBase (pInst inst) + pred.val) = 0)
    (hpred_rk : inst.game.permRank π pred = inst.game.r + 1 - tLvl)
    (hm_q_last : t'.mem (queueBase (pInst inst) + st.2) = pred.val)
    (hm_rk_eq : t'.mem (rankBase (pInst inst) + pred.val) = inst.game.r + 1 - tLvl)
    (hm_other : ∀ a, a ≠ queueBase (pInst inst) + st.2 → a ≠ rankBase (pInst inst) + pred.val →
      a ≠ stratBase (pInst inst) + pred.val → a ≠ degBase (pInst inst) + pred.val →
      t'.mem a = t.mem a)
    (hmax_new : inst.game.vtype pred = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + pred.val) = w.val ∧
        w ∈ inst.game.adj pred ∧
        t.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        inQPrefix (pInst inst) st.2 t w.val)
    (hmin_new : inst.game.vtype pred = .min →
      ∀ w ∈ inst.game.adj pred, inQPrefix (pInst inst) st.2 t w.val) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2 + 1) t' := by
  obtain ⟨hm_q_lt, hm_rk_ne, _, hm_dg_ne⟩ := enqueue_mem_eq hst2_lt hm_other
  have hst1 := hE.st1_eq
  have hqh := hE.qh_lt
  refine ⟨enqueue_attr_core hE.toAttrCoreInv ht (Nat.le_of_lt hqh) hst2_lt hrk0 hpred_rk hm_q_last
    hm_rk_eq hm_other hmax_new hmin_new, by omega, Nat.lt_succ_of_lt hqh, hst2_lt,
    fun i hi => (hm_q_lt i (by omega)).trans (hE.q_pref i hi),
    fun u hvt_u hrk_u => ?_, fun u hvt_u hum => ?_, fun u hpos => ?_⟩
  · have hup : u ≠ pred := fun h => by
      rw [h, hm_rk_eq] at hrk_u
      omega
    rw [hm_dg_ne u hup, revEdgePref_succ, hpred_s, List.count_append, List.count_singleton,
      beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hup).symm]
    simpa using hE.deg_eq u hvt_u (hm_rk_ne u hup ▸ hrk_u)
  · rw [revEdgePref_succ, hpred_s, List.mem_append, List.mem_singleton] at hum
    by_cases hup : u = pred
    · rw [hup, hm_rk_eq]
      omega
    · rw [hm_rk_ne u hup]
      exact hE.pref_closed u hvt_u (hum.resolve_right (Fin.val_ne_of_ne hup))
  · have hup : u ≠ pred := fun h => by
      have hkp := hE.rk_keep u hpos
      rw [h] at hkp hpos
      omega
    exact (hm_rk_ne u hup).trans (hE.rk_keep u hpos)

/-! ## Edge-step and queue-pop specifications -/

private theorem attrEdgeStep_branch3 {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hvt3 : inst.game.vtype pred = .min)
    (hdg_gt1 : 1 < t.mem (degBase (pInst inst) + pred.val)) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2)
      ⟨Function.update t.mem (degBase (pInst inst) + pred.val)
        (t.mem (degBase (pInst inst) + pred.val) - 1), t.frontier⟩ := by
  have hp_lt := pred.isLt
  set m' := Function.update t.mem (degBase (pInst inst) + pred.val)
    (t.mem (degBase (pInst inst) + pred.val) - 1)
  have hm_q : ∀ i, m' (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i) :=
    fun _ => Function.update_of_ne (by wram_omega) _ _
  have hm_rk : ∀ u : Fin inst.game.n,
      m' (rankBase (pInst inst) + u.val) = t.mem (rankBase (pInst inst) + u.val) := fun u => by
    have := u.isLt
    exact Function.update_of_ne (by wram_omega) _ _
  have hm_st : ∀ u : Fin inst.game.n,
      m' (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val) := fun u => by
    have := u.isLt
    exact Function.update_of_ne (by wram_omega) _ _
  have hst1 := hE.st1_eq
  refine ⟨⟨fun i hi => by simpa only [hm_q] using hE.q_lt i hi,
    fun i hi j hj heq => hE.q_inj i hi j hj (by simpa only [hm_q] using heq),
    fun u => by simpa only [hm_rk] using hE.rk_le u,
    fun u => by simpa only [inQPrefix, hm_rk, hm_q] using hE.rk_pos_iff u,
    fun u hpos => by simpa only [hm_rk] using hE.rk_ge_lvl u (by simpa only [hm_rk] using hpos),
    fun u => by simpa only [hm_rk] using hE.rk_gt_iff u,
    fun u hgt => by
      simpa only [inQPrefix, hm_q] using hE.rk_gt_popped u (by simpa only [hm_rk] using hgt),
    fun u hpos => by simpa only [hm_rk] using hE.rk_sound u (by simpa only [hm_rk] using hpos),
    fun u hvt_u hrk_u => ?_,
    fun i hi u hqi hvt_u => by
      simpa only [inQPrefix, hm_st, hm_rk, hm_q] using
        hE.max_witness i hi u (by simpa only [hm_q] using hqi) hvt_u,
    fun i hi u hqi hvt_u w' hw' => by
      simpa only [inQPrefix, hm_q] using
        hE.min_witness i hi u (by simpa only [hm_q] using hqi) hvt_u w' hw',
    fun i hi c u hqi hvt_u hc => by
      simpa only [hm_rk] using
        hE.max_popped_closed i hi c u (by simpa only [hm_q] using hqi) hvt_u hc⟩,
    by omega, hE.qh_lt, hE.st2_le, fun i hi => by simpa only [hm_q] using hE.q_pref i hi,
    fun u hvt_u hrk_u => ?_, fun u hvt_u hum => ?_,
    fun u hpos => by simpa only [hm_rk] using hE.rk_keep u hpos⟩
  · dsimp only at hrk_u ⊢
    rw [hm_rk] at hrk_u
    dsimp only [m']
    by_cases hup : u = pred
    · subst hup
      rw [Function.update_self]
      omega
    · have := Fin.val_ne_of_ne hup
      rw [Function.update_of_ne (by omega)]
      exact hE.deg_pos u hvt_u hrk_u
  · dsimp only at hrk_u ⊢
    rw [hm_rk] at hrk_u
    dsimp only [m']
    rw [revEdgePref_succ, hpred_s, List.count_append, List.count_singleton]
    by_cases hup : u = pred
    · subst hup
      have hdg := hE.deg_eq u hvt_u hrk_u
      simp only [beq_self_eq_true, ↓reduceIte, Function.update_self]
      omega
    · have hne := Fin.val_ne_of_ne hup
      rw [Function.update_of_ne (by omega), beq_eq_false_iff_ne.mpr hne.symm]
      simpa using hE.deg_eq u hvt_u hrk_u
  · dsimp only
    rw [hm_rk u]
    rw [revEdgePref_succ, hpred_s, List.mem_append, List.mem_singleton] at hum
    rcases hum with hprev | hnew
    · exact hE.pref_closed u hvt_u hprev
    · exact absurd ((Fin.ext hnew ▸ hvt_u).symm.trans hvt3) (by decide)

private theorem attrEdgeStep_min_all_in {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hrev : RevCSRIntact inst s)
    (he0 : e0 = s.mem (revOffBase (pInst inst) + cur.val))
    (hd : d < s.mem (revOffBase (pInst inst) + (cur.val + 1)) - e0)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hcur_q : s.mem (queueBase (pInst inst) + qh) = cur.val)
    (hcur_not_prev : ∀ i < qh, s.mem (queueBase (pInst inst) + i) ≠ cur.val)
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (hrk0 : t.mem (rankBase (pInst inst) + pred.val) = 0)
    (hvt : inst.game.vtype pred = .min)
    (hdg1 : t.mem (degBase (pInst inst) + pred.val) = 1) :
    ∀ w ∈ inst.game.adj pred, inQPrefix (pInst inst) (qh + 1) t w.val := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  intro w hw_adj
  by_cases hwc : w = cur
  · subst w
    exact ⟨qh, Nat.lt_succ_self qh, (hE.q_pref qh (Nat.lt_succ_self qh)).trans hcur_q⟩
  · by_contra hnot
    have hnot_s : ¬inQPrefix p qh s w.val := fun ⟨i, hi, heq⟩ =>
      hnot ⟨i, Nat.lt_succ_of_lt hi, (hE.q_pref i (Nat.lt_succ_of_lt hi)).trans heq⟩
    have hcur_cnt : (revEdgePref p s e0 d).count pred.val + 1 ≤ (inst.game.adj pred).count cur := by
      have hcnt_all : (revEdgePref p s e0 (e1 - e0)).count pred.val =
          (inst.game.adj pred).count cur :=
        he0 ▸ hrev.edge_count cur pred
      have htake : List.range (d + 1) = (List.range (e1 - e0)).take (d + 1) := by
        rw [List.take_range, Nat.min_eq_left (by omega)]
      have hsub : (revEdgePref p s e0 (d + 1)).Sublist (revEdgePref p s e0 (e1 - e0)) := by
        simpa [revEdgePref, htake] using (List.take_sublist (d + 1) (List.range (e1 - e0))).map _
      have hle := hsub.count_le pred.val
      rw [hcnt_all, revEdgePref_succ, hpred_s, List.count_append, List.count_singleton_self] at hle
      exact hle
    have hnot_c : ¬inQPrefix p qh s cur.val := fun ⟨i, hi, heq⟩ => hcur_not_prev i hi heq
    have hfilt_ge := list_count_add_one_le_filter_length
      (fun x : Fin inst.game.n => decide (¬inQPrefix p qh s x.val))
      hwc (decide_eq_true hnot_c) (decide_eq_true hnot_s) hw_adj
    have hdeq := hE.deg_eq pred hvt hrk0
    dsimp only [p] at hdeq hcur_cnt hfilt_ge hdg1
    omega

private theorem attrEdgeStep_skip {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hmin_ne : ∀ u, inst.game.vtype u = .min →
      t.mem (rankBase (pInst inst) + u.val) = 0 → u ≠ pred)
    (hmax_ok : inst.game.vtype pred = .max → 0 < t.mem (rankBase (pInst inst) + pred.val)) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2) t := by
  refine ⟨hE.toAttrCoreInv, by rw [hE.st1_eq, Nat.add_assoc], hE.qh_lt, hE.st2_le, hE.q_pref,
    fun u hvt_u hrk_u => ?_, fun u hvt_u hum => ?_, hE.rk_keep⟩
  · rw [revEdgePref_succ, hpred_s, List.count_append, List.count_singleton,
      beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne (hmin_ne u hvt_u hrk_u)).symm]
    simpa using hE.deg_eq u hvt_u hrk_u
  · rw [revEdgePref_succ, hpred_s, List.mem_append, List.mem_singleton] at hum
    rcases hum with hprev | hnew
    · exact hE.pref_closed u hvt_u hprev
    · rw [Fin.ext hnew]
      exact hmax_ok (Fin.ext hnew ▸ hvt_u)

private theorem attrEdgeStep_spec {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (hrev : RevCSRIntact inst s)
    (hrev_t : ∀ a, revEdgeBase (pInst inst) ≤ a → a < permBase (pInst inst) → t.mem a = s.mem a)
    (ht : tLvl ≤ inst.game.r)
    (he0 : e0 = s.mem (revOffBase (pInst inst) + cur.val))
    (hd : d < s.mem (revOffBase (pInst inst) + (cur.val + 1)) - e0)
    (hcur_q : s.mem (queueBase (pInst inst) + qh) = cur.val)
    (hcur_not_prev : ∀ i < qh, s.mem (queueBase (pInst inst) + i) ≠ cur.val)
    (hcur_rk_eq : s.mem (rankBase (pInst inst) + cur.val) = inst.game.r + 1 - tLvl)
    (hcur_permRank : inst.game.permRank π cur = inst.game.r + 1 - tLvl)
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t) :
    AttrEdgeSafe w ((pInst inst, cur.val, inst.game.r + 1 - tLvl), st) t ∧
      Memory.FramedTriple w t
        (attrEdgeStep ((pInst inst, cur.val, inst.game.r + 1 - tLvl), st)) 9
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        (AttrEdgeInv inst π tLvl qh cur e0 s (d + 1)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, hrn, _, hfr⟩ := ht_base
  let lvl := p.r + 1 - tLvl
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  have he1_le_m : e1 ≤ p.m := hrev.off_le_m cur.isLt
  have hed_lt_m : e0 + d < p.m := by omega
  have hst1_lt_m : st.1 < p.m := hE.st1_eq.symm ▸ hed_lt_m
  let pred : Fin inst.game.n := ⟨s.mem (revEdgeBase p + (e0 + d)), hrev.edge_lt _ hed_lt_m⟩
  have hpred_eq : t.mem (revEdgeBase p + st.1) = pred.val :=
    hE.st1_eq.symm ▸ hrev_t _ (by wram_omega) (by wram_omega)
  have hpred_isLt := pred.isLt
  have hcur_isLt := cur.isLt
  have hqh_lt := hE.qh_lt
  have hst2_le := hE.st2_le
  have hdg_ge1 : t.mem (rankBase p + t.mem (revEdgeBase p + st.1)) = 0 →
      t.mem (vtypeAddr (t.mem (revEdgeBase p + st.1))) = 3 →
      1 ≤ t.mem (degBase p + t.mem (revEdgeBase p + st.1)) := fun hrk0 hvt3 => by
    rw [hpred_eq] at hrk0 hvt3 ⊢
    exact hE.deg_pos pred ((vtype_tag_eq_iff _).2.2.2.1.mp (ht_in.vtype pred ▸ hvt3)) hrk0
  refine ⟨⟨ht_base, hst1_lt_m, hst2_le, hpred_eq.symm ▸ hpred_isLt, hdg_ge1⟩, ?_⟩
  have hcur_adj : cur ∈ inst.game.adj pred := by
    have hcnt : (revEdgePref p s e0 (e1 - e0)).count pred.val = (inst.game.adj pred).count cur :=
      he0 ▸ hrev.edge_count cur pred
    exact List.count_pos_iff.mp (hcnt ▸ List.count_pos_iff.mpr
      (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))
  have hpred_not_gt : t.mem (rankBase p + pred.val) = 0 →
      ¬(lvl < inst.game.permRank π pred) := fun hrk0 hgt =>
    Nat.not_lt_of_ge (hrk0 ▸ Nat.zero_le _) ((hE.rk_gt_iff pred).mpr hgt)
  have hfit_lvl : Fits w (inst.game.r + 1 - tLvl) := hw.of_le (by wram_omega)
  have hfit_cur : Fits w cur.val := hw.of_le (by wram_omega)
  have hfit_pred : Fits w pred.val := hw.of_le (by wram_omega)
  unfold attrEdgeStep
  by_cases hrk0 : t.mem (rankBase p + pred.val) = 0
  · have hst2_lt := hE.toAttrCoreInv.qt_lt_of_rk_zero hst2_le hrk0
    have hvt_eq : t.mem (vtypeAddr pred.val) = (inst.game.vtype pred).tag := ht_in.vtype pred
    by_cases hvt2_tag : t.mem (vtypeAddr pred.val) = 2
    · have hvt2 : inst.game.vtype pred = .max :=
        (vtype_tag_eq_iff _).2.2.1.mp (hvt_eq.symm.trans hvt2_tag)
      have hpred_rk : inst.game.permRank π pred = lvl := permRank_eq_of_mem_permAttr ht
        (hpred_not_gt hrk0) (mem_permAttr_of_max_step hvt2 hcur_adj
          ((inst.game.lt_permRank_iff_mem_permAttr π cur (Nat.sub_le _ _)).mp (by omega)))
      framed_triple [hpred_eq, hrk0, hvt2_tag]
      refine hE.enqueue ht hst2_lt rfl hrk0 hpred_rk (Function.update_self _ _ _) (by update_simp)
        (fun a h1 h2 h3 _ =>
          ((Function.update_of_ne h1 _ _).trans (Function.update_of_ne h3 _ _)).trans
            (Function.update_of_ne h2 _ _))
        (fun _ => ⟨cur, by update_simp, hcur_adj,
          (hE.rk_keep cur (hcur_rk_eq.symm ▸ Nat.sub_pos_of_lt (Nat.lt_succ_of_le ht))).trans
            hcur_rk_eq,
          qh, hqh_lt, (hE.q_pref qh (Nat.lt_succ_self qh)).trans hcur_q⟩)
        (fun h => absurd (hvt2.symm.trans h) (by decide))
    · by_cases hvt3_tag : t.mem (vtypeAddr pred.val) = 3
      · have hvt3 : inst.game.vtype pred = .min :=
          (vtype_tag_eq_iff _).2.2.2.1.mp (hvt_eq.symm.trans hvt3_tag)
        have hdg_le : t.mem (degBase p + pred.val) ≤ p.m :=
          (Nat.le_of_add_right_le (hE.deg_eq pred hvt3 hrk0).le).trans
            ((List.length_filter_le _ _).trans (adj_length_le_m inst.game pred))
        have hfit_dg : Fits w (t.mem (degBase p + pred.val) - 1) := hw.of_le (by wram_omega)
        by_cases hdg0 : t.mem (degBase p + pred.val) - 1 = 0
        · have hdg1 : t.mem (degBase p + pred.val) = 1 :=
            Nat.le_antisymm (Nat.le_of_sub_eq_zero hdg0) (hE.deg_pos pred hvt3 hrk0)
          have hall_in := attrEdgeStep_min_all_in hrev he0 hd rfl hcur_q hcur_not_prev hE hrk0
            hvt3 hdg1
          have hpred_rk : inst.game.permRank π pred = lvl := permRank_eq_of_mem_permAttr ht
            (hpred_not_gt hrk0) (mem_permAttr_of_min_step hvt3 fun w hw_adj => by
              obtain ⟨j, hj, hqj⟩ := hall_in w hw_adj
              have hw_pos := (hE.rk_pos_iff w).mpr ⟨j, by omega, hqj⟩
              have hw_ge := hE.rk_sound w hw_pos ▸ hE.rk_ge_lvl w hw_pos
              exact (inst.game.lt_permRank_iff_mem_permAttr π w (Nat.sub_le _ _)).mp (by omega))
          framed_triple [hpred_eq, hrk0, hvt2_tag, hvt3_tag, hdg0]
          refine hE.enqueue ht hst2_lt rfl hrk0 hpred_rk
            (Function.update_self _ _ _) (by update_simp)
            (fun a h1 h2 _ h4 =>
              ((Function.update_of_ne h1 _ _).trans (Function.update_of_ne h2 _ _)).trans
                (Function.update_of_ne h4 _ _))
            (fun h => absurd (hvt3.symm.trans h) (by decide))
            (fun _ w' hw' => by
              obtain ⟨j, hj, hqj⟩ := hall_in w' hw'
              exact ⟨j, by omega, hqj⟩)
        · framed_triple [hpred_eq, hrk0, hvt2_tag, hvt3_tag, hdg0]
          exact attrEdgeStep_branch3 hE rfl hvt3
            (Nat.lt_of_le_of_ne (hE.deg_pos pred hvt3 hrk0) fun h => hdg0 (h ▸ rfl))
      · framed_triple [hpred_eq, hrk0, hvt2_tag, hvt3_tag]
        have hvt_ne2 : inst.game.vtype pred ≠ .max := fun h =>
          hvt2_tag (hvt_eq.trans ((vtype_tag_eq_iff _).2.2.1.mpr h))
        have hvt_ne3 : inst.game.vtype pred ≠ .min := fun h =>
          hvt3_tag (hvt_eq.trans ((vtype_tag_eq_iff _).2.2.2.1.mpr h))
        exact attrEdgeStep_skip (pred := pred) hE rfl
          (fun u hvt_u _ h => hvt_ne3 (h ▸ hvt_u)) (fun h => absurd h hvt_ne2)
  · framed_triple [hpred_eq, hrk0]
    exact attrEdgeStep_skip (pred := pred) hE rfl
      (fun _ _ hrk_u h => hrk0 (h ▸ hrk_u)) (fun _ => Nat.pos_of_ne_zero hrk0)

private theorem attrPopBody_spec {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {s : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s) (hin : InputIntact inst s)
    (hrev : RevCSRIntact inst s) (ht : tLvl ≤ inst.game.r)
    (hinv : AttrQueueInv inst π tLvl qh qt s) (hlt : qh < qt) :
    AttrPopSafe w ((pInst inst, inst.game.r + 1 - tLvl), (qh, qt)) s ∧
      let cur : Fin inst.game.n := ⟨s.mem (queueBase (pInst inst) + qh), hinv.q_lt qh hlt⟩
      Memory.FramedTriple w s (attrPopBody ((pInst inst, inst.game.r + 1 - tLvl), (qh, qt)))
        (3 + 9 * (revAdj inst.game cur).length)
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun st t =>
          st.1 = qh + 1 ∧ AttrQueueInv inst π tLvl (qh + 1) st.2 t ∧
          (∀ i < qh + 1, t.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + i)) ∧
          (∀ u : Fin inst.game.n, 0 < s.mem (rankBase (pInst inst) + u.val) →
            t.mem (rankBase (pInst inst) + u.val) = s.mem (rankBase (pInst inst) + u.val)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, hrn, _, hfr⟩ := hbase
  let cur : Fin inst.game.n := ⟨s.mem (queueBase p + qh), hinv.q_lt qh hlt⟩
  let e0 := s.mem (revOffBase p + cur.val)
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  have he1_eq : e1 = e0 + (revAdj inst.game cur).length := hrev.off_succ cur
  have he_le : e0 ≤ e1 := by omega
  have he1_le_m : e1 ≤ p.m := hrev.off_le_m cur.isLt
  have hdiff : e1 - e0 = (revAdj inst.game cur).length := by omega
  have hcur_not_prev : ∀ i < qh, s.mem (queueBase p + i) ≠ cur.val := fun i hi h =>
    Nat.ne_of_lt hi (hinv.q_inj i (lt_trans hi hlt) qh hlt h)
  have hcur_rk_pos : 0 < s.mem (rankBase p + cur.val) :=
    (hinv.rk_pos_iff cur).mpr ⟨qh, hlt, rfl⟩
  have hcur_rk_eq : s.mem (rankBase p + cur.val) = inst.game.r + 1 - tLvl := by
    have hge := hinv.rk_ge_lvl cur hcur_rk_pos
    have hnotgt : ¬(inst.game.r + 1 - tLvl < s.mem (rankBase p + cur.val)) := fun hgt => by
      obtain ⟨i, hi, heq⟩ := hinv.rk_gt_popped cur hgt
      exact hcur_not_prev i hi heq
    dsimp only [p] at *
    omega
  have hcur_permRank : inst.game.permRank π cur = inst.game.r + 1 - tLvl := by
    rw [← hinv.rk_sound cur hcur_rk_pos, hcur_rk_eq]
  have hedge := Memory.FramedTriple.iterate (w := w) (s := s)
    (d := (p, cur.val, inst.game.r + 1 - tLvl)) (n := e1 - e0) (a₀ := (e0, qt))
    (body := attrEdgeStep) (safe := AttrEdgeSafe) (c := 9)
    (S := Set.Ico (rankBase p) (reachBase p))
    (Q := fun st t => AttrQueueInv inst π tLvl (qh + 1) st.2 t ∧
      (∀ i < qh + 1, t.mem (queueBase p + i) = s.mem (queueBase p + i)) ∧
      (∀ u : Fin inst.game.n, 0 < s.mem (rankBase p + u.val) →
        t.mem (rankBase p + u.val) = s.mem (rankBase p + u.val)))
    (AttrEdgeInv inst π tLvl qh cur e0 s)
    ⟨hinv.toAttrCoreInv, by omega, hlt, hinv.qt_le, fun _ _ => rfl,
      fun u hvt hrk => by simpa [revEdgePref] using hinv.deg_eq u hvt hrk,
      fun _ _ h => by simp [revEdgePref] at h, fun _ _ => rfl⟩
    (fun d hd st t hE hmod =>
      attrEdgeStep_spec (ssgBaseSafe_of_modifies hbase hmod)
        (hin.of_modifies_Ico hfr hmod (by wram_omega)) hrev
        (fun a _ h2 => mem_eq_of_modifies_Ico_lt hfr hmod (by wram_omega) (by wram_omega))
        ht rfl hd rfl hcur_not_prev hcur_rk_eq hcur_permRank hE)
    (fun st t hE _ => by
      refine ⟨⟨⟨hE.q_lt, hE.q_inj, hE.rk_le, hE.rk_pos_iff, hE.rk_ge_lvl, hE.rk_gt_iff,
        fun u hgt => by
          obtain ⟨i, hi, heq⟩ := hE.rk_gt_popped u hgt
          exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩,
        hE.rk_sound, hE.deg_pos, hE.max_witness, hE.min_witness,
        fun i hi c u hqi hvt_u hc => ?_⟩, hE.qh_lt, hE.st2_le, fun u hvt_u hrk_u => ?_⟩,
        hE.q_pref, hE.rk_keep⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | hiq
        · exact hE.max_popped_closed i hlt' c u hqi hvt_u hc
        · subst i
          have hceq : c = cur := Fin.ext ((hE.q_pref qh (Nat.lt_succ_self qh)).symm.trans hqi).symm
          subst c
          exact hE.pref_closed u hvt_u (List.count_pos_iff.mp
            ((hrev.edge_count cur u).symm ▸ List.count_pos_iff.mpr hc))
      · have hdeq := hE.deg_eq u hvt_u hrk_u
        have hcnt_cur : (revEdgePref p s e0 (e1 - e0)).count u.val = (inst.game.adj u).count cur :=
          hrev.edge_count cur u
        have hqcur := hE.q_pref qh (Nat.lt_succ_self qh)
        have hfilt_split := list_filter_length_split_single
          (fun w : Fin inst.game.n => decide (¬inQPrefix p qh s w.val))
          (fun w : Fin inst.game.n => decide (¬inQPrefix p (qh + 1) t w.val))
          (decide_eq_true fun ⟨i, hi, heq⟩ => hcur_not_prev i hi heq)
          (decide_eq_false (not_not.mpr ⟨qh, Nat.lt_succ_self qh, hqcur⟩))
          (fun x hxc => by
            apply decide_eq_decide.mpr
            have hne : s.mem (queueBase p + qh) ≠ x.val := (Fin.val_ne_of_ne hxc).symm
            rw [inQPrefix_succ_of_congr (fun i hi => hE.q_pref i (Nat.lt_succ_of_lt hi)), hqcur]
            simp [hne, p])
          (inst.game.adj u)
        dsimp only [p] at hdeq hcnt_cur hfilt_split
        omega)
  have hqh_lt_n : qh < p.n := lt_of_lt_of_le hlt hinv.qt_le
  have hcur_isLt := cur.isLt
  obtain ⟨res, t', _, _, hft_edge, -, hpost⟩ := hedge.2.exists_eq
  refine ⟨⟨hbase, hqh_lt_n, hinv.qt_le, hinv.q_lt qh hlt, he_le, he1_le_m, hedge.1⟩, ?_⟩
  unfold attrPopBody
  have he1_addr : s.mem (revOffBase p + cur.val + 1) = e1 := by rw [Nat.add_assoc]
  framed_triple [he1_addr]
  dsimp only [cur, p] at hdiff ⊢
  omega

/-! ## Stage specifications for `runNestedAttrBFS` -/

private theorem attrResetLoop_spec {inst : SSGInstance} {w : ℕ} {s₀ : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀) :
    iterationSafe attrResetStep AttrResetSafe w (pInst inst) (pInst inst).n 0 s₀ ∧
      Memory.FramedTriple w s₀ (iterate attrResetStep (pInst inst) (pInst inst).n 0)
        (5 * (pInst inst).n) (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun _ t =>
          (∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0) ∧
          (∀ u : Fin inst.game.n,
            t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, hrn, _, hfr⟩ := hbase
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧
      (∀ u : Fin inst.game.n, u.val < k → t.mem (rankBase p + u.val) = 0) ∧
      (∀ u : Fin inst.game.n, u.val < k → t.mem (degBase p + u.val) = (inst.game.adj u).length))
    ⟨rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun k hk idx t ⟨hidx, hrk, hdg⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hin.of_modifies_Ico hfr hmod (by wram_omega)
      have hs0 : t.mem (offAddr p k) = ssgOffset inst.game k := ht_in.off ⟨k, by omega⟩
      have hs1 : t.mem (offAddr p (k + 1)) = ssgOffset inst.game (k + 1) :=
        ht_in.off ⟨k + 1, by omega⟩
      have hdiff : ssgOffset inst.game (k + 1) - ssgOffset inst.game k =
          (inst.game.adj ⟨k, hk⟩).length := by
        rw [ssgOffset_succ inst.game hk]
        omega
      have hle_m : (inst.game.adj ⟨k, hk⟩).length ≤ p.m := adj_length_le_m inst.game ⟨k, hk⟩
      refine ⟨⟨ht_base, hk, hs0.symm ▸ hs1.symm ▸ ssgOffset_mono (by omega)⟩, ?_⟩
      unfold attrResetStep
      have hfit0 : Fits w 0 := hw.of_le (by wram_omega)
      have hfit_deg : Fits w (inst.game.adj ⟨k, hk⟩).length := hw.of_le (by wram_omega)
      framed_triple [hs0, hs1, hdiff]
      refine ⟨rfl, fun u hu => ?_, fun u hu => ?_⟩
      · have := u.isLt
        by_cases huk : u.val = k
        · update_simp
        · update_simp
          exact hrk u (by omega)
      · have := u.isLt
        by_cases huk : u.val = k
        · update_simp
          exact congrArg (fun x => (inst.game.adj x).length) (Fin.ext huk.symm)
        · update_simp
          exact hdg u (by omega))
    (fun _ t ⟨_, hrk, hdg⟩ _ => ⟨fun u => hrk u u.isLt, fun u => hdg u u.isLt⟩)

/-- Remaining pop and reverse-edge budget, determined by the popped prefix alone. -/
private def attrPopPot (inst : SSGInstance) (head : ℕ) (t : Memory.State) : ℕ :=
  let p := pInst inst
  3 * (p.n - head) + 9 * ∑ u ∈ Finset.univ.filter (fun u : Fin inst.game.n =>
    ¬inQPrefix p head t u.val), (revAdj inst.game u).length

private theorem attrPopPot_congr {inst : SSGInstance} {head : ℕ} {s t : Memory.State}
    (h : ∀ i < head, s.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i)) :
    attrPopPot inst head s = attrPopPot inst head t := by
  have heq (u : Fin inst.game.n) := inQPrefix_congr (x := u.val) h
  simp only [attrPopPot, heq]

private theorem attrDrainQueue_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {tLvl qh qt : ℕ} {t_in : Memory.State}
    (ht : tLvl ≤ inst.game.r)
    (ht_base : ssgBaseSafe w (pInst inst) t_in) (ht_in : InputIntact inst t_in)
    (ht_rev : RevCSRIntact inst t_in) (hinv : AttrQueueInv inst π tLvl qh qt t_in) :
    whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe w
      (pInst inst, (pInst inst).r + 1 - tLvl) (pInst inst).n (qh, qt) t_in ∧
    ∃ c, Memory.FramedTriple w t_in
      (boundedWhile (fun _ st => st.1 < st.2) attrPopBody
        (pInst inst, (pInst inst).r + 1 - tLvl) (pInst inst).n (qh, qt))
      c
      (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
      fun st t => st.1 = st.2 ∧ AttrQueueInv inst π tLvl st.1 st.2 t ∧
        c + attrPopPot inst st.1 t ≤ attrPopPot inst qh t_in ∧
        ∀ u : Fin inst.game.n, 0 < t_in.mem (rankBase (pInst inst) + u.val) →
          t.mem (rankBase (pInst inst) + u.val) = t_in.mem (rankBase (pInst inst) + u.val) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  obtain ⟨hsafe, c, hcost⟩ := framedTriple_boundedWhile_potential (w := w)
    (d := (p, p.r + 1 - tLvl)) (guard := fun _ st => st.1 < st.2) (body := attrPopBody)
    (safe := AttrPopSafe) (S := Set.Ico (rankBase p) (reachBase p)) (N := p.n) (a₀ := (qh, qt))
    (inv := fun st t => ssgBaseSafe w p t ∧ InputIntact inst t ∧ RevCSRIntact inst t ∧
      AttrQueueInv inst π tLvl st.1 st.2 t ∧
      ∀ u : Fin inst.game.n, 0 < t_in.mem (rankBase p + u.val) →
        t.mem (rankBase p + u.val) = t_in.mem (rankBase p + u.val))
    (rank := fun st _ => p.n - st.1) (pot := fun st t => attrPopPot inst st.1 t)
    (fun st t ⟨hb, hi, hr, hq, hkeep⟩ hg => by
      obtain ⟨hsafe, hft⟩ := attrPopBody_spec hb hi hr ht hq hg
      let cur : Fin inst.game.n := ⟨t.mem (queueBase p + st.1), hq.q_lt st.1 hg⟩
      refine ⟨hsafe, 3 + 9 * (revAdj inst.game cur).length, ?_⟩
      refine hft.weaken Set.Subset.rfl fun st' t' ⟨hst1', hq', hq_same, hrk_same⟩ hmod' => ?_
      let U : Finset (Fin inst.game.n) := Finset.univ.filter fun u => ¬inQPrefix p st.1 t u.val
      let U' : Finset (Fin inst.game.n) := Finset.univ.filter fun u => ¬inQPrefix p st'.1 t' u.val
      have hqcur := hq_same st.1 (Nat.lt_succ_self st.1)
      have hcur_not_prev : ¬inQPrefix p st.1 t cur.val := fun ⟨i, hi, heq⟩ =>
        Nat.ne_of_lt hi (hq.q_inj i (lt_trans hi hg) st.1 hg heq)
      have hU_eq : U = insert cur U' := by
        ext u
        simp only [U, U', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hst1']
        rw [inQPrefix_succ_of_congr (fun i hi => hq_same i (Nat.lt_succ_of_lt hi)), hqcur]
        by_cases huc : u = cur
        · simp [huc, cur, hcur_not_prev]
        · have hne : t.mem (queueBase p + st.1) ≠ u.val := (Fin.val_ne_of_ne huc).symm
          simp [huc, hne, p]
      have hcur_not : cur ∉ U' := by
        simp only [U', Finset.mem_filter, Finset.mem_univ, true_and, hst1', not_not]
        exact ⟨st.1, Nat.lt_succ_self st.1, hqcur⟩
      have hsum_drop : (∑ u ∈ U, (revAdj inst.game u).length) =
          (revAdj inst.game cur).length + ∑ u ∈ U', (revAdj inst.game u).length := by
        rw [hU_eq, Finset.sum_insert hcur_not]
      have hst1_lt : st.1 < p.n := lt_of_lt_of_le hg hq.qt_le
      refine ⟨⟨ssgBaseSafe_of_modifies hb hmod',
        hi.of_modifies_Ico hb.2.2.2.2 hmod' (by wram_omega),
        hr.of_modifies_Ico hb.2.2.2.2 hmod' (by wram_omega),
        hst1'.symm ▸ hq',
        fun u hpos => (hrk_same u (hkeep u hpos ▸ hpos)).trans (hkeep u hpos)⟩, by omega, ?_⟩
      change 3 + 9 * (revAdj inst.game cur).length +
          (3 * (p.n - st'.1) + 9 * ∑ u ∈ U', (revAdj inst.game u).length) ≤
        3 * (p.n - st.1) + 9 * ∑ u ∈ U, (revAdj inst.game u).length
      rw [hsum_drop, hst1']
      omega)
    (fun _ _ ⟨_, _, _, hq, _⟩ _ => by
      have := hq.qt_le
      omega)
    ⟨ht_base, ht_in, ht_rev, hinv, fun _ _ => rfl⟩ (by omega)
  exact ⟨hsafe, c, hcost.mono le_rfl fun _ _ ⟨⟨_, _, _, hq, hkeep⟩, hng, hpot⟩ =>
    ⟨Nat.le_antisymm hq.qh_le (Nat.le_of_not_lt hng), hq, hpot, hkeep⟩⟩

private theorem attrDrained_complete {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qt : ℕ} {t : Memory.State} (ht : tLvl ≤ inst.game.r)
    (hq : AttrQueueInv inst π tLvl qt qt t)
    (hseed : if h0 : tLvl = 0 then
        ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
          0 < t.mem (rankBase (pInst inst) + u.val)
      else
        0 < t.mem (rankBase (pInst inst) +
          (inst.game.randomVertex (π ⟨inst.game.r - tLvl, by omega⟩)).val)) :
    ∀ u : Fin inst.game.n,
      inst.game.r + 1 - tLvl ≤ inst.game.permRank π u ↔
        0 < t.mem (rankBase (pInst inst) + u.val) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  intro u
  refine ⟨fun hge => ?_, fun hpos => hq.rk_sound u hpos ▸ hq.rk_ge_lvl u hpos⟩
  have hmem : u ∈ inst.game.permAttr π (inst.game.r - tLvl) :=
    (inst.game.lt_permRank_iff_mem_permAttr π u (Nat.sub_le _ _)).mp (by omega)
  have hT_ok : ∀ w ∈ inst.game.permTarget π (inst.game.r - tLvl),
      0 < t.mem (rankBase p + w.val) := by
    intro w hw
    rw [inst.game.mem_permTarget_iff] at hw
    by_cases h0 : tLvl = 0
    · rw [dite_eq_left h0] at hseed
      rcases hw with hs1 | ⟨j, hj, rfl⟩
      · exact hseed w hs1
      · have := j.isLt
        omega
    · rw [dite_eq_right h0] at hseed
      rcases hw with hs1 | ⟨j, hj, rfl⟩
      · have hrk := inst.game.permRank_sink1 π hs1
        have := (hq.rk_gt_iff w).mpr (by omega)
        dsimp only [p]
        omega
      · by_cases hjeq : j.val = inst.game.r - tLvl
        · exact (Fin.ext hjeq : j = ⟨inst.game.r - tLvl, by omega⟩) ▸ hseed
        · have hrk := inst.game.permRank_randomVertex π j
          have := (hq.rk_gt_iff (inst.game.randomVertex (π j))).mpr (by omega)
          dsimp only [p]
          omega
  have hind : ∀ d (w : Fin inst.game.n),
      w ∈ (inst.game.maxAttrStep^[d]) (inst.game.permTarget π (inst.game.r - tLvl)) →
      0 < t.mem (rankBase p + w.val) := by
    intro d
    induction d with
    | zero => exact hT_ok
    | succ d ih =>
      intro w hw
      rw [Function.iterate_succ_apply', inst.game.mem_maxAttrStep_iff] at hw
      rcases hw with hprev | hstep
      · exact ih w hprev
      · cases hvt : inst.game.vtype w with
        | sink0 | sink1 | avg => simp [hvt] at hstep
        | max =>
          rw [hvt] at hstep
          obtain ⟨z, hz_adj, hz_d⟩ := hstep
          obtain ⟨i, hi, hqi⟩ := (hq.rk_pos_iff z).mp (ih z hz_d)
          exact hq.max_popped_closed i hi z w hqi hvt hz_adj
        | min =>
          rw [hvt] at hstep
          by_contra hnotpos
          have hrk0 : t.mem (rankBase p + w.val) = 0 := by omega
          have hdeq := hq.deg_eq w hvt hrk0
          have hdpos := hq.deg_pos w hvt hrk0
          have hfilt_nil : ((inst.game.adj w).filter fun z =>
              decide (¬inQPrefix p qt t z.val)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            simpa using (hq.rk_pos_iff z).mp (ih z (hstep z hz))
          rw [hfilt_nil, List.length_nil] at hdeq
          omega
  exact hind inst.game.n u hmem

private theorem seedSink1Loop_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (hrk0 : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0)
    (hdg0 : ∀ u : Fin inst.game.n,
      t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length) :
    iterationSafe seedSink1Step SeedSink1Safe w (pInst inst) (pInst inst).n (0, 0) t ∧
      Memory.FramedTriple w t (iterate seedSink1Step (pInst inst) (pInst inst).n (0, 0))
        (3 * (pInst inst).n) (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun res t' => AttrQueueInv inst π 0 0 res.2 t' ∧
          ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
            0 < t'.mem (rankBase (pInst inst) + u.val) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, hrn, _, hfr_t⟩ := ht_base
  have hinit : AttrQueueInv inst π 0 0 0 t :=
    ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun u => by simp [hrk0 u, p],
      fun u => by
        dsimp only [inQPrefix]
        simp [hrk0 u, p],
      fun u h => absurd (hrk0 u ▸ h) (Nat.not_lt_zero _),
      fun u => ⟨fun h => absurd (hrk0 u ▸ h) (by omega),
        fun h => absurd h (Nat.not_lt_of_ge (inst.game.permRank_le π u))⟩,
      fun u h => absurd (hrk0 u ▸ h) (by omega),
      fun u h => absurd (hrk0 u ▸ h) (Nat.not_lt_zero _),
      fun u _ _ => hdg0 u ▸ List.length_pos_iff.mpr (inst.game.adj_ne_nil u),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      le_rfl, Nat.zero_le _, fun u _ _ => by simp [hdg0 u, p]⟩
  exact Memory.FramedTriple.iterate
    (fun k res t' => res.1 = k ∧ AttrQueueInv inst π 0 0 res.2 t' ∧
      (∀ u : Fin inst.game.n, k ≤ u.val → t'.mem (rankBase p + u.val) = 0) ∧
      (∀ u : Fin inst.game.n, u.val < k → inst.game.vtype u = .sink1 →
        0 < t'.mem (rankBase p + u.val)))
    ⟨rfl, hinit, fun u _ => hrk0 u, fun _ h => by omega⟩
    (fun k hk ⟨u0, qt⟩ t' ⟨hres1, hq, hrem0, hseen⟩ hmod' => by
      dsimp only at hres1 hq hrem0 hseen ⊢
      subst hres1
      have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
      have hfr_t' : memEnd p ≤ t'.frontier := ht'_base.2.2.2.2
      have ht'_in := ht_in.of_modifies_Ico hfr_t hmod' (by wram_omega)
      let v : Fin inst.game.n := ⟨u0, hk⟩
      have hv_rk0 : t'.mem (rankBase p + v.val) = 0 := hrem0 v le_rfl
      have hqt_lt : qt < p.n := hq.toAttrCoreInv.qt_lt_of_rk_zero hq.qt_le hv_rk0
      have hvt : t'.mem (vtypeAddr u0) = (inst.game.vtype v).tag := ht'_in.vtype v
      refine ⟨⟨ht'_base, hk, hq.qt_le⟩, ?_⟩
      unfold seedSink1Step
      by_cases h1 : t'.mem (vtypeAddr u0) = 1
      · have hs1 : inst.game.vtype v = .sink1 := (vtype_tag_eq_iff _).2.1.mp (hvt.symm.trans h1)
        have hfit_r : Fits w (p.r + 1) := hw.of_le (by wram_omega)
        have hfit_k : Fits w u0 := hw.of_le (by wram_omega)
        framed_triple [h1]
        refine ⟨rfl, hq.enqueue (Nat.zero_le _) hqt_lt hv_rk0 (inst.game.permRank_sink1 π hs1)
            (Function.update_self _ _ _) (by update_simp)
            (fun a h1' h2' _ _ =>
              (Function.update_of_ne h1' _ _).trans (Function.update_of_ne h2' _ _))
            (fun h => absurd (hs1.symm.trans h) (by decide))
            (fun h => absurd (hs1.symm.trans h) (by decide)),
          fun u hu => by
            have := u.isLt
            update_simp
            exact hrem0 u (by omega),
          fun u hu hs1_u => by
            have := u.isLt
            by_cases huk : u.val = u0
            · update_simp
              omega
            · update_simp
              exact hseen u (by omega) hs1_u⟩
      · have hns1 : inst.game.vtype v ≠ .sink1 := fun h =>
          h1 (hvt.trans ((vtype_tag_eq_iff _).2.1.mpr h))
        framed_triple [h1]
        exact ⟨rfl, hq, fun u hu => hrem0 u (by omega), fun u hu hs1_u =>
          if huk : u.val = u0 then absurd ((Fin.ext huk : u = v) ▸ hs1_u) hns1
          else hseen u (by omega) hs1_u⟩)
    (fun _ _ ⟨_, hq, _, hseen⟩ _ => ⟨hq, fun u hs1 => hseen u u.isLt hs1⟩)

private def AttrLevelInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State) : Prop :=
  st.1 = tLvl ∧ st.2.1 = st.2.2 ∧
    if tLvl = 0 then
      st.2.1 = 0 ∧
      (∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0) ∧
      (∀ u : Fin inst.game.n, t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length)
    else
      AttrQueueInv inst π (tLvl - 1) st.2.1 st.2.2 t ∧
      ∀ u : Fin inst.game.n,
        inst.game.r + 1 - (tLvl - 1) ≤ inst.game.permRank π u ↔
          0 < t.mem (rankBase (pInst inst) + u.val)

private theorem attrLevelStep_zero_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (ht_rev : RevCSRIntact inst t)
    (hrk0 : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0)
    (hdg0 : ∀ u : Fin inst.game.n,
      t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length) :
    AttrLevelSafe w (pInst inst, (0, 0, 0)) t ∧
      ∃ c', Memory.FramedTriple w t (attrLevelStep (pInst inst, (0, 0, 0))) c'
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun st' t'' => AttrLevelInv inst π 1 st' t'' ∧
          c' + attrPopPot inst st'.2.1 t'' ≤ attrPopPot inst 0 t + 3 * inst.game.n + 1 := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
  have hSeed := seedSink1Loop_spec (π := π) ht_base ht_in hrk0 hdg0
  obtain ⟨r_sd, s_sd, hrsd_eq, hssd_eq, hft_sd, hsd_mod, hsd_post⟩ := hSeed.2.exists_eq
  have hsd_base := ssgBaseSafe_of_modifies ht_base hsd_mod
  have hsd_in := ht_in.of_modifies_Ico hfr_t hsd_mod (by wram_omega)
  have hsd_rev := ht_rev.of_modifies_Ico hfr_t hsd_mod (by wram_omega)
  obtain ⟨hDrSafe, c, hDr⟩ := attrDrainQueue_spec (Nat.zero_le _) hsd_base hsd_in hsd_rev hsd_post.1
  obtain ⟨⟨d1, d2⟩, t'', _, _, hft_dr, -, hd_eq, hq_fin, hpot, hkeep_dr⟩ := hDr.exists_eq
  refine ⟨?_, 1 + 3 * inst.game.n + c, ?_⟩
  · dsimp only [AttrLevelSafe, p]
    rw [ite_eq_left rfl, hrsd_eq, hssd_eq]
    exact ⟨ht_base, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hSeed.1, hDrSafe⟩
  unfold attrLevelStep
  framed_triple
  dsimp only at hd_eq hq_fin hpot ⊢
  subst d2
  have hs1_still : ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
      0 < t''.mem (rankBase p + u.val) := fun u hs1 =>
    hkeep_dr u (hsd_post.2 u hs1) ▸ hsd_post.2 u hs1
  rw [attrPopPot_congr (t := t) (fun _ h => absurd h (Nat.not_lt_zero _))] at hpot
  refine ⟨⟨rfl, rfl, ?_⟩, by omega⟩
  rw [ite_eq_right (Nat.one_ne_zero)]
  exact ⟨hq_fin, attrDrained_complete (Nat.zero_le _) hq_fin (dite_eq_left rfl ▸ hs1_still)⟩

private theorem seedRand_attrQueueInv {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {t : Memory.State} (ht : tLvl ≤ inst.game.r) (ht0 : tLvl ≠ 0)
    (hq_prev : AttrQueueInv inst π (tLvl - 1) qh qh t)
    (hcomp_prev : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - (tLvl - 1) ≤ inst.game.permRank π u ↔
        0 < t.mem (rankBase (pInst inst) + u.val))
    (hqh_lt_n : qh < inst.game.n) :
    let kIdx : Fin inst.game.r := ⟨inst.game.r - tLvl, by omega⟩
    let aVert : Fin inst.game.n := inst.game.randomVertex (π kIdx)
    let lvl := inst.game.r + 1 - tLvl
    let s_sd : Memory.State :=
      ⟨Function.update (Function.update t.mem (rankBase (pInst inst) + aVert.val) lvl)
        (queueBase (pInst inst) + qh) aVert.val, t.frontier⟩
    AttrQueueInv inst π tLvl qh (qh + 1) s_sd := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let kIdx : Fin inst.game.r := ⟨inst.game.r - tLvl, by omega⟩
  let aVert : Fin inst.game.n := inst.game.randomVertex (π kIdx)
  have ha_isLt := aVert.isLt
  have ha_rk_val : inst.game.permRank π aVert = inst.game.r + 1 - tLvl := by
    have := inst.game.permRank_randomVertex π kIdx
    dsimp only [aVert, kIdx] at this ⊢
    omega
  have ha_rk0 : t.mem (rankBase p + aVert.val) = 0 := by
    have := (hcomp_prev aVert).not.mp (by omega)
    omega
  have ha_avg : inst.game.vtype aVert = .avg := inst.game.vtype_randomVertex (π kIdx)
  have hq_cur : AttrQueueInv inst π tLvl qh qh t :=
    ⟨⟨hq_prev.q_lt, hq_prev.q_inj, hq_prev.rk_le, hq_prev.rk_pos_iff,
      fun u hpos => le_trans (by omega) (hq_prev.rk_ge_lvl u hpos),
      fun u => by
        have hcomp := hcomp_prev u
        have hstep_eq : inst.game.r + 1 - (tLvl - 1) = inst.game.r + 1 - tLvl + 1 := by omega
        rw [hstep_eq] at hcomp
        dsimp only [p] at hcomp
        exact ⟨fun hgt => by
            have := hcomp.mpr (by omega)
            omega,
          fun hgt => hq_prev.rk_sound u (hcomp.mp (by omega)) ▸ hgt⟩,
      fun u hgt => (hq_prev.rk_pos_iff u).mp (by omega),
      hq_prev.rk_sound, hq_prev.deg_pos, hq_prev.max_witness,
      hq_prev.min_witness, hq_prev.max_popped_closed⟩,
      hq_prev.qh_le, hq_prev.qt_le, hq_prev.deg_eq⟩
  exact hq_cur.enqueue ht hqh_lt_n ha_rk0 ha_rk_val
    (Function.update_self _ _ _) (by update_simp)
    (fun a h1 h2 _ _ => (Function.update_of_ne h1 _ _).trans (Function.update_of_ne h2 _ _))
    (fun h => absurd (ha_avg.symm.trans h) (by decide))
    (fun h => absurd (ha_avg.symm.trans h) (by decide))

private theorem attrLevelStep_pos_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {tLvl qh : ℕ} {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (ht_rand : RandListIntact inst t) (ht_rev : RevCSRIntact inst t)
    (ht_perm : PermIntact inst l t)
    (ht : tLvl ≤ inst.game.r) (ht0 : tLvl ≠ 0)
    (hq_prev : AttrQueueInv inst (permOfList ht_perm.1) (tLvl - 1) qh qh t)
    (hcomp_prev : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - (tLvl - 1) ≤ inst.game.permRank (permOfList ht_perm.1) u ↔
        0 < t.mem (rankBase (pInst inst) + u.val)) :
    AttrLevelSafe w (pInst inst, (tLvl, qh, qh)) t ∧
      ∃ c', Memory.FramedTriple w t (attrLevelStep (pInst inst, (tLvl, qh, qh))) c'
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun st' t'' => AttrLevelInv inst (permOfList ht_perm.1) (tLvl + 1) st' t'' ∧
          c' + attrPopPot inst st'.2.1 t'' ≤ attrPopPot inst qh t + 5 := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let π := permOfList ht_perm.1
  have ⟨hw, _, hrn, _, hfr_t⟩ := ht_base
  let kIdx : Fin inst.game.r := ⟨p.r - tLvl, by omega⟩
  let piVal : ℕ := (π kIdx).val
  let aVert : Fin inst.game.n := inst.game.randomVertex (π kIdx)
  have hpi_isLt := (π kIdx).isLt
  have ha_isLt := aVert.isLt
  have hpi_eq : t.mem (permBase (pInst inst) + (inst.game.r - tLvl)) = piVal :=
    ht_perm.2 (inst.game.r - tLvl) (by omega)
  have ha_eq : t.mem (randBase (pInst inst) + piVal) = aVert.val := ht_rand (π kIdx)
  have ha_rk0 : t.mem (rankBase p + aVert.val) = 0 := by
    have hrk : inst.game.permRank π aVert = inst.game.r + 1 - tLvl := by
      have := inst.game.permRank_randomVertex π kIdx
      dsimp only [aVert, kIdx, p] at this ⊢
      omega
    have := (hcomp_prev aVert).not.mp (by
      dsimp only [π] at hrk
      omega)
    dsimp only [p] at *
    omega
  have hqh_lt_n : qh < inst.game.n := hq_prev.toAttrCoreInv.qt_lt_of_rk_zero hq_prev.qt_le ha_rk0
  let lvl := p.r + 1 - tLvl
  let s_sd : Memory.State :=
    ⟨Function.update (Function.update t.mem (rankBase p + aVert.val) lvl)
      (queueBase p + qh) aVert.val, t.frontier⟩
  have hsd_mod : Memory.Modifies (Set.Ico (rankBase p) (reachBase p)) t s_sd :=
    ⟨le_rfl, fun x _ hnot => by
      have h1 : x ≠ queueBase p + qh := fun h => hnot (h ▸ ⟨by wram_omega, by wram_omega⟩)
      have h2 : x ≠ rankBase p + aVert.val := fun h => hnot (h ▸ ⟨by wram_omega, by wram_omega⟩)
      simp only [s_sd, Function.update_of_ne h1, Function.update_of_ne h2]⟩
  obtain ⟨hDrSafe, c, hDr⟩ := attrDrainQueue_spec (t_in := s_sd) ht ht_base
    (ht_in.of_modifies_Ico (lo := rankBase p) hfr_t hsd_mod (by wram_omega))
    (ht_rev.of_modifies_Ico (lo := rankBase p) hfr_t hsd_mod (by wram_omega))
    (seedRand_attrQueueInv ht ht0 hq_prev hcomp_prev hqh_lt_n)
  obtain ⟨⟨d1, d2⟩, t'', _, _, hft_dr, -, hd_eq, hq_fin, hpot, hkeep_dr⟩ := hDr.exists_eq
  refine ⟨?_, 5 + c, ?_⟩
  · dsimp only [AttrLevelSafe, p]
    rw [ite_eq_right ht0, hpi_eq, ha_eq]
    exact ⟨ht_base, ht, hq_prev.qt_le, hq_prev.qt_le, hpi_isLt, ha_isLt, hqh_lt_n, hDrSafe⟩
  have hfit_lvl : Fits w (p.r + 1 - tLvl) := hw.of_le (by wram_omega)
  have hfit_a : Fits w aVert.val := hw.of_le (by wram_omega)
  unfold attrLevelStep
  framed_triple [ht0, hpi_eq, ha_eq]
  dsimp only at hd_eq hq_fin hpot ⊢
  subst d2
  have ha_pos : 0 < s_sd.mem (rankBase p + aVert.val) := by
    dsimp only [s_sd]
    update_simp
    omega
  have hq_sd_pref : ∀ i < qh, s_sd.mem (queueBase p + i) = t.mem (queueBase p + i) := fun i hi => by
    dsimp only [s_sd]
    update_simp
  rw [attrPopPot_congr hq_sd_pref] at hpot
  refine ⟨⟨rfl, rfl, ?_⟩, by omega⟩
  rw [ite_eq_right (Nat.succ_ne_zero tLvl), Nat.add_sub_cancel]
  exact ⟨hq_fin,
    attrDrained_complete ht hq_fin (dite_eq_right ht0 ▸ hkeep_dr aVert ha_pos ▸ ha_pos)⟩

private theorem attrResultIntact_of_final_queue {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {qh : ℕ} {t : Memory.State}
    (hq : AttrQueueInv inst π inst.game.r qh qh t)
    (hcomp : ∀ u : Fin inst.game.n,
      1 ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase (pInst inst) + u.val)) :
    AttrResultIntact inst π t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hrk_all : ∀ u : Fin inst.game.n, t.mem (rankBase p + u.val) = inst.game.permRank π u := by
    intro u
    by_cases hpos : 0 < t.mem (rankBase p + u.val)
    · exact hq.rk_sound u hpos
    · have := (hcomp u).not.mpr hpos
      omega
  let ord : Fin inst.game.n → ℕ := fun u =>
    if h : inQPrefix p qh t u.val then Nat.find h else inst.game.n
  have hord_eq : ∀ i (hi : i < qh) (u : Fin inst.game.n),
      t.mem (queueBase p + i) = u.val → ord u = i := fun i hi u hqi => by
    have hex : inQPrefix p qh t u.val := ⟨i, hi, hqi⟩
    dsimp only [ord]
    rw [dite_eq_left hex]
    have hspec := Nat.find_spec hex
    exact hq.q_inj _ hspec.1 i hi (hspec.2.trans hqi.symm)
  have hmax_step : ∀ u : Fin inst.game.n, inst.game.vtype u = .max → 0 < inst.game.permRank π u →
      ∃ w : Fin inst.game.n, t.mem (stratBase p + u.val) = w.val ∧ w ∈ inst.game.adj u ∧
        inst.game.permRank π w = inst.game.permRank π u ∧ ord w < ord u := by
    intro u hmax hrk
    obtain ⟨i, hi, hqi⟩ := (hq.rk_pos_iff u).mp (hrk_all u ▸ hrk)
    obtain ⟨w, hsw, hwa, hrw, j, hj, hqj⟩ := hq.max_witness i hi u hqi hmax
    exact ⟨w, hsw, hwa, by rw [← hrk_all w, ← hrk_all u, hrw],
      by
        rw [hord_eq j (lt_trans hj hi) w hqj, hord_eq i hi u hqi]
        exact hj⟩
  let σ : Fin inst.game.n → Fin inst.game.n := fun u =>
    if h : inst.game.vtype u = .max ∧ 0 < inst.game.permRank π u then
      ⟨t.mem (stratBase p + u.val), by
        obtain ⟨w, hsw, _, _, _⟩ := hmax_step u h.1 h.2
        exact hsw ▸ w.isLt⟩
    else
      (inst.game.adj u).head (inst.game.adj_ne_nil u)
  refine ⟨hrk_all, σ, ord, ⟨?_, ?_, ?_⟩, fun u hmax hrk => by simp [σ, hmax, hrk, p]⟩
  · intro u _
    dsimp only [σ]
    split_ifs with h
    · obtain ⟨w, hsw, hwa, _, _⟩ := hmax_step u h.1 h.2
      convert hwa using 1
      exact Fin.ext hsw
    · exact List.head_mem (inst.game.adj_ne_nil u)
  · intro u hmax hrk
    obtain ⟨w, hsw, _, hrw, hord⟩ := hmax_step u hmax hrk
    have hσ : σ u = w := by
      simp only [σ, hmax, hrk, and_self, ↓reduceDIte]
      exact Fin.ext hsw
    exact hσ ▸ ⟨hrw, hord⟩
  · intro u hmin hrk w hw_adj _
    obtain ⟨i, hi, hqi⟩ := (hq.rk_pos_iff u).mp (hrk_all u ▸ hrk)
    obtain ⟨j, hj, hqj⟩ := hq.min_witness i hi u hqi hmin w hw_adj
    rw [hord_eq j (lt_trans hj hi) w hqj, hord_eq i hi u hqi]
    exact hj

/-- Functional and amortized linear `11 * n + 9 * m + 5 * (r + 1)` cost specification for
`runNestedAttrBFS`: across all `r + 1` attractor levels the queue work telescopes to at most
`3 * n + 9 * m`, while resetting scratch cells (`5 * n`), seeding `.sink1` vertices once at
level `0` (`3 * n`), and stepping through the permutation (`5 * (r + 1)`) preserve the frame
`[rankBase, reachBase)` and establish `AttrResultIntact`. -/
theorem runNestedAttrBFS_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s₀ : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀)
    (hrand : RandListIntact inst s₀) (hrev : RevCSRIntact inst s₀) (hperm : PermIntact inst l s₀) :
    RunAttrBFSSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (runNestedAttrBFS (pInst inst))
        (11 * inst.game.n + 9 * inst.game.m + 5 * (inst.game.r + 1))
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun _ t => AttrResultIntact inst (permOfList hperm.1) t := by
  set p := pInst inst
  have ⟨hpn, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr := hbase.2.2.2.2
  let π := permOfList hperm.1
  have hReset := attrResetLoop_spec hbase hin
  obtain ⟨_, s1, _, hs1_st, hft_rst, hs1_mod, hs1_post⟩ := hReset.2.exists_eq
  have hs1_base := ssgBaseSafe_of_modifies hbase hs1_mod
  have hfr1 : memEnd p ≤ s1.frontier := hs1_base.2.2.2.2
  have hs1_in := hin.of_modifies_Ico hfr hs1_mod (by wram_omega)
  have hs1_rev := hrev.of_modifies_Ico hfr hs1_mod (by wram_omega)
  let budget (level : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State) :=
    attrPopPot inst st.2.1 t + if level = 0 then 3 * p.n else 0
  have hLvls := Memory.FramedTriple.iterate_state_potential (w := w) (s := s1) (d := p)
    (n := p.r + 1) (B := 5) (a₀ := (0, 0, 0)) (body := attrLevelStep) (safe := AttrLevelSafe)
    (S := Set.Ico (rankBase p) (reachBase p)) (Q := fun _ t => AttrResultIntact inst π t)
    budget (AttrLevelInv inst π)
    ⟨rfl, rfl, ite_eq_left rfl ▸ ⟨rfl, hs1_post.1, hs1_post.2⟩⟩
    (fun tLvl ht ⟨t0, qh, qt⟩ t ⟨hst1, hq_eq, hbody⟩ hmod => by
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have ht_in := hs1_in.of_modifies_Ico hfr1 hmod (by wram_omega)
      have ht_rev := hs1_rev.of_modifies_Ico hfr1 hmod (by wram_omega)
      dsimp only at hst1 hq_eq hbody
      subst t0 hq_eq
      by_cases ht0 : tLvl = 0
      · subst ht0
        simp only [ite_true] at hbody
        obtain ⟨hqh0, hrk0, hdg0⟩ := hbody
        subst hqh0
        obtain ⟨hSafe, c', hStep⟩ :=
          attrLevelStep_zero_spec (π := π) ht_base ht_in ht_rev hrk0 hdg0
        refine ⟨hSafe, c', hStep.mono le_rfl fun _ _ ⟨hinv, hpot⟩ => ⟨hinv, ?_⟩⟩
        simp only [budget, ite_true, ite_eq_right (Nat.succ_ne_zero 0)]
        omega
      · simp only [ite_eq_right ht0] at hbody
        obtain ⟨hSafe, c', hStep⟩ := attrLevelStep_pos_spec ht_base ht_in
          ((hrand.of_modifies_Ico hfr hs1_mod (by wram_omega)).of_modifies_Ico
            hfr1 hmod (by wram_omega))
          ht_rev ((hperm.of_modifies_Ico hfr hs1_mod le_rfl).of_modifies_Ico hfr1 hmod le_rfl)
          (by omega) ht0 hbody.1 hbody.2
        refine ⟨hSafe, c', hStep.mono le_rfl fun _ _ ⟨hinv, hpot⟩ => ⟨hinv, ?_⟩⟩
        simp only [budget, ite_eq_right ht0, ite_eq_right (Nat.succ_ne_zero tLvl)]
        omega)
    (fun _ _ ⟨_, hq_eq, hbody⟩ _ => by
      rw [ite_eq_right (Nat.succ_ne_zero p.r), Nat.add_sub_cancel,
        show p.r + 1 - p.r = 1 by omega] at hbody
      exact attrResultIntact_of_final_queue (hq_eq ▸ hbody.1) hbody.2)
  obtain ⟨_, t_fin, _, _, hft_lvls, -, hfin⟩ := hLvls.2.exists_eq
  have hbudget : budget 0 (0, 0, 0) s1 = 3 * inst.game.n + 9 * inst.game.m + 3 * inst.game.n := by
    simp [budget, attrPopPot, inQPrefix, sum_revAdj_length, hpn]
  refine ⟨?_, ?_⟩
  · dsimp only [RunAttrBFSSafe, p]
    rw [hs1_st]
    exact ⟨hbase, hReset.1, hLvls.1⟩
  unfold runNestedAttrBFS
  framed_triple

end Cslib.Algorithms.WordRAM.StochasticGame
