/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Invariant
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Propagation

/-!
# Soundness of backtracking, deletion, root rebuilding, and negation removal

Proves `backtrack_spec`, `kill_spec`, `rebuilt_spec`, `removeTail_snd`, and `removal_spec`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Sound

open PBConstr

/-! ### Backtracking -/

@[local simp, local grind =]
private theorem getElem!_pop {α : Type} [Inhabited α] (a : Array α) (c : ℕ) :
    a.pop[c]! = if c + 1 < a.size then a[c]! else default := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_pop]
  split_ifs <;> grind

attribute [local grind =] Array.shrink_eq_take Array.take_eq_extract

@[local simp, local grind =]
private theorem getElem!_extract_zero {α : Type} [Inhabited α] (a : Array α) (n c : ℕ) :
    (a.extract 0 n)[c]! = if c < n then a[c]! else default := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases hc : c < a.size <;> split_ifs <;> simp_all

private theorem bind_forIn_inv {α β γ : Type} (P : β → Prop) (Q : γ → Prop) {xs : Array α}
    {init : β} {f : α → β → Id (ForInStep β)} {g : β → Id γ} (h0 : P init)
    (hf : ∀ a ∈ xs, ∀ b, P b → P (f a b).run.value) (hg : ∀ b, P b → Q (g b).run) :
    Q (forIn xs init f >>= g).run := by
  have go : ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ x, P x → P (f a x).run.value) →
      P b → P (forIn (m := Id) l b f).run := fun l => by
    induction l with
    | nil => exact fun _ _ h => h
    | cons a as ih =>
      intro b hl hb
      rw [List.forIn_cons]
      have h1 := hl a List.mem_cons_self b hb
      cases h : f a b <;> rw [h] at h1
      · exact h1
      · exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h1
  exact hg _ (Array.forIn_toList (m := Id) .. ▸
    go xs.toList init (fun a ha => hf a (by simpa using ha)) h0)

/-- The values of the codes are those of the first `i` trail entries. -/
private def VP (s : EState) (v : ByteArray) (i : ℕ) : Prop :=
  v.size = 2 * s.vars.size ∧ ∀ ℓ, ℓ < 2 * s.vars.size →
    v.get! ℓ = if ℓ ∈ s.asg.trail.toList.take i then 1
      else if ℓ ^^^ 1 ∈ s.asg.trail.toList.take i then 2 else 0

/-- The slack counters of the live constraints are their slacks on the first `j` trail
entries. -/
private def SP (s : EState) (G : ℕ → Option PBConstr) (sl : Array ℤ) (j : ℕ) : Prop :=
  sl.size = s.cons.size ∧ ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    sl[c]! = VeriPB.slack (tlits s.vars s.asg.trail j) pc

private theorem restore (os : Array ℕ) (k : ℕ) (sl : Array ℤ) :
    (EState.undo.restore os k sl).size = sl.size ∧ ∀ c, c < sl.size →
      (EState.undo.restore os k sl)[c]! =
        sl[c]! + ((((pairsL (os.toList.drop k)).filter (·.1 == c)).map (·.2)).sum : ℕ) := by
  fun_induction EState.undo.restore os k sl with
  | case1 k sl hk ih =>
    have hd : pairsL (os.toList.drop k) =
        (os[k]!, os[k + 1]!) :: pairsL (os.toList.drop (k + 2)) := by
      simpa [getElem!_pos os k (by omega), getElem!_pos os (k + 1) hk, ← Array.getElem_toList] using
        pairsL_drop os.toList k (by simpa using hk)
    refine ⟨by simpa using ih.1, fun c hc => ?_⟩
    rw [ih.2 c (by simpa using hc), hd, getElem!_modify]
    by_cases hc' : os[k]! = c
    · simp only [hc', hc, and_self, ↓reduceIte, beq_self_eq_true, List.filter_cons, List.map_cons,
        List.sum_cons, Int.natCast_add]
      omega
    · simp [hc']
  | case2 k sl hk =>
    exact ⟨rfl, fun _ _ => by simp [pairsL_short (show (os.toList.drop k).length ≤ 1 by grind)]⟩

private theorem VP_step {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {i : ℕ}
    (hi : i < s.asg.trail.size) {v : ByteArray} (hv : VP s v (i + 1)) :
    VP s ((v.set! s.asg.trail[i]! 0).set! (s.asg.trail[i]! ^^^ 1) 0) i := by
  rw [getElem!_pos s.asg.trail i hi]
  have ht := h.asg.trail_lt _ (Array.getElem_mem hi)
  have hnt : s.asg.trail[i] ∉ s.asg.trail.toList.take i := fun hm => var_notin h.asg hi hm rfl
  have hntx : s.asg.trail[i] ^^^ 1 ∉ s.asg.trail.toList.take i := fun hm =>
    var_notin h.asg hi hm (by simp [Nat.xor_div_two])
  refine ⟨by simp [hv.1], fun ℓ hℓ => ?_⟩
  rw [byteArray_get!_setPair v (hv.1 ▸ ht) (hv.1 ▸ xor_one_lt.2 ht), hv.2 ℓ hℓ, List.take_add_one,
    List.getElem?_eq_getElem (by simpa using hi)]
  by_cases h1 : ℓ = s.asg.trail[i] ^^^ 1
  · simp [h1, hntx, hnt, Nat.xor_assoc]
  · by_cases h2 : ℓ = s.asg.trail[i]
    · simp [h2, hnt, hntx]
    · simp [h1, h2, show ℓ ^^^ 1 ≠ s.asg.trail[i] from fun e => h1 (by simp [← e, Nat.xor_assoc])]

private theorem SP_step {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {i : ℕ}
    (hi : i < s.asg.trail.size) {sl : Array ℤ} (hs : SP s G sl (min s.qhead (i + 1))) :
    SP s G (if i < s.qhead then EState.undo.restore s.occ[s.asg.trail[i]! ^^^ 1]! 0 sl
      else sl) (min s.qhead i) := by
  rw [getElem!_pos s.asg.trail i hi]
  split
  · rename_i hq
    obtain ⟨hr1, hr2⟩ := restore s.occ[s.asg.trail[i] ^^^ 1]! 0 sl
    refine ⟨hr1 ▸ hs.1, fun c pc hG hreg => ?_⟩
    have hw := h.occ_exact c pc hG hreg (s.asg.trail[i] ^^^ 1)
    have hss := slack_succ h.nodup h.asg hi (h.rep c pc hG) (reg_clause_false hreg)
    rw [getElem!_pos s.asg.trail i hi] at hss
    rw [show min s.qhead (i + 1) = i + 1 by omega] at hs
    rw [hr2 c (hs.1 ▸ (h.live_pos hG).2), List.drop_zero, show min s.qhead i = i by omega,
      hs.2 c pc hG hreg, hss]
    simp only [wsum, psum] at hw
    omega
  · rwa [show min s.qhead (i + 1) = min s.qhead i by omega] at hs

private theorem undo_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {n : ℕ} :
    ∀ (i : ℕ) (v : ByteArray) (sl : Array ℤ), n ≤ i → i ≤ s.asg.trail.size →
      VP s v i → SP s G sl (min s.qhead i) →
      ∃ sl' v', EState.undo s.occ s.qhead n i sl { s.asg with value := v } =
          (sl', { s.asg with value := v', trail := s.asg.trail.take n }) ∧
        VP s v' n ∧ SP s G sl' (min s.qhead n)
  | 0, v, sl, hn, _, hv, hs => by
    obtain rfl : n = 0 := by omega
    exact ⟨sl, v, by simp [EState.undo], hv, hs⟩
  | i + 1, v, sl, hn, hi, hv, hs => by
    rw [EState.undo]
    split
    · exact undo_inv h i _ _ (by omega) (by omega) (VP_step h (by omega) hv)
        (SP_step h (by omega) hs)
    · obtain rfl : n = i + 1 := by omega
      exact ⟨sl, v, by simp, hv, hs⟩

theorem backtrack_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) {n : ℕ} (hn : n ≤ s.asg.trail.size) :
    let r := s.backtrack n
    (∃ slack asg, r = { s with slack, asg, qhead := min s.qhead n }) ∧ InvCore r G ∧
    SlackOk r G ∧ r.asg.trail = s.asg.trail.take n ∧ r.asg.reason = s.asg.reason := by
  obtain ⟨sl', v', hU, hV, hS⟩ := undo_inv h s.asg.trail.size s.asg.value s.slack hn le_rfl
    ⟨h.asg.value_size, fun ℓ hℓ => by
      simpa only [Array.mem_def, List.take_of_length_le (Nat.le_of_eq Array.length_toList)]
        using h.asg.value_eq ℓ hℓ⟩
    ⟨h.slack_size, by simpa only [Nat.min_eq_left h.qhead_le] using slackOk_iff.1 hs⟩
  dsimp only [EState.backtrack]
  rw [hU]
  exact ⟨⟨_, _, rfl⟩,
    { h with
      asg := ⟨hV.1, h.asg.reason_size, h.asg.tpos_size,
        fun ℓ hℓ => h.asg.trail_lt ℓ
          (Array.mem_def.2 (List.mem_of_mem_take (by simpa [Array.mem_def] using hℓ))),
        by simpa using h.asg.nodup.sublist ((List.take_sublist _ _).map _),
        fun ℓ hℓ => by simpa [Array.mem_def] using hV.2 ℓ hℓ,
        fun k hk => by
          simpa [← Array.shrink_eq_take, Array.getElem_shrink] using
            h.asg.tpos_eq k (by grind [Array.size_shrink])⟩
      qhead_le := by grind [Array.size_shrink], slack_size := hS.1 },
    slackOk_iff.2 fun c pc hG hreg => by simp [hS.2 c pc hG hreg, tlits, List.take_take],
    rfl, rfl⟩

/-! ### Deletion and root rebuilding -/

/-- **Deleting a constraint** keeps the invariant for the constraints left. -/
theorem kill_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) (i : ℕ) :
    Inv (s.kill i) (Function.update G i none) ∧ (s.kill i).cons = s.cons := by
  have hG : ∀ c pc, Function.update G i none c = some pc → c ≠ i ∧ G c = some pc := fun c pc hc =>
    by grind [Function.update]
  let s' : EState := { s with alive := s.alive.set! i 0 }
  have hcore : InvCore s' (Function.update G i none) :=
    { h.toInvCore with
      alive_size := by simpa [s'] using h.alive_size, alive0 := by grind [h.alive0]
      live := fun c => by grind [h.live c, h.alive_size, Function.update]
      rep := fun c pc hc => h.rep c pc (hG c pc hc).2
      occ_name := fun ℓ p hp => ⟨(h.occ_name ℓ p hp).1, fun hp' => (h.occ_name ℓ p hp).2 (by grind)⟩
      occ_exact := fun c pc hc => h.occ_exact c pc (hG c pc hc).2
      watch_count := fun c pc hc => h.watch_count c pc (hG c pc hc).2 }
  have hslack : SlackOk s' (Function.update G i none) :=
    slackOk_iff.2 fun c pc hc hreg => slackOk_iff.1 h.slack c pc (hG c pc hc).2 hreg
  unfold EState.kill
  dsimp only
  split
  · exact ⟨Inv.of_dirty { hcore with } hslack.of_eq rfl, rfl⟩
  · rename_i hn
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hn
    exact ⟨{ hcore with
      slack := hslack, rootLen := h.rootLen, rr := h.rr
      chain := fun hd => chainFrom_iff.2 fun k hk hm =>
        let ⟨pc, hpc, hF⟩ := chainFrom_iff.1 (h.chain hd) k hk hm
        ⟨pc, by simpa [show s.asg.reason[s.asg.trail[k] / 2]! ≠ i from
          fun he => h.rr hd k hk (he ▸ hn.1)] using hpc, hF⟩
      conflict := fun hd => conflOk_iff.2 fun k hk =>
        let ⟨pc, hpc, hsl⟩ := conflOk_iff.1 (h.conflict hd) k hk
        ⟨pc, by simpa [show k ≠ i from fun he => hn.2 (he ▸ hk)] using hpc, hsl⟩ }, rfl⟩

/-- Invariant maintained across the root-rebuilding loop of `EState.rebuild`. -/
private structure RebuildInv (s s₁ : EState) (G : ℕ → Option PBConstr)
    (st : EState × Option ℕ) : Prop where
  core : InvCore st.1 G
  slack : SlackOk st.1 G
  chain : ChainFrom st.1.vars G 0 st.1.asg
  confl : ConflOk st.1.vars G st.1.asg.trail st.2
  cons : st.1.cons = s.cons
  alive : st.1.alive = s₁.alive
  rr_size : st.1.rootReason.size = s₁.rootReason.size
  roots : ∀ i ∈ st.1.roots, s₁.alive.get! i ≠ 0

/-- **Rebuilding the root level** establishes the invariant. -/
private theorem rebuild_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) :
    Inv s.rebuild G ∧ s.rebuild.cons = s.cons ∧ s.rebuild.dirty = false := by
  obtain ⟨⟨sl0, a0, hb⟩, hbI, hbS, hbt, -⟩ := backtrack_spec h hs (Nat.zero_le s.asg.trail.size)
  simp only [EState.rebuild, Id.run]
  generalize s.backtrack 0 = s₁ at hb hbI hbS hbt ⊢
  have hcons : s₁.cons = s.cons := by rw [hb]
  refine bind_forIn_inv (RebuildInv s s₁ G)
    (fun r => Inv r G ∧ r.cons = s.cons ∧ r.dirty = false)
    ⟨{ hbI with
        rr_size := by simpa only [ByteArray.size, Array.size_replicate] using hbI.rr_size
        roots := fun i hi => hbI.roots i (Array.mem_filter.1 hi).1 },
      hbS.of_eq, chainFrom_iff.2 fun k hk => absurd hk (by simp [hbt]), ConflOk.none, hcons, rfl,
      by simp only [ByteArray.size, Array.size_replicate],
      fun i hi => by simpa using (Array.mem_filter.1 hi).2⟩ ?_
    (fun ⟨st, cf⟩ hR =>
      let ⟨⟨_, hm⟩, _⟩ := markRootReasons_spec st 0
      ⟨Inv.of_mark hR.core hR.slack hR.chain (fun _ _ h => absurd h (Nat.not_lt_zero _))
          (conflOk_iff.1 hR.confl) false, by simpa [hm] using hR.cons, rfl⟩)
  rintro i hi ⟨st, cf⟩ hR
  have hil := hR.cons.symm ▸ hcons ▸ hbI.roots i (Array.mem_filter.1 hi).1
  have hal : st.alive.get! i ≠ 0 := hR.alive.symm ▸ by simpa using (Array.mem_filter.1 hi).2
  obtain ⟨pc, hG⟩ := Option.isSome_iff_exists.1 ((hR.core.live i).2 ⟨hil.1, hal⟩)
  have hrep := hR.core.rep i pc hG
  have hprop : ∀ a' : Asg, AsgProgress st.vars G st.asg a' →
      RebuildInv s s₁ G { st with asg := a' }.propagate := fun a' hap =>
    let ⟨hI', hS'⟩ := InvCore.asg_ext hR.core hR.slack hap.ok hap.ext
    let hp := propagate_spec hI' hS'
    let ⟨epv, epc, epa, epo, epr, _, _⟩ := hp.static_eq
    ⟨hp.core, hp.slack, epv.symm ▸ (hR.chain.ext hap.ext hap.chain).ext hp.ext hp.chain,
      epv.symm ▸ hp.confl, epc.trans hR.cons, epa.trans hR.alive, epr ▸ hR.rr_size,
      by simpa [epo] using hR.roots⟩
  cases cf with
  | some k0 => exact hR
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    have hcf (hsl : VeriPB.slack (tlits st.vars st.asg.trail st.asg.trail.size) pc < 0) :
        RebuildInv s s₁ G (st, some i) := { hR with confl := ConflOk.some hG hsl }
    cases hcl : st.cons[i]!.clause with
    | false =>
      have hreg : reg st.cons[i]! = true := by
        simpa [reg, hcl] using hil.2.resolve_left (by simp [hcl])
      have hsl : VeriPB.slack (tlits st.vars st.asg.trail st.asg.trail.size) pc ≤ st.slack[i]! :=
        (slackOk_iff.1 hR.slack i pc hG hreg) ▸ slack_anti tlits_take_sub pc
      simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      split
      · exact hcf (hsl.trans_lt ‹_›)
      · exact hprop _ (propagatePB_spec hR.core.nodup hR.core.asg hrep hcl hG hsl)
    | true =>
      have hsl := (slack_le_coeffSum (tlits st.vars st.asg.trail st.asg.trail.size) pc).trans
        (hrep.clause hcl).2.2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hcf (hsl.trans_lt ‹_›)
      · exact hprop st.asg (AsgProgress.refl hR.core.asg)

/-- The state `rupHints` and `extend` start from: the root level rebuilt if it must be. -/
theorem rebuilt_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) :
    Inv (if s.dirty = true then s.rebuild else s) G ∧
      (if s.dirty = true then s.rebuild else s).cons = s.cons ∧
      (if s.dirty = true then s.rebuild else s).dirty = false := by
  split
  · exact rebuild_spec h.toInvCore h.slack
  · rename_i hd
    exact ⟨h, rfl, by simpa using hd⟩

/-! ### Removing the negation of a `rup` step -/

private theorem pop2_flatL {o : Array ℕ} {L : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (h : o.toList = flatL (L ++ [p])) : o.pop.pop.toList = flatL L := by
  simp [Array.toList_pop, h, flatL_append, flatL]

/-- Popping one pair from the list of the code of each term removes the pairs of the negation. -/
private theorem popAll (PA : ℕ → List (ℕ × ℕ)) : ∀ (l : List (ℕ × ℕ)) (st : EState),
    (∀ x ∈ l, x.2 < st.occ.size) →
    (∀ ℓ : ℕ, ∃ PB : List (ℕ × ℕ), st.occ[ℓ]!.toList = flatL (PA ℓ ++ PB) ∧
      PB.length = (l.filter (·.2 == ℓ)).length) →
    let r := l.foldl (fun b x => { b with occ := b.occ.modify x.2 fun x => x.pop.pop }) st
    (∃ occ, r = { st with occ := occ }) ∧ r.occ.size = st.occ.size ∧
      ∀ ℓ : ℕ, r.occ[ℓ]!.toList = flatL (PA ℓ)
  | [], st, _, h => ⟨⟨st.occ, rfl⟩, rfl, fun ℓ =>
      let ⟨_, h1, h2⟩ := h ℓ
      by simpa [List.length_eq_zero_iff.1 (by simpa using h2)] using h1⟩
  | x :: l, st, hx, h => by
    let st' : EState := { st with occ := st.occ.modify x.2 fun x => x.pop.pop }
    have hst' : ∀ ℓ : ℕ, ∃ PB : List (ℕ × ℕ), st'.occ[ℓ]!.toList = flatL (PA ℓ ++ PB) ∧
        PB.length = (l.filter (·.2 == ℓ)).length := fun ℓ => by
      obtain ⟨PB, h1, h2⟩ := h ℓ
      by_cases hℓ : x.2 = ℓ
      · subst hℓ
        obtain ⟨PB', p, rfl⟩ :=
          (List.eq_nil_or_concat PB).resolve_left fun he => by simp [he] at h2
        exact ⟨PB', by
            simp only [st', getElem!_modify, hx x List.mem_cons_self, and_self, ↓reduceIte]
            exact pop2_flatL (by rw [h1, List.concat_eq_append, List.append_assoc]),
          by grind⟩
      · exact ⟨PB, by simpa [st', hℓ] using h1, by simpa [hℓ] using h2⟩
    obtain ⟨⟨occ, hocc⟩, hsz, hr⟩ :=
      popAll PA l st' (fun y hy => by simpa [st'] using hx y (List.mem_cons_of_mem _ hy)) hst'
    exact ⟨⟨occ, by simpa [st'] using hocc⟩, by simpa [st'] using hsz, hr⟩

/-- Popping the last record preserves the record layout invariant. -/
private theorem removeNeg_layout {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (h : InvCore s (Function.update G i (some pc))) (hi1 : 1 ≤ i) (hi : i + 1 = s.cons.size) :
    ∀ c, 1 ≤ c → c < s.cons.pop.size → s.cons.pop[c]!.start = s.cpos.pop[c]! ∧
      s.cons.pop[c]!.start + s.cons.pop[c]!.size =
        if c + 1 < s.cons.pop.size then s.cpos.pop[c + 1]!
        else (s.lits.shrink s.cons[i]!.start).size := fun c h1 hc => by
  have := range_end h.layout _ i rfl hi1 (by omega)
  obtain ⟨l1, l2⟩ := h.layout c h1 (by grind)
  have hi0 := (h.layout i hi1 (by omega)).1
  refine ⟨by grind [h.cpos_size], ?_⟩
  split_ifs <;> grind [h.cpos_size, Array.size_shrink]

/-- **Removing the negation**, the last constraint, once its occurrences are popped. -/
private theorem removeNeg_core {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    {occ : Array (Array ℕ)} {PA : ℕ → List (ℕ × ℕ)} {st : ℕ}
    (h : InvCore s (Function.update G i (some pc)))
    (hS : SlackOk s (Function.update G i (some pc)))
    (hGi : G i = none) (hi1 : 1 ≤ i) (hi : i + 1 = s.cons.size)
    (hcl : s.cons[i]!.clause = false) (hroots : ∀ j ∈ s.roots, j ≠ i) (hst : s.cons[i]!.start = st)
    (hos : occ.size = s.occ.size)
    (hocc : ∀ ℓ : ℕ, occ[ℓ]!.toList = flatL (PA ℓ) ∧ (∀ p ∈ PA ℓ, p.1 ≠ i) ∧
      ∃ PB : List (ℕ × ℕ), s.occ[ℓ]!.toList = flatL (PA ℓ ++ PB) ∧ ∀ p ∈ PB, p.1 = i) :
    InvCore { s with occ := occ
                     cons := s.cons.pop
                     cpos := s.cpos.pop
                     alive := s.alive.set! i 0
                     lits := s.lits.shrink st
                     coeffs := s.coeffs.shrink st
                     slack := s.slack.pop } G ∧
    SlackOk { s with occ := occ
                     cons := s.cons.pop
                     cpos := s.cpos.pop
                     alive := s.alive.set! i 0
                     lits := s.lits.shrink st
                     coeffs := s.coeffs.shrink st
                     slack := s.slack.pop } G := by
  subst hst
  have hupd : ∀ c pc', G c = some pc' → Function.update G i (some pc) c = some pc' :=
    fun _ _ => update_some_of hGi
  have hlive : ∀ c pc', G c = some pc' → 1 ≤ c ∧ c < i := fun c pc' hc => by
    grind [h.live_pos (hupd c pc' hc), show c ≠ i from fun he => by simp [he, hGi] at hc]
  have hrange : ∀ c, 1 ≤ c → c < i → s.cons[c]!.start + s.cons[c]!.size ≤ s.cons[i]!.start :=
    fun c h1 hc => range_le h.layout h1 i hc (by omega)
  have hcongr : ∀ c, 1 ≤ c → c < i →
      stored (s.lits.shrink s.cons[i]!.start) (s.coeffs.shrink s.cons[i]!.start) s.cons[c]! =
        stored s.lits s.coeffs s.cons[c]! ∧
      scodes (s.lits.shrink s.cons[i]!.start) s.cons[c]! = scodes s.lits s.cons[c]! :=
    fun c h1 hc => stored_congr fun k _ hk => by grind [hrange c h1 hc]
  exact ⟨{ h with
    occ_size := hos ▸ h.occ_size, cons_pos := by grind, cpos_size := by simp [h.cpos_size]
    slack_size := by simp [h.slack_size], alive_size := by grind [ByteArray.size_set!, h.alive_size]
    rr_size := by grind [h.rr_size], coeffs_size := by simp [h.coeffs_size]
    layout := removeNeg_layout h hi1 hi, alive0 := by simp [show i ≠ 0 by omega, h.alive0]
    live := fun c => by grind [h.live c, h.alive_size, Function.update]
    rep := fun c pc' hc =>
      let ⟨h1, hc'⟩ := hlive c pc' hc
      by simpa [show c + 1 < s.cons.size by omega] using
        rep_congr (h.rep c pc' (hupd c pc' hc)) (hcongr c h1 hc').1 (hcongr c h1 hc').2
    occ_even := fun ℓ => by simp [← Array.length_toList, (hocc ℓ).1]
    occ_name := fun ℓ p hp => by
      obtain ⟨h0, hpa, PB, h1, _⟩ := hocc ℓ
      have hp' : p ∈ PA ℓ := by simpa [h0] using hp
      grind [h.occ_name ℓ p (by simpa [h1] using List.mem_append_left PB hp'), hpa p hp']
    occ_exact := fun c pc' hc hreg ℓ => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      obtain ⟨h0, _, PB, h1', h2'⟩ := hocc ℓ
      rw [show s.cons.pop[c]! = s.cons[c]! by grind, (hcongr c h1 hc').1,
        ← h.occ_exact c pc' (hupd c pc' hc) (by grind) ℓ]
      simp [wsum, psum, h0, h1', (List.filter_eq_nil_iff (l := PB) (p := (·.1 == c))).2
        fun p hp => by grind [h2' p hp]]
    watch_name := fun ℓ c hc => by grind [h.watch_name ℓ c hc]
    watch_count := fun c pc' hc hcc ℓ => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      have := ((h.rep c pc' (hupd c pc' hc)).clause (by grind)).2.1
      grind [h.watch_count c pc' (hupd c pc' hc) (by grind) ℓ, hrange c h1 hc']
    roots := fun j hj => by grind [h.roots j hj, hroots j hj] },
    slackOk_iff.2 fun c pc' hc hreg => by
      simpa [h.slack_size, show c + 1 < s.cons.size by grind [hlive c pc' hc]] using
        slackOk_iff.1 hS c pc' (hupd c pc' hc) (by grind)⟩

theorem removeTail_snd (s : EState) (ts : Array (ℕ × ℕ)) (d i start : ℕ)
    (res : Option (Array Hint)) : (s.removeTail ts d i start res).2 = res := by
  simp only [EState.removeTail, Id.run]
  split <;> rfl

/-- **Removing the negation** after backtracking restores the invariant of the database. -/
theorem removal_spec {s₁ s₆ : EState} {G : ℕ → Option PBConstr} {neg : PBConstr}
    {ts : Array (ℕ × ℕ)} {d start : ℕ} {res : Option (Array Hint)}
    (h₁ : Inv s₁ G) (hd₁ : s₁.dirty = false)
    (hGi : G s₁.cons.size = none)
    (hI₆ : InvCore s₆ (Function.update G s₁.cons.size (some neg)))
    (hS₆ : SlackOk s₆ (Function.update G s₁.cons.size (some neg)))
    (he : AsgExt s₁.asg s₆.asg) (hv : s₁.vars.toList <+: s₆.vars.toList)
    (hcons : s₆.cons = s₁.cons.push s₆.cons[s₁.cons.size]!)
    (hcl : s₆.cons[s₁.cons.size]!.clause = false) (hst : s₆.cons[s₁.cons.size]!.start = start)
    (hrr : ∀ j, j ≠ s₁.cons.size → s₆.rootReason.get! j = s₁.rootReason.get! j)
    (hrl : s₆.rootLen = s₁.rootLen)
    (hrc6 : s₆.rootConflict = s₁.rootConflict) (hroots : s₆.roots = s₁.roots)
    (hocc : ∀ ℓ : ℕ, ∃ PA PB : List (ℕ × ℕ), s₆.occ[ℓ]!.toList = flatL (PA ++ PB) ∧
      (∀ p ∈ PA, p.1 ≠ s₁.cons.size) ∧ (∀ p ∈ PB, p.1 = s₁.cons.size) ∧
      PB.length = if 0 < d then (ts.toList.filter (·.2 == ℓ)).length else 0)
    (hts : ∀ p ∈ ts, p.2 < s₆.occ.size) :
    Inv ((s₆.backtrack s₁.rootLen).removeTail ts d s₁.cons.size start res).1 G ∧
    ((s₆.backtrack s₁.rootLen).removeTail ts d s₁.cons.size start res).1.cons = s₁.cons := by
  have hrl₁ := h₁.rootLen hd₁
  obtain ⟨⟨_, _, h7⟩, hI₇, hS₇, ht₇, hre₇⟩ := backtrack_spec hI₆ hS₆ (hrl₁ ▸ he.size_le)
  generalize s₆.backtrack s₁.rootLen = s₇ at h7 hI₇ hS₇ ht₇ hre₇ ⊢
  choose PA PB hPA using hocc
  have hfin : ∀ occ : Array (Array ℕ), occ.size = s₇.occ.size →
      (∀ ℓ : ℕ, occ[ℓ]!.toList = flatL (PA ℓ)) →
      Inv { s₇ with occ := occ, cons := s₇.cons.pop, cpos := s₇.cpos.pop,
                    alive := s₇.alive.set! s₁.cons.size 0, lits := s₇.lits.shrink start,
                    coeffs := s₇.coeffs.shrink start, slack := s₇.slack.pop } G ∧
      s₇.cons.pop = s₁.cons := fun occ hsz hF =>
    let hc7 : s₇.cons = s₁.cons.push s₆.cons[s₁.cons.size]! := (congrArg EState.cons h7).trans hcons
    let ⟨hc, hs⟩ := removeNeg_core (s := s₇) (occ := occ) (PA := PA) (st := start) hI₇ hS₇ hGi
      h₁.cons_pos ((congrArg Array.size hc7).trans (Array.size_push ..)).symm (h7 ▸ hcl)
      (fun j hj => Nat.ne_of_lt (h₁.roots j (hroots ▸ congrArg (·.roots) h7 ▸ hj)).1)
      (h7 ▸ hst) hsz (fun ℓ => ⟨hF ℓ, (hPA ℓ).2.1, PB ℓ, h7 ▸ (hPA ℓ).1, (hPA ℓ).2.2.1⟩)
    ⟨Inv.of_root h₁ hd₁ hc hs (h7 ▸ hrl) (h7 ▸ hrc6) (ht₇.trans (hrl₁ ▸ he.take_eq))
      (fun ℓ hℓ => hre₇.symm ▸ (asgExt_iff.1 he).2 ℓ hℓ) (h7 ▸ hv)
      (fun j hj => h7 ▸ hrr j (Nat.ne_of_lt ((h₁.live j).1 hj).1)),
      (congrArg Array.pop hc7).trans (Array.pop_push ..)⟩
  simp only [EState.removeTail, Id.run]
  split
  · rename_i hd
    rw [Array.forIn_pure_yield_eq_foldl, ← Array.foldl_toList]
    obtain ⟨⟨occ, hocc'⟩, hsz, hF⟩ := popAll PA ts.toList s₇
      (fun x hx => h7 ▸ hts x (by simpa using hx))
      (fun ℓ => ⟨PB ℓ, h7 ▸ (hPA ℓ).1, by rw [(hPA ℓ).2.2.2, ite_eq_left hd]⟩)
    rw [hocc'] at hsz hF ⊢
    exact hfin occ hsz hF
  · rename_i hd
    exact hfin s₇.occ rfl fun ℓ => by
      simpa [List.length_eq_zero_iff.1 (by rw [(hPA ℓ).2.2.2, ite_eq_right hd]), h7] using (hPA ℓ).1

end Cslib.Logic.PL.VeriPB.Elab.Sound

end
