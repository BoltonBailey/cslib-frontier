/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Eval

/-!
# Canonical post-order `Histree` construction

Classical canonical post-order `Histree` description `Cslib.Complexity.canonicalHistreeDesc` and
its well-formedness, out-of-range failure, leaf-evaluation, and internal lex-minimal preimage
invariants [Li2024].

## Main definitions

* `Cslib.Complexity.canonicalHistreeDesc`.

## Main results

* `Cslib.Complexity.evalDesc_canonicalHistreeDesc_spec`,
  `Cslib.Complexity.canonicalHistreeDesc_wellFormed`,
  `Cslib.Complexity.canonicalHistreeDesc_failed_not_in_range`,
  `Cslib.Complexity.canonicalHistreeDesc_inRange_eval`.

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Classical in
private noncomputable def lexMinPreimage (C : List Bool → List Bool) (N : ℕ)
    (target : List Bool) : Option (List Bool) :=
  if h : ∃ x : List Bool, x.length = N ∧ C x = target then
    let hex : ∃ v : ℕ, ∃ x : List Bool, x.length = N ∧ C x = target ∧
        BitString.binaryValue x = v :=
      let ⟨x, hx, hCx⟩ := h
      ⟨_, x, hx, hCx, rfl⟩
    some (BitString.binaryWord N (Nat.find hex))
  else none

private theorem lexMinPreimage_eq_none_iff {C : List Bool → List Bool} {N : ℕ}
    {target : List Bool} :
    lexMinPreimage C N target = none ↔ ∀ x : List Bool, x.length = N → C x ≠ target := by
  unfold lexMinPreimage
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨x, hx, hCx⟩ := h
    exact ⟨x, hx, hCx⟩
  · push Not at h
    exact ⟨fun _ => h, fun _ => rfl⟩

private theorem lexMinPreimage_eq_some_spec {C : List Bool → List Bool} {N : ℕ}
    {target x : List Bool} (h : lexMinPreimage C N target = some x) :
    x.length = N ∧ C x = target ∧
      ∀ x' : List Bool, x'.length = N → C x' = target →
        BitString.binaryValue x ≤ BitString.binaryValue x' := by
  unfold lexMinPreimage at h
  split_ifs at h with hex
  obtain ⟨rfl⟩ := Option.some.inj h
  classical
  let hex' : ∃ v : ℕ, ∃ y : List Bool, y.length = N ∧ C y = target ∧
      BitString.binaryValue y = v :=
    let ⟨y, hy, hCy⟩ := hex
    ⟨_, y, hy, hCy, rfl⟩
  obtain ⟨y, hy, hCy, hbv⟩ := Nat.find_spec hex'
  have hlt : Nat.find hex' < 2 ^ N := hbv ▸ hy ▸ BitString.binaryValue_lt_two_pow y
  have hword : BitString.binaryWord N (Nat.find hex') = y :=
    BitString.binaryValue_injective_of_length_eq
      ((BitString.length_binaryWord hlt).trans hy.symm)
      ((BitString.binaryValue_binaryWord N _).trans hbv.symm)
  exact ⟨BitString.length_binaryWord hlt, hword ▸ hCy, fun x' hx' hCx' =>
    (BitString.binaryValue_binaryWord N _).symm ▸ Nat.find_min' hex' ⟨x', hx', hCx', rfl⟩⟩

private noncomputable def buildSubtree (C : List Bool → List Bool) (N : ℕ)
    (f : List Bool → List Bool) (pref : List Bool) : ℕ →
    Sum (List Bool) (List Bool × List (List Bool) × List Bool × List Bool)
  | 0 => .inl (f pref)
  | h + 1 =>
    match buildSubtree C N f (pref ++ [false]) h with
    | .inr (u, ls, vL, vR) => .inr (false :: u, ls, vL, vR)
    | .inl vL =>
      match buildSubtree C N f (pref ++ [true]) h with
      | .inr (u, ls, vL', vR') => .inr (true :: u, vL :: ls, vL', vR')
      | .inl vR =>
        match lexMinPreimage C N (vL ++ vR) with
        | some seed => .inl seed
        | none => .inr ([], [], vL, vR)

private def descOfSubtree :
    Sum (List Bool) (List Bool × List (List Bool) × List Bool × List Bool) → HistreeDesc
  | .inl r => HistreeDesc.inRange r
  | .inr (u, ls, vL, vR) => HistreeDesc.failed u ls vL vR

/-- Canonical succinct description `D*` of `Histree(C, f)` of height `d` [Li2024]. -/
noncomputable def canonicalHistreeDesc (C : List Bool → List Bool) (N d : ℕ)
    (f : List Bool → List Bool) : HistreeDesc :=
  descOfSubtree (buildSubtree C N f [] d)

private theorem buildSubtree_invariants {C : List Bool → List Bool} {N : ℕ}
    {f : List Bool → List Bool} {d : ℕ}
    (hf : ∀ j, j.length = d → (f j).length = N) :
    ∀ (h : ℕ) (pref : List Bool), pref.length + h = d →
      match buildSubtree C N f pref h with
      | .inl r => r.length = N
      | .inr (u, ls, vL, vR) =>
        u.length < h ∧ ls.length = u.count true ∧
          (∀ s ∈ ls, s.length = N) ∧ vL.length = N ∧ vR.length = N ∧
          ∀ x : List Bool, x.length = N → C x ≠ vL ++ vR := by
  intro h
  induction h with
  | zero =>
    intro pref hp
    exact hf pref (by omega)
  | succ h ih =>
    intro pref hp
    have hp' (b : Bool) : (pref ++ [b]).length + h = d := by
      simp only [List.length_append, List.length_singleton]
      omega
    have ihL := ih (pref ++ [false]) (hp' false)
    have ihR := ih (pref ++ [true]) (hp' true)
    unfold buildSubtree
    cases hL : buildSubtree C N f (pref ++ [false]) h with
    | inr p =>
      rcases p with ⟨u, ls, vL, vR⟩
      rw [hL] at ihL
      exact ⟨Nat.succ_lt_succ ihL.1, by simp [ihL.2.1], ihL.2.2.1, ihL.2.2.2.1,
        ihL.2.2.2.2.1, ihL.2.2.2.2.2⟩
    | inl vL =>
      rw [hL] at ihL
      cases hR : buildSubtree C N f (pref ++ [true]) h with
      | inr p =>
        rcases p with ⟨u, ls, vL', vR'⟩
        rw [hR] at ihR
        exact ⟨Nat.succ_lt_succ ihR.1, by simp [ihR.2.1],
          fun s hs => (List.mem_cons.1 hs).elim (· ▸ ihL) (ihR.2.2.1 s),
          ihR.2.2.2.1, ihR.2.2.2.2.1, ihR.2.2.2.2.2⟩
      | inl vR =>
        rw [hR] at ihR
        dsimp only
        cases hpre : lexMinPreimage C N (vL ++ vR) with
        | some seed => exact (lexMinPreimage_eq_some_spec hpre).1
        | none =>
          exact ⟨Nat.succ_pos h, rfl, (fun _ h => nomatch h), ihL, ihR,
            lexMinPreimage_eq_none_iff.1 hpre⟩

private theorem evalDesc_failed_cons (C : List Bool → List Bool) (N : ℕ) (b : Bool)
    (u : List Bool) (ls : List (List Bool)) (vL vR rest sL : List Bool) :
    evalDesc C N (HistreeDesc.failed (b :: u) (cond b (sL :: ls) ls) vL vR) (b :: rest) =
      evalDesc C N (HistreeDesc.failed u ls vL vR) rest := by
  refine Option.ext fun v => ?_
  rw [evalDesc_failed_eq_some_iff rfl, evalDesc_failed_eq_some_iff rfl]
  simp only [HistreeDesc.failed, List.cons_append, List.cons.injEq, true_and]
  refine or_congr_left ⟨?_, fun ⟨k, hk, hgk, π, hrest, hv⟩ =>
    ⟨k + 1, Nat.succ_lt_succ hk, hgk, π, by simpa [List.take_succ_cons] using hrest,
      by cases b <;> simpa [List.count_cons] using hv⟩⟩
  rintro ⟨_ | k, hk, hgk, π, hrest, hv⟩
  · simp_all
  · exact ⟨k, Nat.lt_of_succ_lt_succ hk, hgk, π, by simpa [List.take_succ_cons] using hrest,
      by cases b <;> simpa [List.count_cons] using hv⟩

@[local simp] private theorem evalDesc_inRange (C : List Bool → List Bool) (N : ℕ)
    (r node : List Bool) :
    evalDesc C N (HistreeDesc.inRange r) node = some (ggmEval C N r node) :=
  evalDesc_of_isFailed_false rfl node

private theorem evalDesc_descOfSubtree_cons {C : List Bool → List Bool} {N d : ℕ}
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {h : ℕ} {pref : List Bool} (hp : pref.length + (h + 1) = d)
    (b : Bool) (rest v : List Bool)
    (hv : evalDesc C N (descOfSubtree (buildSubtree C N f pref (h + 1))) (b :: rest) = some v) :
    evalDesc C N (descOfSubtree (buildSubtree C N f (pref ++ [b]) h)) rest = some v := by
  unfold buildSubtree at hv
  cases hL : buildSubtree C N f (pref ++ [false]) h with
  | inr pL =>
    rcases pL with ⟨uL, lsL, vLL, vRL⟩
    rw [hL] at hv
    cases b
    · simpa [descOfSubtree, hL, ← evalDesc_failed_cons C N false uL lsL vLL vRL rest []] using hv
    · have hdom := (isSome_evalDesc_iff (C := C) (N := N) (true :: rest)).1
        (Option.isSome_iff_exists.2 ⟨v, hv⟩)
      simp [descOfSubtree, HistreeDesc.failed, postOrderLt_cons_cons] at hdom
  | inl sL =>
    rw [hL] at hv
    cases hR : buildSubtree C N f (pref ++ [true]) h with
    | inr pR =>
      rcases pR with ⟨uR, lsR, vLR, vRR⟩
      rw [hR] at hv
      cases b
      · have hhead := evalDesc_append (evalDesc_failed_leftSibling (C := C) (N := N)
          (D := HistreeDesc.failed (true :: uR) (sL :: lsR) vLR vRR) rfl (Nat.succ_pos _) rfl) rest
        simpa [descOfSubtree, hL, HistreeDesc.failed] using hhead.symm.trans hv
      · simpa [descOfSubtree, hR, ← evalDesc_failed_cons C N true uR lsR vLR vRR rest sL] using hv
    | inl sR =>
      rw [hR] at hv
      dsimp only at hv
      cases hpre : lexMinPreimage C N (sL ++ sR) with
      | none =>
        rw [hpre] at hv
        have hval := evalDesc_append (evalDesc_failed_child (C := C) (N := N)
          (D := HistreeDesc.failed [] [] sL sR) rfl b) rest
        cases b <;> simpa [descOfSubtree, hL, hR, HistreeDesc.failed] using hval.symm.trans hv
      | some seed =>
        rw [hpre, descOfSubtree, evalDesc_inRange] at hv
        obtain ⟨_, hCs, _⟩ := lexMinPreimage_eq_some_spec hpre
        have hinv (bit : Bool) := buildSubtree_invariants (C := C) hf h (pref ++ [bit])
          (by simpa [Nat.add_assoc, Nat.add_comm 1] using hp)
        have hsL_len : sL.length = N := by simpa [hL] using hinv false
        have hsR_len : sR.length = N := by simpa [hR] using hinv true
        have hC_len : (C seed).length = 2 * N := by
          rw [hCs, List.length_append, hsL_len, hsR_len, two_mul]
        have hstep : ggmStep C N seed b = if b then sR else sL := by
          cases b <;>
            simp [ggmStep, clampOut_eq hC_len, hCs,
              List.take_left' hsL_len, List.drop_left' hsL_len]
        cases b <;> simpa [descOfSubtree, hL, hR, ggmEval, List.foldl_cons, hstep] using hv

private theorem evalDesc_descOfSubtree_eq_inl {C : List Bool → List Bool} {N d : ℕ}
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N) :
    ∀ (h : ℕ) (pref : List Bool), pref.length + h = d →
      ∀ (π v : List Bool), π.length ≤ h →
        evalDesc C N (descOfSubtree (buildSubtree C N f pref h)) π = some v →
          buildSubtree C N f (pref ++ π) (h - π.length) = .inl v ∧
          (π.length < h → ∀ v' : List Bool, v'.length = N → C v' = C v →
            BitString.binaryValue v ≤ BitString.binaryValue v') := by
  intro h
  induction h with
  | zero =>
    intro pref _ π v hπ hv
    obtain rfl : π = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hπ)
    rw [buildSubtree, descOfSubtree, evalDesc_inRange, ggmEval_nil, Option.some.injEq] at hv
    exact ⟨by simpa [buildSubtree] using hv, fun hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ h ih =>
    intro pref hp π v hπ hv
    cases π with
    | nil =>
      cases hsub : buildSubtree C N f pref (h + 1) with
      | inr _ =>
        have hdom := (isSome_evalDesc_iff (C := C) (N := N) []).1
          (Option.isSome_iff_exists.2 ⟨v, hsub ▸ hv⟩)
        simp [descOfSubtree, HistreeDesc.failed, postOrderLt_nil_left] at hdom
      | inl r =>
        rw [hsub, descOfSubtree, evalDesc_inRange, ggmEval_nil, Option.some.injEq] at hv
        subst hv
        refine ⟨by simpa using hsub, fun _ => ?_⟩
        unfold buildSubtree at hsub
        split at hsub <;> try contradiction
        split at hsub <;> try contradiction
        split at hsub <;> try contradiction
        rename_i _ _ _ hpre
        obtain rfl := Sum.inl.inj hsub
        obtain ⟨_, hCv, hmin⟩ := lexMinPreimage_eq_some_spec hpre
        simpa only [hCv] using hmin
    | cons b rest =>
      rw [show pref ++ (b :: rest) = (pref ++ [b]) ++ rest by simp, List.length_cons,
        Nat.succ_sub_succ, Nat.succ_lt_succ_iff]
      exact ih (pref ++ [b]) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hp) rest v
        (Nat.le_of_succ_le_succ hπ) (evalDesc_descOfSubtree_cons hf hp b rest v hv)

/-- Every node evaluated by `evalDesc` on `canonicalHistreeDesc C N d f` equals `f` at depth-`d`
leaves and has lex-minimal `binaryValue` among `N`-bit `C`-preimages at internal nodes
(`|π| < d`). -/
theorem evalDesc_canonicalHistreeDesc_spec {C : List Bool → List Bool} {N d : ℕ}
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {π v : List Bool}
    (hv : evalDesc C N (canonicalHistreeDesc C N d f) π = some v) :
    (π.length = d → v = f π) ∧
    (π.length < d → ∀ v' : List Bool, v'.length = N → C v' = C v →
      BitString.binaryValue v ≤ BitString.binaryValue v') := by
  refine ⟨fun hlen => ?_, fun hlt =>
    (evalDesc_descOfSubtree_eq_inl hf d [] (by simp) π v hlt.le hv).2 hlt⟩
  have h1 := (evalDesc_descOfSubtree_eq_inl hf d [] (by simp) π v hlen.le hv).1
  simp only [List.nil_append, hlen, Nat.sub_self, buildSubtree, Sum.inl.injEq] at h1
  exact h1.symm

/-- `canonicalHistreeDesc` is always well-formed. -/
theorem canonicalHistreeDesc_wellFormed {C : List Bool → List Bool} {N d : ℕ}
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N) :
    (canonicalHistreeDesc C N d f).wellFormed N d = true := by
  have hinv := buildSubtree_invariants (C := C) hf d [] (by simp)
  unfold canonicalHistreeDesc
  cases hsub : buildSubtree C N f [] d with
  | inl r =>
    rw [hsub] at hinv
    exact (HistreeDesc.wellFormed_iff_of_isFailed_false rfl).2 ⟨hinv, rfl, rfl, rfl, rfl⟩
  | inr p =>
    rcases p with ⟨u, ls, vL, vR⟩
    rw [hsub] at hinv
    exact (HistreeDesc.wellFormed_iff_of_isFailed_true rfl).2
      ⟨rfl, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1⟩

/-- If `canonicalHistreeDesc` fails, its children's concatenated labels `vL ++ vR` lie outside
`Range(C)` [Li2024]. -/
theorem canonicalHistreeDesc_failed_not_in_range {C : List Bool → List Bool} {N d : ℕ}
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    (hfail : (canonicalHistreeDesc C N d f).isFailed = true) :
    ∀ x : List Bool, x.length = N →
      C x ≠ (canonicalHistreeDesc C N d f).vL ++ (canonicalHistreeDesc C N d f).vR := by
  have hinv := buildSubtree_invariants (C := C) hf d [] (by simp)
  unfold canonicalHistreeDesc at hfail ⊢
  cases hsub : buildSubtree C N f [] d with
  | inl _ =>
    rw [hsub] at hfail
    simp [descOfSubtree, HistreeDesc.inRange] at hfail
  | inr p =>
    rcases p with ⟨_, _, _, _⟩
    rw [hsub] at hinv
    exact hinv.2.2.2.2.2

/-- If `canonicalHistreeDesc` succeeds (`isFailed = false`), its GGM tree computes `f` at every
`d`-bit leaf [Li2024]. -/
theorem canonicalHistreeDesc_inRange_eval {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    (hok : (canonicalHistreeDesc C N d f).isFailed = false) :
    ∀ j : List Bool, j.length = d →
      ggmEval C N (canonicalHistreeDesc C N d f).rootSeed j = f j := fun j hj => by
  have _ := hC
  exact (evalDesc_canonicalHistreeDesc_spec hf (evalDesc_of_isFailed_false hok j)).1 hj

end Cslib.Complexity
