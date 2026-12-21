/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Karger.Memory.Layout

/-!
# The contraction structure over memory: contraction

`contract u v` merges supervertex `v` into `u` and moves the last supervertex into slot `v`, in
the layout of `Karger.Memory.Layout`. It is the memory-level counterpart of the machine-level
`postRandStep` after the scans, in three phases, each with its own weakest-precondition lemma:

1. **Degrees and total** (`mergeDegrees`). Four reads, then the total becomes `S - 2 W u v` and
   the degree of `u` becomes `(D u - W u v) + (D v - W u v)`.
2. **Merge** (`mergeLoop`). For every `c ∉ {u, v}`, the entries `(u, c)` and `(c, u)` become
   `W u c + W v c`. Row and column `v` are left as they are: compaction overwrites them, or they
   fall outside the graph.
3. **Shrinking** (`shrink`). The size becomes `m = k - 1`. When `v` is not `m`, the degree of `m`
   moves to slot `v`, and row and column `m` move to row and column `v` (`compact`,
   `compactLoop`).

The matrix in memory part-way through each loop is a pure function of the matrix before it
(`mergedTo`, `compactedTo`), and the matrix after both is `contractMatrix`
(`mergedTo_eq_contractMatrix`, `compactedTo_mergedTo_eq_contractMatrix`). These are the only
intermediate invariants, and they are stated on matrices, not on memory. The degree and total
updates are the identities of `WeightedCut.Contraction` (`rowDeg_mergePair_u`,
`rowDeg_mergePair_other`, `rowDeg_contractMatrix`, `totalDoubledWeight_contractMatrix`), used
unchanged.

A contraction of `k` supervertices costs at most `7 k + 7` memory units (`wp_contract`). The
machine-level counterparts are `phaseADegrees_exec`, `mergeLoop_exec`, `compactPhase_exec` and
`postRandStep_exec` in `Cslib.Algorithms.WordRAM.Karger`.

## Main definitions

* `mergedTo`, `compactedTo`: the matrix part-way through each loop.
* `mergeDegrees`, `mergeStep`, `mergeLoop`, `compactStep`, `compactLoop`, `compact`, `shrink`,
  `contract`: the programs.

## Main results

* `mergedTo_eq_mergePair`, `compactedTo_eq`, `mergedTo_eq_contractMatrix`,
  `compactedTo_mergedTo_eq_contractMatrix`: the loops compute `contractMatrix`.
* `wp_mergeDegrees`, `wp_mergeLoop`, `wp_compactLoop`, `wp_compact`, `wp_shrink`: the effect and
  cost of each phase.
* `wp_contract`: `contract u v` realizes `contractGraph`, preserves the invariant, writes only the
  layout's cells and costs at most `7 k + 7` memory units.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Karger.Memory

open Finset Cslib.WordRAM Cslib.WeightedCut Cslib.Algorithms.Karger Cslib.DataStructure
  Cslib.DataStructure.Memory Cslib.DataStructure.StateTransitionSpec

/-! ## The matrix during the loops -/

/-- The matrix `M` part-way through merging `v` into `u`: the entries `(u, j)` and `(j, u)` for
`j < c` other than `u` and `v` hold `M u j + M v j`, and every other entry is `M`'s. -/
def mergedTo (M : ℕ → ℕ → ℕ) (u v c i j : ℕ) : ℕ :=
  if i = u ∧ j < c ∧ j ≠ u ∧ j ≠ v then M u j + M v j
  else if j = u ∧ i < c ∧ i ≠ u ∧ i ≠ v then M u i + M v i
  else M i j

/-- The matrix `M` part-way through moving row and column `m` to row and column `v`: the entries
`(v, j)` and `(j, v)` for `j < c` other than `v` hold `M m j`, and every other entry is `M`'s. -/
def compactedTo (M : ℕ → ℕ → ℕ) (v m c i j : ℕ) : ℕ :=
  if i = v ∧ j < c ∧ j ≠ v then M m j
  else if j = v ∧ i < c ∧ i ≠ v then M m i
  else M i j

section Pure

variable {M : ℕ → ℕ → ℕ} {u v m c : ℕ}

@[simp] theorem mergedTo_zero (i j : ℕ) : mergedTo M u v 0 i j = M i j := by
  simp [mergedTo]

/-- Merging skips `u` and `v`. -/
theorem mergedTo_succ_of_mem (hc : c = u ∨ c = v) : mergedTo M u v (c + 1) = mergedTo M u v c :=
  funext₂ fun i j => by grind [mergedTo]

/-- One merge step writes `(u, c)`, then `(c, u)`. -/
theorem mergedTo_succ (hu : c ≠ u) (hv : c ≠ v) (i j : ℕ) :
    mergedTo M u v (c + 1) i j =
      if i = c ∧ j = u then M u c + M v c
      else if i = u ∧ j = c then M u c + M v c
      else mergedTo M u v c i j := by
  grind [mergedTo]

/-- The merge reads `(u, c)` before writing it. -/
theorem mergedTo_left (hu : c ≠ u) : mergedTo M u v c u c = M u c := by
  simp [mergedTo, hu]

/-- The merge reads `(v, c)`, which it never writes. -/
theorem mergedTo_right (huv : u ≠ v) (hu : c ≠ u) : mergedTo M u v c v c = M v c := by
  simp [mergedTo, hu, huv.symm]

/-- **The merge computes `mergePair`** away from `v`, on a multigraph. -/
theorem mergedTo_eq_mergePair {k : ℕ} {W : Fin k → Fin k → ℕ} (hW : IsMultigraph W)
    (hM : ∀ a b : Fin k, M a b = W a b) {u v : Fin k} {a b : Fin k} (ha : a ≠ v) (hb : b ≠ v) :
    mergedTo M u v k a b = mergePair W u v a b := by
  by_cases hab : a = b
  · subst hab
    have h : ¬((a : ℕ) = u ∧ (a : ℕ) < k ∧ (a : ℕ) ≠ u ∧ (a : ℕ) ≠ v) := fun h => h.2.2.1 h.1
    simp only [mergedTo, mergePair, h, ite_false, true_or, ite_true, hM, hW.2]
  · simp only [mergedTo, mergePair, hab, ha, hb, or_self, ite_false, Fin.val_inj, a.isLt, b.isLt,
      true_and, Fin.val_inj.not, not_false_eq_true, and_true]
    by_cases hau : a = u
    · subst hau
      simp [Ne.symm hab, hM]
    · by_cases hbu : b = u
      · subst hbu
        simp [hau, hM, hW.1 a b, hW.1 a v]
      · simp [hau, hbu, hM]

@[simp] theorem compactedTo_zero (i j : ℕ) : compactedTo M v m 0 i j = M i j := by
  simp [compactedTo]

/-- Compaction skips `v`. -/
theorem compactedTo_succ_of_eq (hc : c = v) : compactedTo M v m (c + 1) = compactedTo M v m c :=
  funext₂ fun i j => by grind [compactedTo]

/-- One compaction step writes `(v, c)`, then `(c, v)`. -/
theorem compactedTo_succ (hc : c ≠ v) (i j : ℕ) :
    compactedTo M v m (c + 1) i j =
      if i = c ∧ j = v then M m c
      else if i = v ∧ j = c then M m c
      else compactedTo M v m c i j := by
  grind [compactedTo]

/-- Compaction reads `(m, c)`, which it never writes. -/
theorem compactedTo_last (hm : m ≠ v) (hc : c ≠ v) : compactedTo M v m c m c = M m c := by
  simp [compactedTo, hm, hc]

/-- **Compaction moves row and column `m` into slot `v`**, for a matrix symmetric in row and
column `m` whose entries `(v, v)` and `(m, m)` agree. -/
theorem compactedTo_eq (hsym : ∀ i < m, i ≠ v → M m i = M i m) (hdiag : M v v = M m m) {i j : ℕ}
    (hi : i < m) (hj : j < m) :
    compactedTo M v m m i j = M (if i = v then m else i) (if j = v then m else j) := by
  unfold compactedTo
  by_cases hiv : i = v <;> by_cases hjv : j = v <;> simp [hiv, hjv, hdiag, hi, hj, hsym]

/-- The index of `embedCompact v i`: `m` at the removed slot, `i` elsewhere. -/
theorem val_embedCompact {m : ℕ} (v : Fin (m + 1)) (i : Fin m) :
    (embedCompact v i : ℕ) = if (i : ℕ) = v then m else i := by
  simp only [embedCompact]
  split_ifs <;> rfl

/-- **The merge alone computes `contractMatrix`** when `v` is the last supervertex. -/
theorem mergedTo_eq_contractMatrix {W : Fin (m + 1) → Fin (m + 1) → ℕ} (hW : IsMultigraph W)
    (hM : ∀ a b : Fin (m + 1), M a b = W a b) {u v : Fin (m + 1)} (hv : (v : ℕ) = m)
    (i j : Fin m) : mergedTo M u v (m + 1) i j = contractMatrix W u v i j := by
  grind [contractMatrix, val_embedCompact,
    mergedTo_eq_mergePair hW hM (a := embedCompact v i) (b := embedCompact v j)]

/-- **The merge and the compaction compute `contractMatrix`** when `v` is not the last
supervertex. -/
theorem compactedTo_mergedTo_eq_contractMatrix {W : Fin (m + 1) → Fin (m + 1) → ℕ}
    (hW : IsMultigraph W) (hM : ∀ a b : Fin (m + 1), M a b = W a b) {u v : Fin (m + 1)}
    (huv : u ≠ v) (hv : (v : ℕ) < m) (i j : Fin m) :
    compactedTo (mergedTo M u v (m + 1)) v m m i j = contractMatrix W u v i j := by
  have hmerge := @mergedTo_eq_mergePair M (m + 1) W hW hM u v
  have hdiag : mergedTo M u v (m + 1) v v = 0 := by
    simp [mergedTo, Fin.val_ne_of_ne huv.symm, hM, hW.2]
  grind [compactedTo, contractMatrix, embedCompact,
    (isMultigraph_mergePair hW u v).1, (isMultigraph_mergePair hW u v).2,
    hmerge (a := embedCompact v i) (b := embedCompact v j),
    hmerge (a := Fin.last m) (b := i.castSucc)]

/-- The merged row `u` away from `u` and `v`. -/
theorem mergePair_left {W : Fin (m + 1) → Fin (m + 1) → ℕ} {u v c : Fin (m + 1)} (huv : u ≠ v)
    (hcu : c ≠ u) (hcv : c ≠ v) : mergePair W u v u c = W u c + W v c := by
  simp [mergePair, Ne.symm hcu, huv, hcv]

/-- Entries of the merged matrix away from `v` are at most the total weight. -/
theorem mergePair_le_totalDoubledWeight {W : Fin (m + 1) → Fin (m + 1) → ℕ} (hW : IsMultigraph W)
    {u v a b : Fin (m + 1)} (huv : u ≠ v) (ha : a ≠ v) (hb : b ≠ v) :
    mergePair W u v a b ≤ totalDoubledWeight W := by
  have := entry_le_totalDoubledWeight (contractMatrix W u v) (compactIdx v a ha) (compactIdx v b hb)
  grind [contractMatrix, embedCompact_compactIdx, totalDoubledWeight_contractMatrix hW huv]

/-- Degrees of the merged matrix away from `v` are at most the total weight. -/
theorem rowDeg_mergePair_le_totalDoubledWeight {W : Fin (m + 1) → Fin (m + 1) → ℕ}
    (hW : IsMultigraph W) {u v a : Fin (m + 1)} (huv : u ≠ v) (ha : a ≠ v) :
    rowDeg (mergePair W u v) a ≤ totalDoubledWeight W := by
  have h := rowDeg_le_totalDoubledWeight (contractMatrix W u v) (compactIdx v a ha)
  grind [rowDeg_contractMatrix, embedCompact_compactIdx, totalDoubledWeight_contractMatrix hW huv]

end Pure

/-! ## The loops -/

attribute [local simp] wp_lift_bind wp_lift StateTransitionSpec.stepFn step_read step_write
  valid_read valid_write charge_read charge_write

attribute [local grind =] Function.update_apply Layout.size Layout.total Layout.degree Layout.weight
  Layout.limit Layout.footprint Block.Owns Finset.mem_Ico

variable (L : Layout) {w : ℕ}

/-- Merge index `c`: the entries `(u, c)` and `(c, u)` become `W u c + W v c`. -/
def mergeStep (u v c : ℕ) : Prog Unit := do
  let a ← (L.row u).get c
  let b ← (L.row v).get c
  (L.row u).set c (a + b)
  (L.row c).set u (a + b)

/-- Merge `v` into `u` at the indices `c, …, c + n - 1`, skipping `u` and `v`. -/
def mergeLoop (u v : ℕ) : ℕ → ℕ → Prog Unit
  | 0, _ => pure ()
  | n + 1, c =>
    (if c = u ∨ c = v then pure () else mergeStep L u v c) >>= fun _ => mergeLoop u v n (c + 1)

/-- Compact index `c`: the entries `(v, c)` and `(c, v)` become `W m c`. -/
def compactStep (v m c : ℕ) : Prog Unit := do
  let a ← (L.row m).get c
  (L.row v).set c a
  (L.row c).set v a

/-- Move row and column `m` into slot `v` at the indices `c, …, c + n - 1`, skipping `v`. -/
def compactLoop (v m : ℕ) : ℕ → ℕ → Prog Unit
  | 0, _ => pure ()
  | n + 1, c =>
    (if c = v then pure () else compactStep L v m c) >>= fun _ => compactLoop v m n (c + 1)

variable {L}

/-- One merge step reads two entries and writes two. -/
theorem wp_mergeStep {s : Memory.State} {u v c : ℕ} (hu : u < L.capacity) (hv : v < L.capacity)
    (hc : c < L.capacity) (hw : L.weight.base + L.weight.length ≤ s.frontier)
    (hfit : Fits w (L.mat s.mem u c + L.mat s.mem v c)) {Q : Unit → Memory.State → ℕ → Prop}
    (hQ : Q () ⟨Function.update (Function.update s.mem ((L.row u).base + c)
      (L.mat s.mem u c + L.mat s.mem v c)) ((L.row c).base + u)
        (L.mat s.mem u c + L.mat s.mem v c), s.frontier⟩ 4) :
    (Memory.spec w).wp charge (mergeStep L u v c) Q s := by
  simpa [mergeStep, Layout.mat, (Layout.row_base_add_lt hu hc).trans_le hw,
    (Layout.row_base_add_lt hv hc).trans_le hw, (Layout.row_base_add_lt hc hu).trans_le hw]
    using ⟨hfit, hQ⟩

/-- One compaction step reads one entry and writes two. -/
theorem wp_compactStep {s : Memory.State} {v m c : ℕ} (hv : v < L.capacity) (hm : m < L.capacity)
    (hc : c < L.capacity) (hw : L.weight.base + L.weight.length ≤ s.frontier)
    (hfit : Fits w (L.mat s.mem m c)) {Q : Unit → Memory.State → ℕ → Prop}
    (hQ : Q () ⟨Function.update (Function.update s.mem ((L.row v).base + c) (L.mat s.mem m c))
      ((L.row c).base + v) (L.mat s.mem m c), s.frontier⟩ 3) :
    (Memory.spec w).wp charge (compactStep L v m c) Q s := by
  simpa [compactStep, Layout.mat, (Layout.row_base_add_lt hm hc).trans_le hw,
    (Layout.row_base_add_lt hv hc).trans_le hw, (Layout.row_base_add_lt hc hv).trans_le hw]
    using ⟨hfit, hQ⟩

/-- Two writes of the same value inside the weight field leave every cell outside it unchanged. -/
theorem update_update_of_not_owns {m : ℕ → ℕ} {i j i' j' : ℕ} (hi : i < L.capacity)
    (hj : j < L.capacity) (hi' : i' < L.capacity) (hj' : j' < L.capacity) (x : ℕ) {a : ℕ}
    (ha : ¬L.weight.Owns a) :
    Function.update (Function.update m ((L.row i).base + j) x) ((L.row i').base + j') x a =
      m a := by
  grind [Layout.row_base_add_lt hi hj, Layout.row_base_add_lt hi' hj', Layout.row, Block.Owns]

private theorem wp_symUpdateLoop {loop : ℕ → ℕ → Prog Unit} {body : ℕ → Prog Unit}
    {skip : ℕ → Prop} [DecidablePred skip] {F : ℕ → ℕ → ℕ → ℕ} {val : ℕ → ℕ} {p k cost : ℕ}
    (hp : p < L.capacity) (hk : k ≤ L.capacity)
    (h0 : ∀ c, loop 0 c = pure ())
    (hs : ∀ n c, loop (n + 1) c = (if skip c then pure () else body c) >>= fun _ => loop n (c + 1))
    (hskip : ∀ c < k, skip c → F (c + 1) = F c)
    (hsucc : ∀ c < k, ¬skip c → ∀ i j,
      F (c + 1) i j = if i = c ∧ j = p then val c else if i = p ∧ j = c then val c else F c i j)
    (hbody : ∀ c < k, ¬skip c → ∀ (s : Memory.State) (Q : Unit → Memory.State → ℕ → Prop),
      L.weight.base + L.weight.length ≤ s.frontier →
      (∀ i j, i < L.capacity → j < L.capacity → L.mat s.mem i j = F c i j) →
      Q () ⟨Function.update (Function.update s.mem ((L.row p).base + c) (val c))
        ((L.row c).base + p) (val c), s.frontier⟩ cost →
      (Memory.spec w).wp charge (body c) Q s) :
    ∀ (n c : ℕ) (s : Memory.State), c + n ≤ k → L.weight.base + L.weight.length ≤ s.frontier →
      (∀ i j, i < L.capacity → j < L.capacity → L.mat s.mem i j = F c i j) →
      (Memory.spec w).wp charge (loop n c)
        (fun _ s' t => s'.frontier = s.frontier ∧ (∀ a, ¬L.weight.Owns a → s'.mem a = s.mem a) ∧
          (∀ i j, i < L.capacity → j < L.capacity → L.mat s'.mem i j = F (c + n) i j) ∧
          t ≤ cost * n) s
  | 0, c, s, _, _, hmat => h0 c ▸ ⟨rfl, fun _ _ => rfl, hmat, le_rfl⟩
  | n + 1, c, s, hn, hw, hmat => by
    have ih := wp_symUpdateLoop hp hk h0 hs hskip hsucc hbody n (c + 1)
    rw [hs, wp_bind]
    split_ifs with hc
    · exact (wp_pure ..).2 <| wp_mono (fun _ _ _ ⟨hf, hfr, hm, ht⟩ =>
        ⟨hf, hfr, Nat.add_right_comm c n 1 ▸ hm, by grind⟩)
        (ih s (by omega) hw fun i j hi hj => by rw [hmat i j hi hj, hskip c (by omega) hc])
    · exact hbody c (by omega) hc s _ hw hmat <| wp_mono (fun _ _ _ ⟨hf, hfr, hm, ht⟩ =>
        ⟨hf, fun a ha => (hfr a ha).trans
          (update_update_of_not_owns hp (by omega) (by omega) hp _ ha),
          Nat.add_right_comm c n 1 ▸ hm, by grind⟩)
        (ih _ (by omega) hw fun i j hi hj => by
          grind [Layout.mat_update, hsucc c, hmat i j hi hj])

/-- **The merge loop.** From the matrix `M` merged up to index `c`, merging `n` more indices
within `k` leaves it merged up to `c + n`, changes no cell outside the weight field, and costs
at most `4 n` memory units. -/
theorem wp_mergeLoop {M : ℕ → ℕ → ℕ} {u v k : ℕ} (hu : u < k) (hv : v < k) (huv : u ≠ v)
    (hk : k ≤ L.capacity) (hfit : ∀ c < k, c ≠ u → c ≠ v → Fits w (M u c + M v c)) :
    ∀ (n c : ℕ) (s : Memory.State), c + n ≤ k → L.weight.base + L.weight.length ≤ s.frontier →
      (∀ i j, i < L.capacity → j < L.capacity → L.mat s.mem i j = mergedTo M u v c i j) →
      (Memory.spec w).wp charge (mergeLoop L u v n c)
        (fun _ s' t => s'.frontier = s.frontier ∧ (∀ a, ¬L.weight.Owns a → s'.mem a = s.mem a) ∧
          (∀ i j, i < L.capacity → j < L.capacity →
            L.mat s'.mem i j = mergedTo M u v (c + n) i j) ∧ t ≤ 4 * n) s :=
  wp_symUpdateLoop (hu.trans_le hk) hk (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => mergedTo_succ_of_mem) (fun _ _ _ => mergedTo_succ (by grind) (by grind))
    fun c hck hc s Q hw hmat hQ => by
      have hx : L.mat s.mem u c + L.mat s.mem v c = M u c + M v c := by
        grind [hmat u c, hmat v c, mergedTo_left, mergedTo_right huv]
      exact wp_mergeStep (hu.trans_le hk) (hv.trans_le hk) (by omega) hw
        (hx ▸ hfit c hck (by grind) (by grind)) (hx ▸ hQ)

/-- **The compaction loop.** From the matrix `M` compacted up to index `c`, compacting `n` more
indices within `m` leaves it compacted up to `c + n`, changes no cell outside the weight field,
and costs at most `3 n` memory units. -/
theorem wp_compactLoop {M : ℕ → ℕ → ℕ} {v m : ℕ} (hv : v < m) (hm : m < L.capacity)
    (hfit : ∀ c < m, c ≠ v → Fits w (M m c)) :
    ∀ (n c : ℕ) (s : Memory.State), c + n ≤ m → L.weight.base + L.weight.length ≤ s.frontier →
      (∀ i j, i < L.capacity → j < L.capacity → L.mat s.mem i j = compactedTo M v m c i j) →
      (Memory.spec w).wp charge (compactLoop L v m n c)
        (fun _ s' t => s'.frontier = s.frontier ∧ (∀ a, ¬L.weight.Owns a → s'.mem a = s.mem a) ∧
          (∀ i j, i < L.capacity → j < L.capacity →
            L.mat s'.mem i j = compactedTo M v m (c + n) i j) ∧ t ≤ 3 * n) s :=
  wp_symUpdateLoop (hv.trans hm) hm.le (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ hc => compactedTo_succ_of_eq hc) (fun _ _ hc => compactedTo_succ hc)
    fun c hcm hc s Q hw hmat hQ => by
      have hx : L.mat s.mem m c = M m c := by grind [hmat m c, compactedTo_last hv.ne' hc]
      exact wp_compactStep (hv.trans hm) hm (by omega) hw (hx ▸ hfit c hcm hc) (hx ▸ hQ)

/-! ## Contraction -/

variable (L)

/-- Update the total and the degree of `u` for merging `v` into `u`. -/
def mergeDegrees (u v : ℕ) : Prog Unit := do
  let S ← L.total.get 0
  let x ← (L.row u).get v
  let du ← L.degree.get u
  let dv ← L.degree.get v
  L.total.set 0 (S - 2 * x)
  L.degree.set u (du - x + (dv - x))

/-- Move the last supervertex `m` into slot `v`: its degree, then its row and column. -/
def compact (v m : ℕ) : Prog Unit := do
  let d ← L.degree.get m
  L.degree.set v d
  compactLoop L v m m 0

/-- Shrink to `m` supervertices, moving supervertex `m` into slot `v` unless `v` is `m`. -/
def shrink (v m : ℕ) : Prog Unit := do
  L.size.set 0 m
  if v < m then compact L v m else pure ()

/-- **Contraction**: update the total and the degree of `u`, merge `v` into `u`, and move the last
supervertex into slot `v`. -/
def contract (u v : ℕ) : Prog Unit := do
  let k ← L.size.get 0
  mergeDegrees L u v
  mergeLoop L u v k 0
  shrink L v (k - 1)

variable {L}

/-- The degree and total update reads four cells and writes two. -/
theorem wp_mergeDegrees {s : Memory.State} (hs : Inv L w s) {u v : ℕ} (hu : u < L.capacity)
    (hv : v < L.capacity) {S D : ℕ}
    (hS : s.mem L.total.base - 2 * s.mem ((L.row u).base + v) = S)
    (hD : s.mem (L.degree.base + u) - s.mem ((L.row u).base + v) +
      (s.mem (L.degree.base + v) - s.mem ((L.row u).base + v)) = D) (hSf : Fits w S)
    (hDf : Fits w D) {Q : Unit → Memory.State → ℕ → Prop}
    (hQ : Q () ⟨Function.update (Function.update s.mem L.total.base S) (L.degree.base + u) D,
      s.frontier⟩ 6) :
    (Memory.spec w).wp charge (mergeDegrees L u v) Q s := by
  simpa [mergeDegrees, hs.lt_frontier L.total_mem_footprint,
    (Layout.row_base_add_lt hu hv).trans_le hs.weight_le,
    hs.lt_frontier (L.degree_mem_footprint hu), hs.lt_frontier (L.degree_mem_footprint hv),
    hS, hD, hSf, hDf] using hQ

/-- **The compaction phase.** It copies the degree of `m` to slot `v`, moves row and column `m`
into slot `v`, changes no other cell outside the weight field, and costs at most `3 m + 2`. -/
theorem wp_compact {s : Memory.State} {M : ℕ → ℕ → ℕ} {v m : ℕ} (hv : v < m)
    (hm : m < L.capacity) (hlim : L.limit ≤ s.frontier) (hd : Fits w (s.mem (L.degree.base + m)))
    (hfit : ∀ c < m, c ≠ v → Fits w (M m c))
    (hmat : ∀ i j, i < L.capacity → j < L.capacity → L.mat s.mem i j = M i j) :
    (Memory.spec w).wp charge (compact L v m)
      (fun _ s' t => s'.frontier = s.frontier ∧
        (∀ a, ¬L.weight.Owns a → a ≠ L.degree.base + v → s'.mem a = s.mem a) ∧
        s'.mem (L.degree.base + v) = s.mem (L.degree.base + m) ∧
        (∀ i j, i < L.capacity → j < L.capacity → L.mat s'.mem i j = compactedTo M v m m i j) ∧
        t ≤ 3 * m + 2) s := by
  simpa [compact] using ⟨by grind, ⟨by grind, hd⟩,
    wp_mono (fun _ _ _ ⟨hf, hfr, hmc, ht⟩ =>
      ⟨hf, fun a ha hav => by grind [hfr a], by grind [hfr (L.degree.base + v)],
        by simpa using hmc, by omega⟩)
      (wp_compactLoop hv hm hfit m 0 _ (by omega) hlim fun i j hi hj => by
        grind [compactedTo_zero, Layout.mat, Layout.row, hmat i j hi hj])⟩

/-- **The tail of a contraction.** From the state after the merge, with the total and the degrees
of the merged graph in place, shrinking to `m` supervertices ends in a state satisfying the
invariant that abstracts to `contractMatrix`, and costs at most `3 m + 3`. -/
theorem wp_shrink {s s₂ : Memory.State} (hs : Inv L w s) {m : ℕ}
    {W : Fin (m + 1) → Fin (m + 1) → ℕ} (hW : IsMultigraph W)
    (hWm : ∀ a b : Fin (m + 1), L.mat s.mem a b = W a b) {u v : Fin (m + 1)} (huv : u ≠ v)
    (hk : m + 1 ≤ L.capacity) (hS : Fits w (totalDoubledWeight W))
    (hf : s₂.frontier = s.frontier) (hfr : ∀ a ∉ L.footprint, s₂.mem a = s.mem a)
    (htot : s₂.mem L.total.base = totalDoubledWeight (contractMatrix W u v))
    (hdeg : ∀ a : Fin (m + 1), a ≠ v → s₂.mem (L.degree.base + a) = rowDeg (mergePair W u v) a)
    (hmat : ∀ i j, i < L.capacity → j < L.capacity →
      L.mat s₂.mem i j = mergedTo (L.mat s.mem) u v (m + 1) i j) :
    (Memory.spec w).wp charge (shrink L v m)
      (fun _ s' t => s'.frontier = s.frontier ∧ (∀ a ∉ L.footprint, s'.mem a = s.mem a) ∧
        abs L s' = ⟨m, contractMatrix W u v⟩ ∧ Inv L w s' ∧ t ≤ 3 * m + 3) s₂ := by
  simpa [shrink, (hs.lt_frontier L.size_mem_footprint).trans_eq hf.symm,
    hs.capacity_fits.of_le (show m ≤ L.capacity by omega)] using wp_mono
    (Q := fun _ (s' : Memory.State) t => s'.frontier = s₂.frontier ∧
      (∀ a, ¬L.weight.Owns a → a ≠ L.degree.base + v →
        s'.mem a = Function.update s₂.mem L.size.base m a) ∧
      ((v : ℕ) < m → s'.mem (L.degree.base + v) = s₂.mem (L.degree.base + m)) ∧
      (∀ i j : Fin m, L.mat s'.mem i j = contractMatrix W u v i j) ∧ t ≤ 3 * m + 2)
    (fun _ s' t ⟨hf', hfr', hdv', hm', ht'⟩ =>
      let ⟨habs', hinv'⟩ := abs_eq_and_inv (s := s') (isMultigraph_contractMatrix hW u v)
        (hf' ▸ hf ▸ hs.allocated) hs.capacity_fits (by omega) (by grind [hfr' L.size.base]) hm'
        (fun i => by grind [rowDeg_contractMatrix, embedCompact, hfr' (L.degree.base + i),
          hdeg (Fin.last m), hdeg i.castSucc, Fin.val_castSucc])
        (by grind [hfr' L.total.base])
        (hS.of_le (by grind [totalDoubledWeight_contractMatrix hW huv]))
      ⟨hf'.trans hf, fun a ha => by grind [hfr' a, hfr a ha], habs', hinv', by omega⟩)
    (by
      have hmat₃ i j (hi : i < L.capacity) (hj : j < L.capacity) :=
        (Layout.mat_update_of_not_owns L.not_owns_size m hi hj).trans (hmat i j hi hj)
      split_ifs with hvm
      · have hlast : Fin.last m ≠ v := Fin.ne_of_val_ne (by simpa using hvm.ne')
        exact wp_mono (fun _ _ _ ⟨hf₄, hfr₄, hd₄, hm₄, ht₄⟩ => ⟨hf₄, hfr₄, fun _ => by grind,
          fun i j => (hm₄ i j (by omega) (by omega)).trans
            (compactedTo_mergedTo_eq_contractMatrix hW hWm huv hvm i j), ht₄⟩) <|
        wp_compact (M := mergedTo (L.mat s.mem) u v (m + 1)) hvm (by omega) (hf ▸ hs.allocated)
          (hS.of_le (by grind [hdeg _ hlast, rowDeg_mergePair_le_totalDoubledWeight hW huv hlast]))
          (fun c hc hcv => hS.of_le (by
            grind [mergedTo_eq_mergePair hW hWm hlast (Fin.ne_of_val_ne (i := ⟨c, by omega⟩) hcv),
              mergePair_le_totalDoubledWeight hW huv hlast
                (Fin.ne_of_val_ne (i := ⟨c, by omega⟩) hcv)])) hmat₃
      · exact ⟨rfl, fun _ _ _ => rfl, fun h => absurd h hvm,
          fun i j => (hmat₃ i j (by omega) (by omega)).trans
            (mergedTo_eq_contractMatrix hW hWm (by omega) i j), Nat.zero_le _⟩)

/-- **Contraction over memory.** On two distinct supervertices `u` and `v`, `contract u v` ends
in a state satisfying the invariant that abstracts to `contractGraph`. It changes no cell outside
the layout and costs at most `7 k + 7` memory units. -/
theorem wp_contract {s : Memory.State} (hs : Inv L w s) {u v : ℕ}
    (hvalid : spec.valid (abs L s) (.contract u v)) :
    (Memory.spec w).wp charge (contract L u v)
      (fun _ s' t => s'.frontier = s.frontier ∧ (∀ a ∉ L.footprint, s'.mem a = s.mem a) ∧
        abs L s' = contractGraph (abs L s) u v ∧ Inv L w s' ∧
        t ≤ 7 * (abs L s).size + 7) s := by
  obtain ⟨hu, hv, huv⟩ := hvalid
  rcases hm : s.mem L.size.base with _ | m
  · simp [abs_size, hm] at hu
  let W : Fin (m + 1) → Fin (m + 1) → ℕ := fun a b => L.mat s.mem a b
  have habs : abs L s = ⟨m + 1, W⟩ := congrArg (L.graph · s.mem) hm
  obtain ⟨-, -, hW, hdeg, htot⟩ := hs.cells habs
  simp only [habs] at hu hv ⊢
  let u' : Fin (m + 1) := ⟨u, hu⟩
  let v' : Fin (m + 1) := ⟨v, hv⟩
  have ⟨huv', hk, hS⟩ : u' ≠ v' ∧ m + 1 ≤ L.capacity ∧ Fits w (totalDoubledWeight W) :=
    ⟨Fin.ne_of_val_ne huv, hm ▸ hs.size_le, htot ▸ hs.total_fits⟩
  rw [contractGraph_fin W u' v', contract, wp_lift_bind]
  simp only [StateTransitionSpec.stepFn, step_read, valid_read, charge_read, Nat.add_zero, hm,
    Nat.add_sub_cancel, wp_bind, hs.lt_frontier L.size_mem_footprint, true_and]
  refine wp_mergeDegrees hs (by omega) (by omega)
    (S := totalDoubledWeight (contractMatrix W u' v')) (D := rowDeg (mergePair W u' v') u')
    (by grind [totalDoubledWeight_contractMatrix hW huv', Layout.mat])
    (by grind [hdeg u', hdeg v', rowDeg_mergePair_u hW huv', hW.1 v' u', Layout.mat])
    (hS.of_le (by grind [totalDoubledWeight_contractMatrix hW huv']))
    (hS.of_le (rowDeg_mergePair_le_totalDoubledWeight hW huv' huv')) ?_
  refine wp_mono (fun _ s₂ t₂ ⟨hf₂, hfr₂, hm₂, ht₂⟩ => wp_mono
      (fun _ _ _ ⟨hf, hfr, habs', hs', ht⟩ => ⟨hf, hfr, habs', hs', by omega⟩)
      (wp_shrink hs hW (fun _ _ => rfl) huv' hk hS hf₂
        (fun a ha => by grind [hfr₂ a]) (by grind [hfr₂ L.total.base])
        (fun a ha => by grind [hfr₂ (L.degree.base + a), hdeg a, rowDeg_mergePair_other hW huv'])
        (by simpa using hm₂)))
    (wp_mergeLoop (M := L.mat s.mem) hu hv huv hk
      (fun c hc hcu hcv => hS.of_le (by
        grind [mergePair_left (W := W) huv' (Fin.ne_of_val_ne (i := ⟨c, hc⟩) hcu)
            (Fin.ne_of_val_ne (i := ⟨c, hc⟩) hcv),
          mergePair_le_totalDoubledWeight hW huv' huv' (Fin.ne_of_val_ne (i := ⟨c, hc⟩) hcv)]))
      (m + 1) 0 _ (by omega) hs.weight_le fun i j hi hj => by
        grind [mergedTo_zero, Layout.mat, Layout.row])

end Cslib.Algorithms.Lean.Karger.Memory
