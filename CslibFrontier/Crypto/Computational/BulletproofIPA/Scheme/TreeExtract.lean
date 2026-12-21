/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Extract
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Pure-Scalar `4 ^ k`-Leaf Tree Extractor

Word-level realization of the recursive `4 ^ k`-leaf tree extractor `IPATree.extract` from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.IPATreeNodeWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPATreeWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encIPATreeNodeWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encIPATreeWord`: flat level-by-level word representation of
  a `4 ^ k`-leaf IPA transcript tree and its `enc_structure` encodings, together with
  `IPATree.toWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractTreeWord`: uniform bottom-up pure-scalar extractor
  combining `ipaExtractStepWord` and `foldDecompVecWord` across all `k` levels.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaExtractTreeWord`: uniform
  `ComputableInPolyTime` certificate for `ipaExtractTreeWord` on arbitrary `IPATreeWord` inputs.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractTreeWord_witness_spec`: when `ipaExtractTreeWord`
  returns `.witness wWord` on an accepting `IPATree`, `wWord` encodes a valid opening of `P` under
  `gens`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractTreeWord_relation_spec`: when `ipaExtractTreeWord`
  returns `.relation relWord` on an accepting `IPATree`, `relWord` encodes a non-trivial
  `DLRelation gens`.

## Implementation notes

* `ipaExtractTreeWord` folds bottom-up over `tree.levels.reverse`, checking
  `4 * nodes.length = acc.length` at every level. Because each pass shrinks `acc.length` by a
  factor of `4` while doubling the per-entry vector-length bound `B`, the product `acc.length * B`
  remains bounded by `tree.leaves.length` at every step, giving a direct polynomial accumulator
  size bound for `ComputableInPolyTime.foldlWith_inv` on all inputs (including malformed trees).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA

/-! ### Word-level tree representation and encodings -/

/-- Word-level internal node of a `4 ^ k`-leaf IPA transcript tree: one halving round's cross
terms `(L, R)` and four natural-number challenges. -/
@[ext] structure IPATreeNodeWord where
  /-- Encoded cross-term commitments `(L, R)`. -/
  round : IPARoundWord
  /-- Four natural-number challenges for the four child subtrees. -/
  challenges : List ℕ
  deriving DecidableEq

/-- Flat level-by-level word representation of a `4 ^ k`-leaf IPA transcript tree: `levels` lists
internal nodes from root (`level 0`, `1` node) to depth `k - 1` (`4 ^ (k - 1)` nodes), and
`leaves` holds the `4 ^ k` leaf witness pairs `(finalA, finalB)` in left-to-right order. -/
@[ext] structure IPATreeWord where
  /-- Internal levels from root (`level 0`) to depth `k - 1`. -/
  levels : List (List IPATreeNodeWord)
  /-- Leaf witnesses `(finalA, finalB)` at depth `k`. -/
  leaves : List IPAWitnessWord
  deriving DecidableEq

/-- Bit-string encoding of `IPATreeNodeWord`. -/
enc_structure encIPATreeNodeWord : IPATreeNodeWord where
  round : encIPARoundWord,
  challenges : (encList encNat)

/-- Bit-string encoding of `IPATreeWord`. -/
enc_structure encIPATreeWord : IPATreeWord where
  levels : (encList (encList encIPATreeNodeWord)),
  leaves : (encList encIPAWitnessWord)

/-- Convert a typed `k`-round `IPATree` into its flat level-by-level `IPATreeWord`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPATree.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) :
    {k : ℕ} → IPATree (ZMod (F.order d)) (F.Carrier d) k → IPATreeWord
  | _, .leaf a b => ⟨[], [⟨[a.val], [b.val]⟩]⟩
  | _, .node round x _ children =>
    let s0 := (children 0).toWord F d
    let s1 := (children 1).toWord F d
    let s2 := (children 2).toWord F d
    let s3 := (children 3).toWord F d
    ⟨[⟨round.toWord F d, List.ofFn fun j => (x j).val.val⟩] ::
      List.zipWith (· ++ ·)
        (List.zipWith (· ++ ·) s0.levels s1.levels)
        (List.zipWith (· ++ ·) s2.levels s3.levels),
     (s0.leaves ++ s1.leaves) ++ (s2.leaves ++ s3.leaves)⟩

/-! ### Bottom-up word-level tree extractor -/

variable (F : PrimeOrderGroupFamily)

/-- If `r` is a relation, lift it at challenge `x` via `foldDecompVecWord`; otherwise return
`fallback`. -/
private def ipaUnfoldOrElse (d : F.Desc) (x : ℕ) (r fallback : IPAExtractResultWord) :
    IPAExtractResultWord :=
  if r.relation?.isSome then
    let rel := r.relation?.getD ⟨[], [], 0⟩
    .relation (F.foldDecompVecWord d x rel.a rel.b rel.z)
  else fallback

/-- Combine four child extraction results at an internal node `node`: lift the first child
relation via `foldDecompVecWord`, or combine four child witnesses via `ipaExtractStepWord`. -/
private def ipaExtractNodeWord (d : F.Desc) (node : IPATreeNodeWord)
    (r0 r1 r2 r3 : IPAExtractResultWord) : IPAExtractResultWord :=
  let step := F.ipaExtractStepWord d
    (node.challenges.getD 0 0) (node.challenges.getD 1 0)
    (node.challenges.getD 2 0) (node.challenges.getD 3 0)
    (r0.witness?.getD ⟨[], []⟩) (r1.witness?.getD ⟨[], []⟩)
    (r2.witness?.getD ⟨[], []⟩) (r3.witness?.getD ⟨[], []⟩)
  F.ipaUnfoldOrElse d (node.challenges.getD 0 0) r0
    (F.ipaUnfoldOrElse d (node.challenges.getD 1 0) r1
      (F.ipaUnfoldOrElse d (node.challenges.getD 2 0) r2
        (F.ipaUnfoldOrElse d (node.challenges.getD 3 0) r3 step)))

/-- One bottom-up extraction pass across a level of `nodes`, reducing `4 * nodes.length` child
results into `nodes.length` parent results (returning `[]` on length mismatch). -/
private def ipaExtractLevelWord (d : F.Desc) (acc : List IPAExtractResultWord)
    (nodes : List IPATreeNodeWord) : List IPAExtractResultWord :=
  let defRes : IPAExtractResultWord := .witness ⟨[], []⟩
  if 4 * nodes.length = acc.length then
    nodes.zipIdx.map fun p =>
      F.ipaExtractNodeWord d p.1
        (acc.getD (4 * p.2) defRes) (acc.getD (4 * p.2 + 1) defRes)
        (acc.getD (4 * p.2 + 2) defRes) (acc.getD (4 * p.2 + 3) defRes)
  else []

/-- Bottom-up pure-scalar extractor for a `4 ^ k`-leaf `IPATreeWord`. -/
def ipaExtractTreeWord (d : F.Desc) (tree : IPATreeWord) : IPAExtractResultWord :=
  let q := F.order d
  let init : List IPAExtractResultWord :=
    tree.leaves.map fun w => .witness ⟨[w.a.getD 0 0 % q], [w.b.getD 0 0 % q]⟩
  (tree.levels.reverse.foldl (F.ipaExtractLevelWord d) init).getD 0 (.witness ⟨[], []⟩)

/-- Extracting a `0`-round singleton leaf IPA transcript returns its modular witness directly. -/
theorem ipaExtractTreeWord_singleton (d : F.Desc) (a b : ℕ) :
    F.ipaExtractTreeWord d ⟨[], [⟨[a], [b]⟩]⟩ =
      .witness ⟨[a % F.order d], [b % F.order d]⟩ := by
  simp [ipaExtractTreeWord]

/-! ### Polynomial-time certification -/

private theorem ipaExtractNodeWord_isBounded (d : F.Desc) {n : ℕ} (node : IPATreeNodeWord)
    {r0 r1 r2 r3 : IPAExtractResultWord}
    (h0 : r0.IsBounded (F.order d) n) (h1 : r1.IsBounded (F.order d) n)
    (h2 : r2.IsBounded (F.order d) n) (h3 : r3.IsBounded (F.order d) n) :
    (F.ipaExtractNodeWord d node r0 r1 r2 r3).IsBounded (F.order d) (2 * n) := by
  have hstep (x : ℕ) {r fb : IPAExtractResultWord} (hr : r.IsBounded (F.order d) n)
      (hfb : fb.IsBounded (F.order d) (2 * n)) :
      (F.ipaUnfoldOrElse d x r fb).IsBounded (F.order d) (2 * n) := by
    cases r with
    | witness _ => exact hfb
    | relation _ => exact F.foldDecompVecWord_isBounded d _ ⟨hr.a_length, hr.b_length⟩
  exact hstep _ h0 <| hstep _ h1 <| hstep _ h2 <| hstep _ h3 <|
    F.ipaExtractStepWord_isBounded d _ _ _ _ <| by
      cases r0 with
      | witness _ => exact ⟨h0.a_length, h0.b_length⟩
      | relation _ => simp [IPAExtractResultWord.witness?]

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_ipaExtractStepWord

private theorem ipaExtractLevelWord_inv (d : F.Desc) (L : ℕ)
    (acc : List IPAExtractResultWord) (nodes : List IPATreeNodeWord)
    (hinv : ∃ B, 0 < B ∧ acc.length * B ≤ L ∧
      ∀ r ∈ acc, r.IsBounded (F.order d) B) :
    ∃ B', 0 < B' ∧ (F.ipaExtractLevelWord d acc nodes).length * B' ≤ L ∧
      ∀ r ∈ F.ipaExtractLevelWord d acc nodes, r.IsBounded (F.order d) B' := by
  obtain ⟨B, hB0, hBL, hbd⟩ := hinv
  dsimp only [ipaExtractLevelWord]
  split_ifs with hlen
  · refine ⟨2 * B, by omega, by simp only [List.length_map, List.length_zipIdx]; nlinarith, ?_⟩
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    simp only [List.length_map, List.length_zipIdx, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add] at hi ⊢
    have hmem (t : ℕ) (ht : t < 4) : acc.getD (4 * i + t) (.witness ⟨[], []⟩) ∈ acc := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 * i + t < acc.length)]
    exact F.ipaExtractNodeWord_isBounded d nodes[i] (hbd _ (by simpa using hmem 0 (by decide)))
      (hbd _ (hmem 1 (by decide))) (hbd _ (hmem 2 (by decide))) (hbd _ (hmem 3 (by decide)))
  · exact ⟨1, by omega, by simp, fun _ h => by cases h⟩

/-- `ipaExtractTreeWord` is uniformly computable in polynomial time on all `IPATreeWord` inputs. -/
@[fun_prop]
theorem computableInPolyTime_ipaExtractTreeWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tree : α → IPATreeWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htree : ComputableInPolyTime tree enc encIPATreeWord) :
    ComputableInPolyTime (fun a => F.ipaExtractTreeWord (d a) (tree a))
      enc encIPAExtractResultWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hL : ComputableInPolyTime (fun a => (tree a).leaves.length) enc encUnary := by realize_ppt
  have hql : PolyBounded (fun a => (enc a).length) (fun a => (F.order (d a)).bits.length) := by
    simpa only [encNat_apply] using hq.polyBounded_length
  refine (ComputableInPolyTime.listGetDWithInput ?_ (.const 0)
    (IPAExtractResultWord.witness ⟨[], []⟩)).of_enc_eq fun _ => rfl
  refine ComputableInPolyTime.foldlWith_inv (step := F.ipaExtractLevelWord)
    hd (by realize_ppt) (by realize_ppt)
    (by realize_ppt [ipaExtractLevelWord, ipaExtractNodeWord, ipaUnfoldOrElse])
    (fun a acc => ∃ B, 0 < B ∧ acc.length * B ≤ (tree a).leaves.length ∧
      ∀ r ∈ acc, r.IsBounded (F.order (d a)) B)
    (fun a => ⟨1, Nat.one_pos, by simp, fun _ hr => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      refine ⟨by simp, by simp, ?_, ?_⟩ <;> simp [Nat.mod_lt _ (F.prime_order (d a)).pos]⟩)
    (fun a acc nodes _ hinv => F.ipaExtractLevelWord_inv (d a) _ acc nodes hinv)
    (size := fun a => 18 * (tree a).leaves.length * (2 * (encNat (F.order (d a))).length + 1) +
      (tree a).leaves.length * (6 * (encNat (F.order (d a))).length + 25))
    (by growth_poly [hql]) fun a acc ⟨B, hB0, hBL, hbd⟩ => by
      have := le_trans (Nat.le_mul_of_pos_right acc.length hB0) hBL
      have := length_encList_le_mul encIPAExtractResultWord (le_refl acc.length) fun r hr =>
        length_encIPAExtractResultWord_le (hbd r hr)
      nlinarith

/-! ### Algebraic faithfulness and soundness specifications -/

private theorem ipaExtractLevelWord_append (d : F.Desc)
    (acc₁ acc₂ : List IPAExtractResultWord) (n₁ n₂ : List IPATreeNodeWord)
    (h₁ : 4 * n₁.length = acc₁.length) (h₂ : 4 * n₂.length = acc₂.length) :
    F.ipaExtractLevelWord d (acc₁ ++ acc₂) (n₁ ++ n₂) =
      F.ipaExtractLevelWord d acc₁ n₁ ++ F.ipaExtractLevelWord d acc₂ n₂ := by
  have hall : 4 * (n₁ ++ n₂).length = (acc₁ ++ acc₂).length := by
    simp only [List.length_append]; omega
  simp only [ipaExtractLevelWord, hall, h₁, h₂, ↓reduceIte]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_zipIdx, List.length_append] at hi
  have hget (t : ℕ) (ht : t < 4) : (acc₁ ++ acc₂)[4 * i + t]? =
      if i < n₁.length then acc₁[4 * i + t]? else acc₂[4 * (i - n₁.length) + t]? := by
    split_ifs with hlt
    · exact List.getElem?_append_left (by omega)
    · rw [List.getElem?_append_right (by omega),
        show 4 * i + t - acc₁.length = 4 * (i - n₁.length) + t by omega]
  by_cases hlt : i < n₁.length <;>
    simp [hlt, Nat.not_lt.mp, List.getD_eq_getElem?_getD, by simpa using hget 0 (by decide),
      hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private def ValidLevels : List (List IPATreeNodeWord) → ℕ → ℕ → Prop
  | [], m, r => m = r
  | n :: ns, m, r => 4 * n.length = m ∧ ValidLevels ns n.length r

private theorem ValidLevels.zipWith :
    ∀ {l₁ l₂ : List (List IPATreeNodeWord)} {m₁ m₂ r₁ r₂ : ℕ},
      l₁.length = l₂.length → ValidLevels l₁ m₁ r₁ → ValidLevels l₂ m₂ r₂ →
      ValidLevels (List.zipWith (· ++ ·) l₁ l₂) (m₁ + m₂) (r₁ + r₂)
  | [], [], _, _, _, _, _, h₁, h₂ => h₁ ▸ h₂ ▸ rfl
  | _ :: _, _ :: _, _, _, _, _, hlen, ⟨h₁, t₁⟩, ⟨h₂, t₂⟩ =>
    ⟨by simp only [List.length_append]; omega,
      (List.length_append ..) ▸ ValidLevels.zipWith (Nat.succ.inj hlen) t₁ t₂⟩

private theorem ValidLevels.append :
    ∀ {l₁ l₂ : List (List IPATreeNodeWord)} {m mid r : ℕ},
      ValidLevels l₁ m mid → ValidLevels l₂ mid r → ValidLevels (l₁ ++ l₂) m r
  | [], _, _, _, _, h₁, h₂ => h₁ ▸ h₂
  | _ :: _, _, _, _, _, ⟨h₁, t₁⟩, h₂ => ⟨h₁, ValidLevels.append t₁ h₂⟩

private theorem foldl_ipaExtractLevelWord_zip2 (d : F.Desc) :
    ∀ (l₁ l₂ : List (List IPATreeNodeWord)) (a₁ a₂ : List IPAExtractResultWord) {r₁ r₂ : ℕ},
      l₁.length = l₂.length → ValidLevels l₁ a₁.length r₁ → ValidLevels l₂ a₂.length r₂ →
      (List.zipWith (· ++ ·) l₁ l₂).foldl (F.ipaExtractLevelWord d) (a₁ ++ a₂) =
        l₁.foldl (F.ipaExtractLevelWord d) a₁ ++ l₂.foldl (F.ipaExtractLevelWord d) a₂
  | [], [], _, _, _, _, _, _, _ => rfl
  | n₁ :: t₁, n₂ :: t₂, a₁, a₂, _, _, hlen, ⟨h₁, ht₁⟩, ⟨h₂, ht₂⟩ => by
    simp only [List.zipWith_cons_cons, List.foldl_cons,
      F.ipaExtractLevelWord_append d a₁ a₂ n₁ n₂ h₁ h₂]
    exact foldl_ipaExtractLevelWord_zip2 d t₁ t₂ _ _ (Nat.succ.inj hlen)
      (by simpa [ipaExtractLevelWord, h₁] using ht₁)
      (by simpa [ipaExtractLevelWord, h₂] using ht₂)

private theorem ipaExtractTreeFold_merge (d : F.Desc) {k r₁ r₂ : ℕ}
    {l₁ l₂ : List (List IPATreeNodeWord)} {a₁ a₂ o₁ o₂ : List IPAExtractResultWord}
    (h₁ : l₁.length = k ∧ ValidLevels l₁.reverse a₁.length r₁ ∧
      l₁.reverse.foldl (F.ipaExtractLevelWord d) a₁ = o₁)
    (h₂ : l₂.length = k ∧ ValidLevels l₂.reverse a₂.length r₂ ∧
      l₂.reverse.foldl (F.ipaExtractLevelWord d) a₂ = o₂) :
    (List.zipWith (· ++ ·) l₁ l₂).length = k ∧
    ValidLevels (List.zipWith (· ++ ·) l₁ l₂).reverse (a₁ ++ a₂).length (r₁ + r₂) ∧
    (List.zipWith (· ++ ·) l₁ l₂).reverse.foldl (F.ipaExtractLevelWord d) (a₁ ++ a₂) =
      o₁ ++ o₂ := by
  have hrev := List.reverse_zipWith (f := (· ++ ·)) (h₁.1.trans h₂.1.symm)
  have hlen : l₁.reverse.length = l₂.reverse.length := by simp [h₁.1, h₂.1]
  refine ⟨by simp [h₁.1, h₂.1],
    by simpa only [hrev, List.length_append] using h₁.2.1.zipWith hlen h₂.2.1,
    by rw [hrev, F.foldl_ipaExtractLevelWord_zip2 d _ _ _ _ hlen h₁.2.1 h₂.2.1, h₁.2.2, h₂.2.2]⟩

private theorem ipaExtractTreeFold_node (d : F.Desc) {k : ℕ}
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
    (children : Fin 4 → IPATree (ZMod (F.order d)) (F.Carrier d) k)
    (hih : ∀ j : Fin 4,
      ((children j).toWord F d).levels.length = k ∧
      ValidLevels ((children j).toWord F d).levels.reverse
        (((children j).toWord F d).leaves.map fun w => IPAExtractResultWord.witness
          ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩).length 1 ∧
      ((children j).toWord F d).levels.reverse.foldl (F.ipaExtractLevelWord d)
          (((children j).toWord F d).leaves.map fun w =>
            .witness ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩) =
        [F.ipaExtractTreeWord d ((children j).toWord F d)]) :
    ((IPATree.node round x hx children).toWord F d).levels.length = k + 1 ∧
    ValidLevels ((IPATree.node round x hx children).toWord F d).levels.reverse
      (((IPATree.node round x hx children).toWord F d).leaves.map fun w =>
        IPAExtractResultWord.witness
          ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩).length 1 ∧
    ((IPATree.node round x hx children).toWord F d).levels.reverse.foldl
        (F.ipaExtractLevelWord d)
        (((IPATree.node round x hx children).toWord F d).leaves.map fun w =>
          .witness ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩) =
      [F.ipaExtractNodeWord d ⟨round.toWord F d, List.ofFn fun j => (x j).val.val⟩
        (F.ipaExtractTreeWord d ((children 0).toWord F d))
        (F.ipaExtractTreeWord d ((children 1).toWord F d))
        (F.ipaExtractTreeWord d ((children 2).toWord F d))
        (F.ipaExtractTreeWord d ((children 3).toWord F d))] := by
  have h0123 := F.ipaExtractTreeFold_merge d
    (F.ipaExtractTreeFold_merge d (hih 0) (hih 1))
    (F.ipaExtractTreeFold_merge d (hih 2) (hih 3))
  refine ⟨by simp [IPATree.toWord, h0123.1], ?_, ?_⟩
  · simp only [IPATree.toWord, List.reverse_cons, List.map_append]
    exact h0123.2.1.append (mid := 4) ⟨rfl, rfl⟩
  · simp only [IPATree.toWord, List.reverse_cons, List.map_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, h0123.2.2]
    simp [ipaExtractLevelWord]

private theorem ipaExtractTreeFold_toWord (d : F.Desc) :
    ∀ {k : ℕ} (t : IPATree (ZMod (F.order d)) (F.Carrier d) k),
      (t.toWord F d).levels.length = k ∧
      ValidLevels (t.toWord F d).levels.reverse
        ((t.toWord F d).leaves.map fun w => IPAExtractResultWord.witness
          ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩).length 1 ∧
      (t.toWord F d).levels.reverse.foldl (F.ipaExtractLevelWord d)
        ((t.toWord F d).leaves.map fun w =>
          .witness ⟨[w.a.getD 0 0 % F.order d], [w.b.getD 0 0 % F.order d]⟩) =
        [F.ipaExtractTreeWord d (t.toWord F d)]
  | 0, .leaf _ _ => ⟨rfl, rfl, by simp [ipaExtractTreeWord, IPATree.toWord]⟩
  | _ + 1, .node round x hx children =>
    let ⟨hl, hv, hfold⟩ := F.ipaExtractTreeFold_node d round x hx children fun j =>
      ipaExtractTreeFold_toWord d (children j)
    ⟨hl, hv, by simp only [ipaExtractTreeWord, hfold, List.getD_cons_zero]⟩

private theorem ipaExtractTreeWord_node (d : F.Desc) {k : ℕ}
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
    (children : Fin 4 → IPATree (ZMod (F.order d)) (F.Carrier d) k) :
    F.ipaExtractTreeWord d ((IPATree.node round x hx children).toWord F d) =
      F.ipaExtractNodeWord d ⟨round.toWord F d, List.ofFn fun j => (x j).val.val⟩
        (F.ipaExtractTreeWord d ((children 0).toWord F d))
        (F.ipaExtractTreeWord d ((children 1).toWord F d))
        (F.ipaExtractTreeWord d ((children 2).toWord F d))
        (F.ipaExtractTreeWord d ((children 3).toWord F d)) := by
  simp only [ipaExtractTreeWord, (F.ipaExtractTreeFold_node d round x hx children fun j =>
    F.ipaExtractTreeFold_toWord d (children j)).2.2, List.getD_cons_zero]

private theorem ipaUnfoldOrElse_spec (d : F.Desc) {k : ℕ}
    {gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1))} {P P' : F.Carrier d}
    {x : (ZMod (F.order d))ˣ} {r fallback : IPAExtractResultWord}
    (hr : match r with
      | .witness wWord =>
        ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k), w.toWord = wWord ∧
          ipaCommit (ipaFoldGenerators gens x) w = P'
      | .relation relWord =>
        ∃ rel : DLRelation (ipaFoldGenerators gens x), rel.coeffs.toWord = relWord)
    (hfb : ∀ w : IPAWitness (ZMod (F.order d)) (2 ^ k),
      r = .witness w.toWord → ipaCommit (ipaFoldGenerators gens x) w = P' →
      match fallback with
      | .witness wOut =>
        ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)), w.toWord = wOut ∧ ipaCommit gens w = P
      | .relation relWord => ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord) :
    match F.ipaUnfoldOrElse d x.val.val r fallback with
    | .witness wOut =>
      ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)), w.toWord = wOut ∧ ipaCommit gens w = P
    | .relation relWord => ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord := by
  cases r with
  | witness wWord =>
    obtain ⟨w, rfl, hc⟩ := hr
    simpa [ipaUnfoldOrElse, IPAExtractResultWord.relation?] using hfb w rfl hc
  | relation relWord =>
    obtain ⟨rel, rfl⟩ := hr
    simpa [ipaUnfoldOrElse, IPAExtractResultWord.relation?, IPABasisDecomp.toWord,
      DLRelation.ofFold] using
      ⟨DLRelation.ofFold rel,
        (F.foldDecompVecWord_toWord d x rel.coeffs.a rel.coeffs.b rel.coeffs.z).symm⟩

private theorem ipaExtractTreeWord_spec (d : F.Desc) :
    ∀ {k : ℕ} (t : IPATree (ZMod (F.order d)) (F.Carrier d) k)
      (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d),
      t.Accepts gens P →
      match F.ipaExtractTreeWord d (t.toWord F d) with
      | .witness wWord =>
        ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k), w.toWord = wWord ∧ ipaCommit gens w = P
      | .relation relWord =>
        ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord
  | 0, .leaf a b, gens, P, h => by
    rw [show F.ipaExtractTreeWord d ((IPATree.leaf a b).toWord F d) =
        .witness (⟨fun _ => a, fun _ => b⟩ : IPAWitness (ZMod (F.order d)) 1).toWord by
      simp [ipaExtractTreeWord, IPATree.toWord, IPAWitness.toWord,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]]
    exact ⟨⟨fun _ => a, fun _ => b⟩, rfl, h⟩
  | k + 1, .node round x hx children, gens, P, h => by
    rw [F.ipaExtractTreeWord_node d round x hx children]
    have ih (j : Fin 4) := ipaExtractTreeWord_spec d (children j)
      (ipaFoldGenerators gens (x j)) (ipaFoldTarget P round (x j)) (h j)
    simp only [ipaExtractNodeWord, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      List.getD_cons_zero, List.getD_cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
    refine F.ipaUnfoldOrElse_spec d (ih 0) fun tw0 h0 hc0 =>
      F.ipaUnfoldOrElse_spec d (ih 1) fun tw1 h1 hc1 =>
        F.ipaUnfoldOrElse_spec d (ih 2) fun tw2 h2 hc2 =>
          F.ipaUnfoldOrElse_spec d (ih 3) fun tw3 h3 hc3 => ?_
    have htw (j : Fin 4) : ipaCommit (ipaFoldGenerators gens (x j)) (![tw0, tw1, tw2, tw3] j) =
        ipaFoldTarget P round (x j) := by
      fin_cases j <;> assumption
    simp only [h0, h1, h2, h3, IPAExtractResultWord.witness?, Option.getD_some]
    cases hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val
        (x 3).val.val tw0.toWord tw1.toWord tw2.toWord tw3.toWord with
    | witness wWord =>
      exact (F.ipaExtractStepWord_witness_spec d gens P round x hx _ htw hext).imp
        fun _ ⟨hw, hP, _⟩ => ⟨hw, hP⟩
    | relation relWord =>
      exact F.ipaExtractStepWord_relation_spec d gens P round x hx _ htw hext

/-- When `ipaExtractTreeWord` returns `.witness wWord` on an accepting `k`-round `IPATree`,
`wWord` encodes a valid opening of `P` under `gens`. -/
theorem ipaExtractTreeWord_witness_spec (d : F.Desc) {k : ℕ}
    (t : IPATree (ZMod (F.order d)) (F.Carrier d) k)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d)
    (h : t.Accepts gens P) {wWord : IPAWitnessWord}
    (hext : F.ipaExtractTreeWord d (t.toWord F d) = .witness wWord) :
    ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k), w.toWord = wWord ∧ ipaCommit gens w = P := by
  simpa only [hext] using F.ipaExtractTreeWord_spec d t gens P h

/-- When `ipaExtractTreeWord` returns `.relation relWord` on an accepting `k`-round `IPATree`,
`relWord` encodes a non-trivial `DLRelation gens`. -/
theorem ipaExtractTreeWord_relation_spec (d : F.Desc) {k : ℕ}
    (t : IPATree (ZMod (F.order d)) (F.Carrier d) k)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k)) (P : F.Carrier d)
    (h : t.Accepts gens P) {relWord : IPABasisDecompWord}
    (hext : F.ipaExtractTreeWord d (t.toWord F d) = .relation relWord) :
    ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord := by
  simpa only [hext] using F.ipaExtractTreeWord_spec d t gens P h

/-! ### Inline non-vacuity witnesses -/

/-- Depth-`0` leaf extraction recovers the canonical single-entry witness, and `ipaExtractTreeWord`
is polynomial-time on `(d, tree)`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc) (a b : ZMod (F.order d)) :
    F.ipaExtractTreeWord d ((IPATree.leaf (G := F.Carrier d) a b).toWord F d) =
      .witness ⟨[a.val], [b.val]⟩ ∧
    ComputableInPolyTime (fun p : F.Desc × IPATreeWord => F.ipaExtractTreeWord p.1 p.2)
      (encProd F.encDesc encIPATreeWord) encIPAExtractResultWord :=
  ⟨by simp [ipaExtractTreeWord, IPATree.toWord, Nat.mod_eq_of_lt (ZMod.val_lt _)],
    F.computableInPolyTime_ipaExtractTreeWord (by realize_ppt) (by realize_ppt)⟩

/-- Depth-`1` honest 4-leaf tree satisfies `IPATree.Accepts` and extracts `w.toWord`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ 1))
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
    (w : IPAWitness (ZMod (F.order d)) (2 ^ 1)) :
    let t : IPATree (ZMod (F.order d)) (F.Carrier d) 1 :=
      .node (ipaCrossTerms gens w) x hx fun j =>
        .leaf ((ipaFoldWitness (k := 0) w (x j)).a 0)
          ((ipaFoldWitness (k := 0) w (x j)).b 0)
    t.Accepts gens (ipaCommit gens w) ∧
      F.ipaExtractTreeWord d (t.toWord F d) = .witness w.toWord := by
  refine ⟨fun j => ?_, ?_⟩
  · have hweq : (⟨fun _ => (ipaFoldWitness (k := 0) w (x j)).a 0,
        fun _ => (ipaFoldWitness (k := 0) w (x j)).b 0⟩ :
        IPAWitness (ZMod (F.order d)) (2 ^ 0)) = ipaFoldWitness (k := 0) w (x j) := by
      ext i <;>
        · have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          rw [hi]
    simpa only [IPATree.Accepts, hweq] using ipaCommit_fold gens w (x j)
  · have hleaf (j : Fin 4) :
        F.ipaExtractTreeWord d ((IPATree.leaf (G := F.Carrier d)
          ((ipaFoldWitness (k := 0) w (x j)).a 0)
          ((ipaFoldWitness (k := 0) w (x j)).b 0)).toWord F d) =
          .witness (ipaFoldWitness (k := 0) w (x j)).toWord := by
      simp [ipaExtractTreeWord, IPATree.toWord, IPAWitness.toWord,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]
    rw [F.ipaExtractTreeWord_node d (ipaCrossTerms gens w) x hx,
      hleaf 0, hleaf 1, hleaf 2, hleaf 3]
    simpa [ipaExtractNodeWord, ipaUnfoldOrElse, IPAExtractResultWord.relation?,
      IPAExtractResultWord.witness?] using
      F.ipaExtractStepWord_of_foldWitness d x hx w (fun j => ipaFoldWitness (k := 0) w (x j))
        (fun _ => rfl)

/-- Concrete `q = 11` distinct-square challenges (`1, 4, 9, 5`) together with a depth-`1`
accepting tree on degenerate zero generators whose inconsistent leaves force a `.relation` output.
-/
private example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) :
    let x11 : Fin 4 → (ZMod 11)ˣ :=
      ![⟨1, 1, rfl, rfl⟩, ⟨2, 6, rfl, rfl⟩, ⟨3, 4, rfl, rfl⟩, ⟨4, 3, rfl, rfl⟩]
    let gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ 1) := ⟨0, 0, 0⟩
    let t : IPATree (ZMod (F.order d)) (F.Carrier d) 1 :=
      .node ⟨0, 0⟩ x hx fun j => if j = 0 then .leaf 1 0 else .leaf 0 0
    (Pairwise fun i j => (x11 i).val ^ 2 ≠ (x11 j).val ^ 2) ∧
      t.Accepts gens 0 ∧
      (F.ipaExtractTreeWord d (t.toWord F d)).relation?.isSome = true := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine ⟨fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide,
    fun j => ?_, ?_⟩
  · dsimp only
    split_ifs <;>
      simp only [IPATree.Accepts, ipaCommit, ipaFoldGenerators, ipaFoldTarget, leftHalf, rightHalf,
        Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
  · cases hext : F.ipaExtractTreeWord d
        ((IPATree.node ⟨0, 0⟩ x hx fun j =>
          if j = 0 then .leaf 1 0 else .leaf 0 0).toWord F d) with
    | relation _ => rfl
    | witness wOut =>
      exfalso
      have hleaf (j : Fin 4) :
          F.ipaExtractTreeWord d ((if j = 0 then IPATree.leaf (G := F.Carrier d) 1 0
            else .leaf 0 0).toWord F d) =
          .witness (⟨fun _ => if j = 0 then 1 else 0, fun _ => 0⟩ :
            IPAWitness (ZMod (F.order d)) (2 ^ 0)).toWord := by
        fin_cases j <;> simp [ipaExtractTreeWord, IPATree.toWord, IPAWitness.toWord,
          Nat.mod_eq_of_lt (ZMod.val_lt _)]
      rw [F.ipaExtractTreeWord_node d ⟨0, 0⟩ x hx, hleaf 0, hleaf 1, hleaf 2, hleaf 3] at hext
      have hch (j : Fin 4) (n : ℕ) (hn : n = j.val) :
          (List.ofFn fun i : Fin 4 => (x i).val.val).getD n 0 = (x j).val.val := by
        subst hn
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
          Option.getD_some, Fin.eta]
      simp only [ipaExtractNodeWord, ipaUnfoldOrElse, IPAExtractResultWord.relation?,
        IPAExtractResultWord.witness?, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.getD_some, hch 0 0 rfl, hch 1 1 rfl, hch 2 2 rfl, hch 3 3 rfl] at hext
      obtain ⟨w, _, _, hfold⟩ := F.ipaExtractStepWord_witness_spec d ⟨0, 0, 0⟩ 0 ⟨0, 0⟩ x hx
        (fun j => ⟨fun _ => if j = 0 then 1 else 0, fun _ => 0⟩)
        (fun _ => by
          simp only [ipaCommit, ipaFoldGenerators, ipaFoldTarget, leftHalf, rightHalf,
            Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]) hext
      have h0 := congrFun (congrArg IPAWitness.a (hfold 0)) 0
      have h1 := congrFun (congrArg IPAWitness.a (hfold 1)) 0
      have h2 := congrFun (congrArg IPAWitness.a (hfold 2)) 0
      simp only [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx, Fin.val_zero, Nat.pow_zero,
        add_zero, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide]
        at h0 h1 h2
      have hxi (j : Fin 4) : (x j).val * (x j)⁻¹.val = 1 := Units.mul_inv (x j)
      have ha0 : w.a ⟨0, by omega⟩ = 0 := by
        have hmul : ((x 1).val ^ 2 - (x 2).val ^ 2) * w.a ⟨0, by omega⟩ = 0 := by
          linear_combination (x 2).val * h2 - (x 1).val * h1 -
            w.a ⟨1, by omega⟩ * (hxi 1 - hxi 2)
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hx (by decide)))
      have ha1 : w.a ⟨1, by omega⟩ = 0 := by
        rw [ha0, mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (x 1)⁻¹.ne_zero
      rw [ha0, ha1, mul_zero, mul_zero, add_zero] at h0
      exact one_ne_zero h0

end Cslib.Crypto.PrimeOrderGroupFamily
