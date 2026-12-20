/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Fixed-parameter tractability of vertex cover

A bounded search tree of depth `k` decides whether a graph has a vertex cover of size `k`
[DowneyFellows1999, Section 3.1] [FlumGrohe2006, Section 1.2] [CyganEtAl2015, Section 3.1]: every
edge `{u, v}` between declared vertices must have `u` or `v` in any cover, so branching on the two
endpoints of the first uncovered edge (`Cslib.Complexity.VertexCover.branchStep`) explores at most
`2 ^ k` root-to-leaf paths of length `k`.

A path of length `m` is numbered by `i < 2 ^ m`, whose `j`-th binary digit chooses the endpoint at
step `j` (`Cslib.Complexity.VertexCover.foldBranch`). To keep the path length bounded by the size
of the graph even when the binary target `k` exceeds the number `n` of distinct declared vertices,
the search caps the depth at `min n k` (`Cslib.Complexity.VertexCover.cap`) and checks `k ≤ n`
separately (`Cslib.Complexity.mem_VertexCover_iff_exists_card_le`). Iterating over the
`2 ^ min n k` paths (`Cslib.Complexity.DecidableInExpTime.of_exhaustiveSearch`) runs within time
`2 ^ k` times a polynomial in the length of the encoded instance
(`Cslib.Complexity.VertexCover_decidableInExpTime_one`), so `VertexCover` is fixed-parameter
tractable in the target size `k` (`Cslib.Complexity.VertexCover_mem_FPT`).

## Main definitions

* `Cslib.Complexity.VertexCover.branchStep`, `Cslib.Complexity.VertexCover.foldBranch`: a step and
  a root-to-leaf path of the bounded search tree.
* `Cslib.Complexity.VertexCover.search`: bounded-search-tree decision procedure for `VertexCover`.

## Main results

* `Cslib.Complexity.VertexCover.exists_lt_two_pow_isCover_foldBranch`: if a graph has a vertex
  cover of at most `m` vertices, one of the `2 ^ m` paths of length `m` finds a cover.
* `Cslib.Complexity.VertexCover.search_eq_true_iff`: `VertexCover.search` decides `VertexCover`.
* `Cslib.Complexity.VertexCover_decidableInExpTime_one`: `VertexCover` is decidable within time
  `2 ^ k` times a polynomial in the length of the encoded instance.
* `Cslib.Complexity.VertexCover_mem_FPT`, `Cslib.Complexity.VertexCover_hasKernel`: `VertexCover`
  is fixed-parameter tractable and has a kernel in the target size `k`.

## References

* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace VertexCover

/-! ### Bounded search tree -/

/-- One step in the bounded search tree for vertex cover: if `C` is already a cover, keep `C`;
otherwise pick the first uncovered edge `(u, v)` and add `u` (when `b = false`) or `v` (when
`b = true`) to `C`. -/
def branchStep (G : Graph) (C : List ℕ) (b : Bool) : List ℕ :=
  if isCover G C then C
  else
    let e := (uncoveredEdges G C).headD (0, 0)
    (if b then e.2 else e.1) :: C

/-- Follow the bounded search tree along a list of branching bits `bs`. -/
def foldBranch (G : Graph) (bs : List Bool) : List ℕ :=
  bs.foldl (branchStep G) []

private theorem headD_mem_uncoveredEdges {G : Graph} {C : List ℕ}
    (h : isCover G C = false) :
    (uncoveredEdges G C).headD (0, 0) ∈ uncoveredEdges G C := by
  cases hle : uncoveredEdges G C <;> simp_all [isCover]

/-- Outside a cover, a branching step adds one vertex of `G` to `C`. -/
private theorem exists_branchStep_eq_cons {G : Graph} {C : List ℕ} (b : Bool)
    (h : isCover G C = false) : ∃ w ∈ G.vertices, branchStep G C b = w :: C := by
  obtain ⟨_, he₁, he₂, _, _, _⟩ := mem_uncoveredEdges_iff.mp (headD_mem_uncoveredEdges h)
  exact ⟨if b then ((uncoveredEdges G C).headD (0, 0)).2 else ((uncoveredEdges G C).headD (0, 0)).1,
    by split_ifs <;> assumption, by simp [branchStep, h]⟩

/-- Every vertex added along a search-tree path is declared in `G`, and a path of length `|bs|`
picks at most `|bs|` vertices. -/
private theorem foldBranch_mem_and_length (G : Graph) (bs : List Bool) :
    (∀ v ∈ foldBranch G bs, v ∈ G.vertices) ∧ (foldBranch G bs).length ≤ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [foldBranch]
  | append_singleton bs b ih =>
    simp only [foldBranch, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton] at ih ⊢
    cases h : isCover G (bs.foldl (branchStep G) [])
    · obtain ⟨w, hw, hstep⟩ := exists_branchStep_eq_cons b h
      simpa [hstep] using ⟨⟨hw, ih.1⟩, ih.2⟩
    · simpa [branchStep, h] using ⟨ih.1, Nat.le_succ_of_le ih.2⟩

/-- Along any vertex cover `S`, at each depth `m` some path of length `m` either has already found
a cover or has accumulated `m` distinct vertices of `S`. -/
private theorem exists_foldBranch_subset (G : Graph) {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) (m : ℕ) :
    ∃ bs : List Bool, bs.length = m ∧ (∀ v ∈ foldBranch G bs, v ∈ S) ∧
      (foldBranch G bs).Nodup ∧
      (isCover G (foldBranch G bs) = true ∨ (foldBranch G bs).length = m) := by
  induction m with
  | zero => exact ⟨[], rfl, by simp [foldBranch], by simp [foldBranch], Or.inr rfl⟩
  | succ m ih =>
    obtain ⟨bs, hbs, hsub, hnodup, hcov⟩ := ih
    have hfb (b : Bool) : foldBranch G (bs ++ [b]) = branchStep G (foldBranch G bs) b := by
      simp [foldBranch]
    cases h : isCover G (foldBranch G bs)
    · set e := (uncoveredEdges G (foldBranch G bs)).headD (0, 0)
      obtain ⟨he, he₁, he₂, hne, he₁C, he₂C⟩ :=
        mem_uncoveredEdges_iff.mp (headD_mem_uncoveredEdges h)
      have heS := hS e.1 he₁ e.2 he₂ ⟨hne, Or.inl he⟩
      refine ⟨bs ++ [decide (e.1 ∉ S)], by simp [hbs], ?_⟩
      simp only [hfb, branchStep, h, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.nodup_cons, List.length_cons]
      grind
    · exact ⟨bs ++ [false], by simp [hbs],
        by simpa [hfb, branchStep, h] using ⟨hsub, hnodup⟩⟩

/-- **Completeness of the bounded search tree.** A graph `G` has a vertex cover of at most `m`
declared vertices if and only if some `i < 2 ^ m` leads to a cover along the path of length `m`
given by the binary digits of `i`. -/
theorem exists_lt_two_pow_isCover_foldBranch (G : Graph) (m : ℕ) :
    (∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card ≤ m) ↔
      ∃ i < 2 ^ m, isCover G (foldBranch G ((List.range m).map i.testBit)) = true := by
  constructor
  · rintro ⟨S, _, hS, hm⟩
    obtain ⟨bs, hbs, hsub, hnodup, hcov⟩ := exists_foldBranch_subset G hS m
    have hcov : isCover G (foldBranch G bs) = true := hcov.elim id fun hlen =>
      isCover_eq_true_iff.mpr fun u hu v hv hadj =>
        let hm' {x} := hnodup.mem_of_subset_of_card_le_length hsub (hlen ▸ hm) (x := x)
        (hS u hu v hv hadj).imp hm' hm'
    refine ⟨(BitVec.ofBoolListLE bs).toNat, (BitVec.isLt _).trans_eq (by simp [hbs]), ?_⟩
    rwa [show (List.range m).map (BitVec.ofBoolListLE bs).toNat.testBit = bs from
      List.ext_getElem (by simp [hbs]) fun j _ hj => by
        simp [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj]]
  · rintro ⟨i, _, hcov⟩
    obtain ⟨hmem, hlen⟩ := foldBranch_mem_and_length G ((List.range m).map i.testBit)
    exact ⟨_, fun v hv => hmem v (List.mem_toFinset.mp hv),
      fun u hu v hv hadj => by
        simpa only [List.mem_toFinset] using isCover_eq_true_iff.mp hcov u hu v hv hadj,
      (List.toFinset_card_le _).trans (hlen.trans (by simp))⟩

/-! ### The search procedure -/

/-- The search depth `min |V| k`, where `|V|` is the number of distinct declared vertices of `G`. -/
def cap (x : VertexCoverInstance) : ℕ :=
  min x.graph.distinctVertices.length x.k

theorem cap_eq (x : VertexCoverInstance) : cap x = min x.graph.vertices.toFinset.card x.k := by
  rw [cap, Graph.length_distinctVertices]

theorem cap_le_snd (x : VertexCoverInstance) : cap x ≤ x.k :=
  Nat.min_le_right _ _

/-- **Bounded-search-tree decision procedure for `VertexCover`**: try all `2 ^ cap x` paths of
length `cap x` and check that `k ≤ |V|` (`cap x = k`). -/
def search (x : VertexCoverInstance) : Bool :=
  decide (cap x = x.k) &&
    (List.range (2 ^ cap x)).any fun i =>
      isCover x.graph (foldBranch x.graph ((List.range (cap x)).map i.testBit))

/-- **`VertexCover.search` decides `VertexCover`.** -/
theorem search_eq_true_iff (x : VertexCoverInstance) : search x = true ↔ x ∈ VertexCover := by
  rcases x with ⟨G, k⟩
  rw [search, mem_VertexCover_iff_exists_card_le]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, cap_eq,
    min_eq_right_iff]
  refine and_congr_right fun hk => ?_
  rw [min_eq_right hk, exists_lt_two_pow_isCover_foldBranch]

/-! ### Running time -/

open ComputableInPolyTime in
/-- The capped depth `cap` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_cap :
    ComputableInPolyTime cap encVertexCoverInstance encUnary := by
  unfold cap
  exact binary_min_unary' (by fun_prop) (by fun_prop)

open ComputableInPolyTime in
/-- A single step of the bounded search tree is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_branchStep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × Bool => branchStep p.1.1 p.1.2 p.2)
      (encProd (encProd encGraph (encList encNat)) encBool) (encList encNat) := by
  unfold branchStep
  fun_prop

/-- Each step of the bounded search tree increases the encoded cover by at most
`2 * |encGraph G| + 2` bits. -/
private theorem length_encList_branchStep_le (G : Graph) (C : List ℕ) (b : Bool) :
    (encList encNat (branchStep G C b)).length ≤
      (encList encNat C).length + (2 * (encGraph G).length + 2) := by
  cases h : isCover G C
  · obtain ⟨w, hw, hstep⟩ := exists_branchStep_eq_cons b h
    have _ := length_le_encList_of_mem encNat hw
    rw [hstep]
    enc_len [encGraph_apply]
  · simp only [branchStep, h, ↓reduceIte]
    omega

/-- Candidate path tuples `(x, cap x, i)`, with `cap x` in unary. -/
private abbrev Cand : Type := (VertexCoverInstance × ℕ) × ℕ

private abbrev encCand : Cand ↪ List Bool :=
  encProd (encProd encVertexCoverInstance encUnary) encNat

open ComputableInPolyTime in
/-- Checking whether candidate path `i` yields a valid vertex cover of size `k ≤ |V|` is
polynomial-time. -/
private theorem computableInPolyTime_checkCand :
    ComputableInPolyTime
      (fun s : Cand =>
        decide (s.1.2 = s.1.1.k) &&
          isCover s.1.1.graph (foldBranch s.1.1.graph ((List.range s.1.2).map s.2.testBit)))
      encCand encBool := by
  have hbits : ComputableInPolyTime (fun s : Cand => (List.range s.1.2).map s.2.testBit)
      encCand (encList encBool) :=
    (by polytime : ComputableInPolyTime
      (fun s : Cand => (List.range s.1.2).map fun j => (encNat s.2).getD j false)
      encCand (encList encBool)).of_enc_eq fun s =>
      congrArg _ (List.map_congr_left fun j _ => Nat.testBit_eq_inth s.2 j)
  have _ : ComputableInPolyTime
      (fun s : Cand => foldBranch s.1.1.graph ((List.range s.1.2).map s.2.testBit))
      encCand (encList encNat) :=
    foldlWith_of_bounded_growth (by polytime) hbits (const [])
      computableInPolyTime_branchStep (by growth_poly)
      fun s C b _ => length_encList_branchStep_le s.1.1.graph C b
  have _ : ComputableInPolyTime (fun s : Cand => s.1.2) encCand encNat := by polytime
  polytime

end VertexCover

/-- **`VertexCover` by bounded search tree**: `VertexCover` is decidable within time `2 ^ k` times
a polynomial in the length of the encoded instance, for target cover size `k`. -/
theorem VertexCover_decidableInExpTime_one :
    DecidableInExpTime VertexCover encVertexCoverInstance (·.k) 1 := by
  let P : Set VertexCover.Cand := {s |
    (decide (s.1.2 = s.1.1.k) &&
      VertexCover.isCover s.1.1.graph
        (VertexCover.foldBranch s.1.1.graph ((List.range s.1.2).map s.2.testBit))) = true}
  have hB : DecidableInExpTime P VertexCover.encCand (fun _ => 0) 0 :=
    .of_computableInPolyTime VertexCover.computableInPolyTime_checkCand fun _ => Iff.rfl
  have hf : ComputableInPolyTime
      (fun q : VertexCoverInstance × ℕ => ((q.1, VertexCover.cap q.1), q.2))
      (encProd encVertexCoverInstance encNat) VertexCover.encCand := by fun_prop
  have hfA (x : VertexCoverInstance) :
      x ∈ VertexCover ↔ ∃ i < 2 ^ VertexCover.cap x, ((x, VertexCover.cap x), i) ∈ P := by
    simp only [← VertexCover.search_eq_true_iff, VertexCover.search, P, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.mem_range, Set.mem_ofPred_eq]
    grind
  simpa using hB.of_exhaustiveSearch hf VertexCover.computableInPolyTime_cap hfA
    (c := 0) (fun _ _ => Nat.zero_le _) (M := 1) (K := 0)
    (fun x => by simpa using VertexCover.cap_le_snd x) le_rfl

/-- **`VertexCover` is fixed-parameter tractable** in the target cover size `k`. -/
theorem VertexCover_mem_FPT : VertexCover ∈ FPT encVertexCoverInstance (·.k) :=
  VertexCover_decidableInExpTime_one.mem_FPT

/-- **`VertexCover` has a kernel** in the target cover size `k`. -/
theorem VertexCover_hasKernel : HasKernel encVertexCoverInstance (·.k) VertexCover :=
  hasKernel_of_mem_FPT VertexCover_mem_FPT

end Cslib.Complexity
