/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.SplayTree.Deque.Greedy
import CslibFrontier.DataStructure.SplayTree.Deque.SplayTheorem
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear
import CslibFrontier.DataStructure.SplayTree.Geometry.Traversal
import CslibFrontier.DataStructure.SplayTree.PatternLinear
import CslibFrontier.DataStructure.SplayTree.Split.Greedy
import CslibFrontier.DataStructure.SplayTree.Split.Splay
import CslibFrontier.DataStructure.SplayTree.WordRAMPatternLinear

/-!
# Collected results: linear visibility, Geometric Greedy, and splay BST bounds

Registers the headline theorems from [Zhou2026DynamicallySuboptimal]
(`DynamicallySuboptimal/Abstract.lean` at commit `cec89367d5137bf8334b522171bdb377db2ac8cf`)
covering pattern-avoiding weakly visible grids, Geometric Greedy binary search trees, and
bottom-up splay trees on pattern-avoiding sequences, BST preorder traversals, chronological
splits, and full-deque operation sequences.
-/

open Cslib.DataStructure.SplayTree
open Cslib.DataStructure.SplayTree.Geometry

register_result "weakly-visible-grid-linear" where
  title := "Linear size bound for pattern-avoiding weakly visible BST grids"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.weaklyVisible_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 359–364 \
        (definitions lines 24–66, 160–230)" }
  ]
  theorems := [
    weaklyVisible_linear
  ]
  review := .agentReviewed
  reviewNote := "Non-author review reviewer-codex-edemaine-12276-8e1c898a independently \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 160–230, results lines 357–383 and 406–411) against the statement at \
    8e1c898a8b and confirmed the source mapping passes (the source's multiplicative premise \
    implies the additive premise). \
    https://github.com/cslib-community/cslib-frontier/pull/12276#pullrequestreview-6233271954"
  scope := "For every s, b : ℕ, there exists C : ℕ (depending only on s and b, before π, n, \
    X, G) such that every finite weakly visible history G over an access list X : List (Fin n) \
    of length n avoiding a fixed permutation π : Equiv.Perm (Fin s) on initialGrid X with \
    G.card ≤ b * (X.length + (strictlyVisible X G).card) satisfies G.card ≤ C * n. The source \
    theorem assumes G.card ≤ b * (strictlyVisible X G).card, which implies this additive \
    premise. Grid rows are 1-indexed list positions, strict previous records require a \
    positive prior row and exclude the access key, and initialGrid preserves pattern \
    orientation."

register_result "greedy-bst-pattern-avoiding-linear" where
  title := "Linear cost of Geometric Greedy BST on pattern-avoiding access sequences"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.greedy_patternAvoiding_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 375–383 \
        (definitions lines 24–66, 160–230)" }
  ]
  theorems := [
    exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation
  ]
  review := .agentReviewed
  reviewNote := "Non-author review reviewer-codex-edemaine-12276-8e1c898a independently \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 160–230, results lines 357–383 and 406–411) against the statement at \
    8e1c898a8b and confirmed the source mapping passes (generalizing permutations and \
    empty/BST initial states to length-n lists with repeated keys and arbitrary represented \
    histories below row 1). \
    https://github.com/cslib-community/cslib-frontier/pull/12276#pullrequestreview-6233271954"
  scope := "For every s : ℕ, there exists C : ℕ (before π, n, initial, heights, X) such that \
    for every π : Equiv.Perm (Fin s), initial history represented by heights below row 1, and \
    access list X : List (Fin n) of length n avoiding π on initialGrid X, \
    positiveRowCostFrom heights X ≤ C * X.length. The source states a conjunction over empty \
    initial histories and full ordered initial BSTs on permutations X; this strictly more \
    general theorem also admits repeated keys and every represented pre-row-1 history, \
    matching per-row touched columns (including the compulsory access) via the checked \
    frontier representation and empty-rectangle bridge."

register_result "greedy-bst-preorder-traversal-linear" where
  title := "Linear cost of Geometric Greedy BST on binary search tree preorder traversals"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.greedy_traversal_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 406–411 \
        (definitions lines 24–66, 160–230)" }
  ]
  theorems := [
    exists_greedy_traversal_linear
  ]
  review := .agentReviewed
  reviewNote := "Non-author review reviewer-codex-edemaine-12276-8e1c898a independently \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 160–230, results lines 357–383 and 406–411) against the statement at \
    8e1c898a8b and confirmed the source mapping passes (also dropping the source's full-BST \
    restriction on the starting tree t). \
    https://github.com/cslib-community/cslib-frontier/pull/12276#pullrequestreview-6233271954"
  scope := "There exists a uniform constant C : ℕ such that for all n : ℕ, every starting \
    tree t : BinaryTree (Fin n), and every full Ordered target tree u : BinaryTree (Fin n) \
    (elements u = Finset.univ), positiveRowCostFrom (initialHeights t) (preorder u) ≤ C * n. \
    Preorder, the depth stack, and positive-row cost match the source; the proof generalizes \
    the source by admitting arbitrary starting trees t under the same depth-frontier \
    construction, and subsumes the source's path-traversal corollary \
    (Abstract.greedy_path_linear)."

register_result "splay-bst-pattern-avoiding-linear" where
  title := "Linear cost of bottom-up splay trees on pattern-avoiding access sequences"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.splay_patternAvoiding_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 368–373 \
        (definitions lines 24–124)" }
  ]
  theorems := [
    exists_splaySeqRotations_le_of_avoidsPattern,
    exists_splayStrategy_linear_of_avoidsPattern
  ]
  corollaries := [WordRAM.splayAccessSeq_patternAvoiding_linear]
  review := .agentReviewed
  reviewNote := "Non-author automated review posted on PR #12383 \
    (https://github.com/cslib-community/cslib-frontier/pull/12383#issuecomment-7507049716) \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 68–124, results lines 368–373) against the headline statements at 7014d0ec2a \
    (preserved verbatim)."
  scope := "For every s : ℕ, there exists C : ℕ (depending only on s, before π, α, t, xs) such \
    that for every permutation π : Equiv.Perm (Fin s), [LinearOrder α], Ordered tree t : \
    BinaryTree α, and access sequence xs : List α of length (elements t).card storing keys of t \
    and satisfying AvoidsListPattern π xs, splaySeqRotations xs t + xs.length, \
    splaySeqRotations xs t, and splaySeqCost xs t are at most C * xs.length, and \
    BSTModel.splayStrategy touchedCost and stepCost are at most C * xs.length (with \
    WordRAM.splayAccessSeq_patternAvoiding_linear giving the compiled 399 * C * xs.length bound \
    on WordRAM.splayAccessProgram). Generalizes the source from Fin n permutations to \
    arbitrary [LinearOrder α] and length-(elements t).card lists allowing repeated keys."

register_result "splay-bst-preorder-traversal-linear" where
  title := "Linear cost of bottom-up splay trees on binary search tree preorder traversals"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.splay_traversal_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 392–397 \
        (definitions lines 24–124)" }
  ]
  theorems := [
    exists_splay_traversal_linear
  ]
  corollaries := [WordRAM.splayAccessSeq_traversal_linear]
  review := .agentReviewed
  reviewNote := "Non-author automated review posted on PR #12383 \
    (https://github.com/cslib-community/cslib-frontier/pull/12383#issuecomment-7507049716) \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 68–124, results lines 392–397 and 399–404) against the headline statements at \
    7014d0ec2a (preserved verbatim)."
  scope := "There exists a uniform constant C : ℕ such that for every [LinearOrder α] and any \
    two Ordered trees t u : BinaryTree α with elements t = elements u, serving \
    SearchTree.preorder u from t satisfies splaySeqRotations + length, splaySeqRotations, \
    splaySeqCost, and BSTModel.splayStrategy touchedCost and stepCost ≤ C * (elements t).card \
    (with WordRAM.splayAccessSeq_traversal_linear giving the compiled \
    399 * C * (SearchTree.elements (keys tree)).card bound on WordRAM.splayAccessProgram). \
    Generalizes the source from Fin n to arbitrary [LinearOrder α] and subsumes the source's \
    path-traversal corollary (Abstract.splay_path_linear)."

open Cslib.DataStructure.SplayTree.Split in
register_result "splay-bst-split-linear" where
  title := "Linear split cost and rotation bounds for bottom-up splay trees"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.splay_split_linear, Abstract.splay_split_rotations",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 422–434 \
        (definitions lines 24–158)" }
  ]
  theorems := [
    exists_splay_splitCost_linear,
    exists_splay_splitRotations_linear,
    splitCost_eq_splitRotations_add_length
  ]
  review := .agentReviewed
  reviewNote := "Non-author automated review posted on PR #12435 \
    (https://github.com/cslib-community/cslib-frontier/pull/12435#issuecomment-7509684873) \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–158, results lines 422–434) against the headline statements at b198e2b87f (merged \
    verbatim as 91d99e58ed)."
  scope := "There exists a uniform constant C : ℕ such that for every [LinearOrder α], every \
    Ordered tree t : BinaryTree α, and every chronological pivot sequence xs : List α of keys \
    in t, splitCost xs t ≤ C * (elements t).card and splitRotations xs t ≤ C * (elements t).card \
    (allowing repeated pivots as zero-cost no-ops without List.Nodup), and when xs.Nodup holds, \
    splitCost xs t = splitRotations xs t + xs.length. Destructive splitDelete removes the splayed \
    pivot rather than retaining it as in SplayTree.split; generalizes the source from Fin n and \
    duplicate-free pivot lists to arbitrary [LinearOrder α] and arbitrary pivot lists."

open Cslib.DataStructure.SplayTree.Split in
register_result "greedy-bst-split-linear" where
  title := "Linear split cost for Geometric Greedy BST"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.greedy_split_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 436–440 \
        (definitions lines 24–66, 160–202)" }
  ]
  theorems := [
    exists_greedy_split_linear,
    exists_greedy_split_from_heights_linear
  ]
  review := .agentReviewed
  reviewNote := "Non-author automated review posted on PR #12435 \
    (https://github.com/cslib-community/cslib-frontier/pull/12435#issuecomment-7509684873) \
    checked Abstract.lean at cec89367d5137bf8334b522171bdb377db2ac8cf (definitions lines \
    24–66 and 160–202, results lines 436–440) against the headline statements at b198e2b87f \
    (merged verbatim as 91d99e58ed)."
  scope := "There exists a uniform constant C : ℕ such that for all n : ℕ, any initial tree \
    t : BinaryTree (Fin n) (with no Ordered or key-coverage assumption), and any pivot list \
    xs : List (Fin n), greedySplitCost (initialHeights t) xs ≤ C * n, and more generally \
    greedySplitCost h xs ≤ C * n for any FreshAt h 1 height frontier h (allowing repeated pivots \
    as zero-cost no-ops without List.Nodup). Generalizes the source's full-BST and \
    duplicate-free-pivot assumptions."

open Cslib.DataStructure.SplayTree.Deque in
register_result "splay-bst-deque-linear" where
  title := "Linear full-deque cost and rotation bounds for bottom-up splay trees"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.splay_deque_linear, Abstract.splay_deque_rotations_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 444–452 \
        (definitions lines 24–66, 232–305)" }
  ]
  theorems := [
    exists_splay_dequeCost_linear,
    exists_splay_dequeRotations_linear,
    exists_keyed_splay_dequeCost_linear,
    exists_keyed_splay_dequeRotations_linear
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against Zhou2026DynamicallySuboptimal orbitingflea/dynamically-suboptimal \
    DynamicallySuboptimal/Abstract.lean at commit cec89367d5137bf8334b522171bdb377db2ac8cf \
    (461 lines, SHA-256 ea818d69; lines 24–66, 232–305, 444–452). Verified dequeStep, Legal, \
    KeyedOp, and all 4 splay deque theorems."
  scope := "There exists a uniform constant C : ℕ such that for any initial tree shape \
    t : BinaryTree Unit and any legal sequence ops : List DequeOp (Legal t.numNodes ops), \
    dequeCost t ops ≤ C * (t.numNodes + ops.length) and dequeRotations t ops ≤ C * \
    (t.numNodes + ops.length), with keyed versions keyedDequeCost t ops and \
    keyedDequeRotations t ops ≤ C * (t.numNodes + ops.length) for any t : BinaryTree α and \
    ops : List (KeyedOp α) satisfying Legal t.numNodes (ops.map KeyedOp.op). Execution \
    (dequeStep returning SplayTree.SplayResult) is defined directly via SplayTree.splayMin and \
    SplayTree.splayMax; extends the source's shape-only bounds to arbitrary keyed trees (pushes \
    insert KeyedOp.key, pops ignore KeyedOp.key and pop the tree's minimum or maximum node, and \
    the shape legality domain is weaker than KeyedOp.Allowed)."

open Cslib.DataStructure.SplayTree.Deque.Greedy in
register_result "greedy-bst-deque-linear" where
  title := "Linear full-deque cost for Geometric Greedy BST"
  topic := "data structures"
  sources := [
    { paper := Zhou2026DynamicallySuboptimal,
      theorem := "Abstract.greedy_deque_linear",
      locator := "DynamicallySuboptimal/Abstract.lean, commit \
        cec89367d5137bf8334b522171bdb377db2ac8cf, lines 454–459 \
        (definitions lines 24–66, 160–203, 261–352)" }
  ]
  theorems := [
    exists_greedy_dequeCost_linear,
    exists_greedy_dequeCost_fromTree_linear
  ]
  review := .recorded
  reviewNote := "Prior checks by reviewer-t1-1c-shard1 (2026-12-11, 6234d7e3c21) and \
    rev-ext-15725-d2f246 (2026-12-12, 9c2c36dc0c) covered the earlier Greedy.row definition \
    (Deque/Greedy.lean) against Zhou2026DynamicallySuboptimal DynamicallySuboptimal/Abstract.lean \
    at commit cec89367d5137bf8334b522171bdb377db2ac8cf (lines 160–190, 261–351, 454–459). \
    Outside-authoring-fleet source delta check by reviewer-codex-edemaine-17868 (2026-12-17, \
    53a8fe3f274e, not human review) compared the live-key eager-deletion Greedy.row delta against \
    Abstract.lean lines 160–190, 261–351, and 454–459; this follow-up applies its two requested \
    scope wording fixes (RectangleEmpty and cost comparison)."
  scope := "There exists a uniform constant C : ℕ such that for all n : ℕ, any initial key \
    set s : Finset (Fin n), any starting tree t : BinaryTree (Fin s.card), and any \
    Physical.Legal s ops : List (KeyedOp (Fin n)), Greedy.dequeCost s (treeHistory s t) ops ≤ \
    C * (s.card + ops.length), and more generally Greedy.dequeCost s H ops ≤ \
    C * (s.card + ops.length) for any nonpositive initial history H : History n. The latter \
    covers the larger abstract nonpositive-history row process where s governs Physical.Legal \
    and Physical.Survives separately from H (even H = ∅ on both one-step extreme pops, which \
    no single fixed BST realizes), whereas treeHistory recovers the literal initial-BST model \
    when SearchTree.Ordered t and SearchTree.elements t = Finset.univ (for non-full or non-BST \
    t, Geometry.initialStack fills every rank column from the common floor through its negated \
    zero-based SearchTree.depth, including unsuccessful searches; depth 0 for .nil). Deviation \
    from Abstract.dequeGreedyRow at commit cec89367 (lines 332–337, which required \
    RemainsPresent s ops a d i on the accessed key a and checked RectangleEmpty against the \
    unfiltered history G containing dead points from already-popped keys): Greedy.row omits the \
    survival guard on a and evaluates historyRectangleEmpty strictly on liveHistory s ops i G \
    (equivalently eager-deletion height-frontier touchSet on live columns, preserving \
    ArborallySatisfied on live histories and ensuring every legal push into a nonempty covered \
    state touches at least one existing live key). The resulting Greedy.dequeCost values can \
    differ from Abstract.greedy_deque_linear at commit cec89367."
