/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Widths
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# CostedIR monadic programs: probabilistic and oracle computations with cost and query soundness

Extends the pure expression core of `CslibFrontier/Computability/CostedIR/Core.lean` with monadic
probabilistic programs with external oracle access (`Comp`) evaluated into `Cslib.OracleComp` and
`Cslib.ProbComp`, together with their semantic soundness theorems.

**Scope note (declared annotations vs. machine running time):** `Comp.cost` and `Comp.costAt` are
declared syntactic annotations computed from the program AST; compilation to randomized and
oracle-extended `Cslib.WordRAM` machines is tracked in #2205. This module proves no machine
running-time bound. By contrast, `Comp.isCostBounded_eval` grounds `Comp.queriesAt` (and hence
`Comp.queries`) in the library's semantic query budget `Cslib.OracleComp.IsCostBounded`, and
`Comp.fits_eval_at` bounds the `Ty.Fits` size of every possible output in `(c.eval OI II ρ).support`
by `W + c.costAt OI ρ` under size-honest interpretations when `c.HasStaticBodies`.

## Main definitions

- `SampSig`, `SampSig.empty`, `SampSig.sum`: syntactic signatures of coin-only samplers, the empty
  signature, and disjoint sums.
- `IfaceSig`, `IfaceSig.coinOnly`: syntactic signatures of external oracle interfaces and the
  coin-only interface.
- `Comp`: monadic programs over `(O : OpSig B)` and `(I : IfaceSig B)`.
- `Comp.cost`, `Comp.queries`: static cost and weighted query annotations.
- `Comp.IsStatic`, `Comp.HasStaticBodies`: static-cost conditions for bounding the dynamic
  cost annotation and the result width.
- `SampInterp`, `SampInterp.sum`, `IfaceInterp`, `IfaceInterp.ofCoinForwarder`,
  `IfaceInterp.coinOnly`: semantic interpretations of samplers and oracle interfaces into
  `Cslib.ProbComp` and `Cslib.OracleComp`.
- `consumeFirstML`, `Comp.eval`: early-stopping monadic mark-first scan and program evaluation.
- `Comp.pureEval?`, `Comp.costAt`, `Comp.queriesAt`: effect-free prefix evaluation and
  input-specialized cost and query annotations.
- `SampInterp.SizeHonest`, `IfaceInterp.SizeHonest`: size-honesty obligations on sampler and
  oracle-interface interpretations.

## Main results

- `Comp.costAt_le_cost`: input-specialized program cost never exceeds `Comp.cost` on
  `Comp.IsStatic` programs.
- `Comp.queriesAt_le_queries`: input-specialized query weight never exceeds `Comp.queries`.
- `Comp.queries_zero_of_zero`: zero oracle and sampler weights yield `Comp.queries = 0`.
- `Comp.pureEval?_sound`: whenever `Comp.pureEval?` returns `some x`, `Comp.eval` equals `pure x`.
- `Comp.isCostBounded_eval`: semantic query-budget soundness via `Cslib.OracleComp.IsCostBounded`.
- `Comp.exists_eval_eq_pure_coinOnly_empty`: programs over `IfaceSig.coinOnly (SampSig.empty B)`
  are deterministic (`∃ v, c.eval OI II ρ = pure v`), even when they contain bounded loops.
- `SampInterp.sum_sizeHonest`: disjoint unions of size-honest sampler interpretations are
  size-honest.
- `Comp.fits_eval_at`: every possible result of `Comp.eval` fits at `W + c.costAt OI ρ` for
  `Comp.HasStaticBodies` under size-honest interpretations.
- `mem_support_consumeFirstML`: support characterization for `consumeFirstML`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Sampler and Oracle Interface Signatures -/

/-- Purely syntactic signature of coin-only samplers over `B`. -/
structure SampSig (B : Type) where
  /-- Index type of sampler tags. -/
  Samp : Type
  /-- Input domain type of each sampler. -/
  sDom : Samp → Ty B
  /-- Output type of each sampler. -/
  sTy : Samp → Ty B
  /-- Declared syntactic cost annotation of each sampler. -/
  sCost : Samp → ℕ
  /-- Declared bit-width growth of each sampler (`≤ sCost`, defaulting to `sCost`). Used by
  `SampInterp.SizeHonest` and per-sampler Word-RAM width guards; `Comp.fits_eval_at` still bounds
  whole-program output width by `W + c.costAt` pending a dedicated `Comp.widthAt` (tracked under
  #2205). -/
  sWidthDelta : Samp → ℕ := sCost
  /-- Width growth never exceeds declared syntactic sampler cost. -/
  sWidthDelta_le_sCost : ∀ s, sWidthDelta s ≤ sCost s := by intro _; omega

/-- Empty sampler signature. -/
@[expose] def SampSig.empty (B : Type) : SampSig B where
  Samp := Empty
  sDom := Empty.elim
  sTy := Empty.elim
  sCost := Empty.elim

/-- Disjoint union of two sampler signatures over `B`. -/
@[expose] def SampSig.sum {B : Type} (X₁ X₂ : SampSig B) : SampSig B where
  Samp := X₁.Samp ⊕ X₂.Samp
  sDom := Sum.elim X₁.sDom X₂.sDom
  sTy := Sum.elim X₁.sTy X₂.sTy
  sCost := Sum.elim X₁.sCost X₂.sCost
  sWidthDelta := Sum.elim X₁.sWidthDelta X₂.sWidthDelta
  sWidthDelta_le_sCost
    | .inl s => X₁.sWidthDelta_le_sCost s
    | .inr s => X₂.sWidthDelta_le_sCost s

/-- Purely syntactic signature of an external oracle interface over `B`. -/
structure IfaceSig (B : Type) where
  /-- Index type of external oracle query tags. -/
  Tag : Type
  /-- Query domain type for each oracle tag. -/
  dom : Tag → Ty B
  /-- Response codomain type for each oracle tag. -/
  cod : Tag → Ty B
  /-- Declared cost annotation for invoking each oracle tag. -/
  qCost : Tag → ℕ
  /-- Declared bit-width growth of each oracle query (`≤ qCost`, defaulting to `qCost`). Used by
  `IfaceInterp.SizeHonest` and per-query Word-RAM width guards; `Comp.fits_eval_at` still bounds
  whole-program output width by `W + c.costAt` pending a dedicated `Comp.widthAt` (tracked under
  #2205). -/
  qWidthDelta : Tag → ℕ := qCost
  /-- Width growth never exceeds declared syntactic query cost. -/
  qWidthDelta_le_qCost : ∀ g, qWidthDelta g ≤ qCost g := by intro _; omega
  /-- Coin-only internal samplers available under this interface. -/
  smp : SampSig B

/-- Coin-only interface signature (`Tag = Empty`) with samplers `X`. -/
@[expose] def IfaceSig.coinOnly {B : Type} (X : SampSig B) : IfaceSig B where
  Tag := Empty
  dom := Empty.elim
  cod := Empty.elim
  qCost := Empty.elim
  smp := X

/-! ## 2. Monadic Programs (`Comp`) and Static Annotations -/

/-- Monadic programs over syntactic `(O : OpSig B)` and `(I : IfaceSig B)`. -/
inductive Comp {B : Type} (O : OpSig B) (I : IfaceSig B) : List (Ty B) → Ty B → Type where
  /-- Pure return. -/
  | ret {Γ t} : Expr O Γ t → Comp O I Γ t
  /-- Monadic sequencing. -/
  | bind {Γ t u} : Comp O I Γ t → Comp O I (t :: Γ) u → Comp O I Γ u
  /-- Monadic conditional. -/
  | ite {Γ t} : Expr O Γ .bool → Comp O I Γ t → Comp O I Γ t → Comp O I Γ t
  /-- Monadic `Option` match. -/
  | caseOpt {Γ t u} : Expr O Γ (.opt t) → Comp O I Γ u → Comp O I (t :: Γ) u → Comp O I Γ u
  /-- Monadic `Sum` match. -/
  | caseSum {Γ t u v} : Expr O Γ (.sum t u) → Comp O I (t :: Γ) v → Comp O I (u :: Γ) v →
      Comp O I Γ v
  /-- Internal coin-only sampler invocation. -/
  | sample {Γ} (s : I.smp.Samp) : Expr O Γ (I.smp.sDom s) → Comp O I Γ (I.smp.sTy s)
  /-- External oracle query. -/
  | query {Γ} (g : I.Tag) : Expr O Γ (I.dom g) → Comp O I Γ (I.cod g)
  /-- Bounded `n`-step monadic iteration. -/
  | iter {Γ t} (n : ℕ) : Expr O Γ t → Comp O I (t :: Γ) t → Comp O I Γ t
  /-- Bounded monadic `find?` over the first `K` elements. -/
  | findM {Γ t} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) .bool → Comp O I Γ (.opt t)
  /-- Bounded monadic `any` over the first `K` elements. -/
  | anyM {Γ t} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) .bool → Comp O I Γ .bool
  /-- Bounded monadic `map` over the first `K` elements. -/
  | mapM {Γ t u} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) u → Comp O I Γ (.list u)
  /-- Bounded monadic scan marking the first matching element. -/
  | consumeFirstM {Γ t} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) .bool →
      Expr O (t :: Γ) t → Comp O I Γ (.prod .bool (.list t))
  /-- Bounded monadic left fold over the first `K` elements. -/
  | foldM {Γ t u} (K : ℕ) : Expr O Γ (.list t) → Expr O Γ u → Comp O I (t :: u :: Γ) u →
      Comp O I Γ u

/-- A program is static when every embedded expression satisfies `Expr.IsStatic`.
On these programs, `Comp.costAt OI ρ ≤ c.cost` in every environment
(`Comp.costAt_le_cost`). -/
@[expose] def Comp.IsStatic {B : Type} {O : OpSig B} {I : IfaceSig B} :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => e.IsStatic
  | _, _, .bind c k => c.IsStatic ∧ k.IsStatic
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      b.IsStatic ∧ c.IsStatic ∧ d.IsStatic
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      e.IsStatic ∧ body.IsStatic
  | _, _, .consumeFirstM _ l p mk => l.IsStatic ∧ p.IsStatic ∧ mk.IsStatic
  | _, _, .foldM _ l z f => l.IsStatic ∧ z.IsStatic ∧ f.IsStatic

/-- The static-cost condition for `Comp.fits_eval_at`. Bind continuations and the bodies of
`iter`, `mapM`, and `foldM` must satisfy `Comp.IsStatic`. The mark expression of `consumeFirstM`
must satisfy `Expr.IsStatic`. The predicates of `findM`, `anyM`, and `consumeFirstM` may be
arbitrary because they only select a list entry or produce a Boolean. -/
@[expose] def Comp.HasStaticBodies {B : Type} {O : OpSig B} {I : IfaceSig B} :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _ => True
  | _, _, .bind c k => c.HasStaticBodies ∧ k.IsStatic
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      c.HasStaticBodies ∧ d.HasStaticBodies
  | _, _, .iter _ _ body | _, _, .mapM _ _ body | _, _, .foldM _ _ _ body => body.IsStatic
  | _, _, .consumeFirstM _ _ _ mk => mk.IsStatic

/-- Declared static cost annotation of a program. It bounds `Comp.costAt` on `Comp.IsStatic`
programs. A `sample` or `query` node adds `sCost` or `qCost` to the cost of its argument
expression. The expression contributes at least one even if the sampler or query charge is
zero. -/
@[expose] def Comp.cost {B : Type} {O : OpSig B} {I : IfaceSig B} :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → ℕ
  | _, _, .ret e => e.cost + 1
  | _, _, .bind c k => c.cost + k.cost + 1
  | _, _, .ite b c d => b.cost + max c.cost d.cost + 1
  | _, _, .caseOpt e n s => e.cost + max n.cost s.cost + 1
  | _, _, .caseSum e l r => e.cost + max l.cost r.cost + 1
  | _, _, .sample s e => e.cost + I.smp.sCost s
  | _, _, .query g e => e.cost + I.qCost g
  | _, _, .iter n e body => e.cost + n * (body.cost + 1) + 1
  | _, _, .findM K l p => l.cost + K * (p.cost + 1) + 1
  | _, _, .anyM K l p => l.cost + K * (p.cost + 1) + 1
  | _, _, .mapM K l f => l.cost + K * (f.cost + 1) + 1
  | _, _, .consumeFirstM K l p mk => l.cost + K * (p.cost + mk.cost + 1) + 1
  | _, _, .foldM K l z f => l.cost + z.cost + K * (f.cost + 1) + 1

/-- Declared static query annotation of a program: the largest total of the syntactic weights
`w g` of the query nodes and `ws s` of the sampler nodes along a path, with loop bodies counted
once per iteration. -/
@[expose] def Comp.queries {B : Type} {O : OpSig B} {I : IfaceSig B}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → ℕ
  | _, _, .ret _ => 0
  | _, _, .bind c k => c.queries w ws + k.queries w ws
  | _, _, .ite _ c d => max (c.queries w ws) (d.queries w ws)
  | _, _, .caseOpt _ n s => max (n.queries w ws) (s.queries w ws)
  | _, _, .caseSum _ l r => max (l.queries w ws) (r.queries w ws)
  | _, _, .sample s _ => ws s
  | _, _, .query g _ => w g
  | _, _, .iter n _ body => n * body.queries w ws
  | _, _, .findM K _ p => K * p.queries w ws
  | _, _, .anyM K _ p => K * p.queries w ws
  | _, _, .mapM K _ f => K * f.queries w ws
  | _, _, .consumeFirstM K _ p _ => K * p.queries w ws
  | _, _, .foldM K _ _ f => K * f.queries w ws

/-! ## 3. Semantic Interpretations and Evaluation -/

/-- Semantic interpretation of coin-only samplers `X : SampSig B`. -/
structure SampInterp {B : Type} (S : SortInterp B) (X : SampSig B) where
  /-- Probabilistic `ProbComp` sampler for each sampler tag. -/
  samp : (s : X.Samp) → (X.sDom s).denote S → ProbComp ((X.sTy s).denote S)

/-- Disjoint union of two sampler interpretations. -/
@[expose] def SampInterp.sum {B : Type} {S : SortInterp B} {X₁ X₂ : SampSig B}
    (SI₁ : SampInterp S X₁) (SI₂ : SampInterp S X₂) : SampInterp S (X₁.sum X₂) where
  samp
    | .inl s, a => SI₁.samp s a
    | .inr s, a => SI₂.samp s a

/-- Semantic interpretation of `I : IfaceSig B` into target `OracleComp T`. -/
structure IfaceInterp {B : Type} (S : SortInterp B) (I : IfaceSig B)
    {ι : Type} (T : OracleSpec ι) where
  /-- Forwarder mapping a uniform coin draw `Fin (n + 1)` into the target `OracleComp T`. -/
  fwdU : (n : ℕ) → OracleComp T (Fin (n + 1))
  /-- Encodes a syntactic oracle tag and argument into a target query in `ι`. -/
  enc : (g : I.Tag) → (I.dom g).denote S → ι
  /-- Decodes the target oracle response `T (enc g x)` into `(I.cod g).denote S`. -/
  dec : (g : I.Tag) → (x : (I.dom g).denote S) → T (enc g x) → (I.cod g).denote S
  /-- Semantic interpretation of internal coin-only samplers `I.smp`. -/
  smp : SampInterp S I.smp

/-- Lifts a coin-only sampler interpretation `SI` into any target `OracleSpec T` via a uniform
coin forwarder `fwdU`. -/
@[expose, reducible] def IfaceInterp.ofCoinForwarder {B : Type} {S : SortInterp B} {X : SampSig B}
    {ι : Type} {T : OracleSpec ι}
    (fwdU : (n : ℕ) → OracleComp T (Fin (n + 1))) (SI : SampInterp S X) :
    IfaceInterp S (IfaceSig.coinOnly X) T where
  fwdU := fwdU
  enc g := g.elim
  dec g := g.elim
  smp := SI

/-- Coin-only target interpretation on `unifSpec` (`ProbComp`). -/
@[expose] def IfaceInterp.coinOnly {B : Type} {S : SortInterp B} {X : SampSig B}
    (SI : SampInterp S X) : IfaceInterp S (IfaceSig.coinOnly X) unifSpec :=
  IfaceInterp.ofCoinForwarder ProbComp.unifFin SI

/-- Monadic scan that applies `mark` to the first element satisfying `p`. It returns whether an
element matched, together with the list in which only that first match is marked, and it runs no
effect of `p` after the first match. -/
@[expose] def consumeFirstML {m : Type → Type} [Monad m] {α : Type} (p : α → m Bool)
    (mark : α → α) : List α → m (Bool × List α)
  | [] => pure (false, [])
  | x :: xs => do
    if ← p x then pure (true, mark x :: xs)
    else do let r ← consumeFirstML p mark xs; pure (r.1, x :: r.2)

/-- Any output in the support of `consumeFirstML p mark xs` preserves list length and contains
only elements of `xs` or `mark x` for some `x ∈ xs`. -/
theorem mem_support_consumeFirstML {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {p : α → OracleComp spec Bool} {mark : α → α} {xs : List α} {r : Bool × List α}
    (h : r ∈ (consumeFirstML p mark xs).support) :
    r.2.length = xs.length ∧ ∀ y ∈ r.2, y ∈ xs ∨ ∃ x ∈ xs, y = mark x := by
  induction xs generalizing r with
  | nil =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact ⟨rfl, fun _ hy => nomatch hy⟩
  | cons x xs ih =>
    rw [consumeFirstML, OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨b, -, hb⟩ := h
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb
    · rw [OracleComp.mem_supportWith_bind_iff] at hb
      obtain ⟨r', hr', hr⟩ := hb
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hr
      obtain ⟨hlen, hmem⟩ := ih hr'
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inl List.mem_cons_self
      · rcases hmem y hy with h1 | ⟨a, ha, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem x h1)
        · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, rfl⟩
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hb
      refine ⟨rfl, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem x hy)

/-- Evaluates a program `c : Comp O I Γ t` into `OracleComp T (t.denote S)`. A sampler node runs
its `ProbComp` sampler with every coin draw forwarded through `II.fwdU`; the loop nodes are the
library operations `OracleComp.iterate`, `List.findM?`, `List.anyM`, `List.mapM` and
`List.foldlM` on the list clamped to its bound, and `consumeFirstML`. -/
@[expose] def Comp.eval {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → OracleComp T (t.denote S)
  | _, _, .ret e, ρ => pure (e.eval OI ρ)
  | _, _, .bind c k, ρ => do
    let x ← c.eval OI II ρ
    k.eval OI II (.cons x ρ)
  | _, _, .ite b c d, ρ => if b.eval OI ρ then c.eval OI II ρ else d.eval OI II ρ
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.eval OI II ρ
    | Option.some x => s.eval OI II (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.eval OI II (.cons x ρ)
    | Sum.inr y => r.eval OI II (.cons y ρ)
  | _, _, .sample s e, ρ => OracleComp.interpret II.fwdU (II.smp.samp s (e.eval OI ρ))
  | _, _, .query g e, ρ =>
    let x := e.eval OI ρ
    II.dec g x <$> OracleComp.query (spec := T) (II.enc g x)
  | _, _, .iter n e body, ρ =>
    OracleComp.iterate n (fun a => body.eval OI II (.cons a ρ)) (e.eval OI ρ)
  | _, _, .findM K l p, ρ => ((l.eval OI ρ).take K).findM? fun x => p.eval OI II (.cons x ρ)
  | _, _, .anyM K l p, ρ => ((l.eval OI ρ).take K).anyM fun x => p.eval OI II (.cons x ρ)
  | _, _, .mapM K l f, ρ => ((l.eval OI ρ).take K).mapM fun x => f.eval OI II (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, ρ =>
    consumeFirstML (fun x => p.eval OI II (.cons x ρ)) (fun x => mk.eval OI (.cons x ρ))
      ((l.eval OI ρ).take K)
  | _, _, .foldM K l z f, ρ =>
    ((l.eval OI ρ).take K).foldlM (fun acc x => f.eval OI II (.cons x (.cons acc ρ)))
      (z.eval OI ρ)

/-! ## 4. Input-Specialized Annotations (`pureEval?`, `costAt`, `queriesAt`) -/

/-- Evaluates `c` in `ρ` as long as it is free of effects: returns and the branches taken of
binds, conditionals and matches. It returns `none` at any sample, query or loop node, also for a
loop of zero iterations. -/
@[expose] def Comp.pureEval? {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → Option (t.denote S)
  | _, _, .ret e, ρ => Option.some (e.eval OI ρ)
  | _, _, .bind c k, ρ => (c.pureEval? OI ρ).bind fun x => k.pureEval? OI (.cons x ρ)
  | _, _, .ite b c d, ρ => if b.eval OI ρ then c.pureEval? OI ρ else d.pureEval? OI ρ
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.pureEval? OI ρ
    | Option.some x => s.pureEval? OI (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.pureEval? OI (.cons x ρ)
    | Sum.inr y => r.pureEval? OI (.cons y ρ)
  | _, _, .sample _ _, _ => Option.none
  | _, _, .query _ _, _ => Option.none
  | _, _, .iter _ _ _, _ => Option.none
  | _, _, .findM _ _ _, _ => Option.none
  | _, _, .anyM _ _ _, _ => Option.none
  | _, _, .mapM _ _ _, _ => Option.none
  | _, _, .consumeFirstM _ _ _ _, _ => Option.none
  | _, _, .foldM _ _ _ _, _ => Option.none

/-- Declared input-specialized cost annotation of `c` at `ρ`: it charges the arm taken at `ρ` in
conditionals and matches. A `bind` charges its continuation at the value of its first part when
`Comp.pureEval?` returns one, and with the static cost `Comp.cost` of the continuation otherwise.
Loop bodies stay charged with their static cost. This is a declared annotation, not a
running-time bound. -/
@[expose] def Comp.costAt {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → ℕ
  | _, _, .ret e, ρ => e.costAt OI ρ + 1
  | _, _, .bind c k, ρ =>
      c.costAt OI ρ + (match c.pureEval? OI ρ with
        | Option.some x => k.costAt OI (.cons x ρ)
        | Option.none => k.cost) + 1
  | _, _, .ite b c d, ρ =>
      b.costAt OI ρ + (if b.eval OI ρ then c.costAt OI ρ else d.costAt OI ρ) + 1
  | _, _, .caseOpt e n s, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Option.none => n.costAt OI ρ
        | Option.some x => s.costAt OI (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Sum.inl x => l.costAt OI (.cons x ρ)
        | Sum.inr y => r.costAt OI (.cons y ρ)) + 1
  | _, _, .sample s e, ρ => e.costAt OI ρ + I.smp.sCost s
  | _, _, .query g e, ρ => e.costAt OI ρ + I.qCost g
  | _, _, .iter n e body, ρ => e.costAt OI ρ + n * (body.cost + 1) + 1
  | _, _, .findM K l p, ρ => l.costAt OI ρ + K * (p.cost + 1) + 1
  | _, _, .anyM K l p, ρ => l.costAt OI ρ + K * (p.cost + 1) + 1
  | _, _, .mapM K l f, ρ => l.costAt OI ρ + K * (f.cost + 1) + 1
  | _, _, .consumeFirstM K l p mk, ρ => l.costAt OI ρ + K * (p.cost + mk.cost + 1) + 1
  | _, _, .foldM K l z f, ρ => l.costAt OI ρ + z.costAt OI ρ + K * (f.cost + 1) + 1

/-- Declared input-specialized query annotation of `c` at `ρ`: the syntactic weights of
`Comp.queries`, following the arm taken at `ρ` in conditionals and matches. A `bind` specializes
its continuation when `Comp.pureEval?` returns the value of its first part and uses the static
`Comp.queries` of the continuation otherwise; loop bodies keep their static weight. -/
@[expose] def Comp.queriesAt {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → ℕ
  | _, _, .ret _, _ => 0
  | _, _, .bind c k, ρ =>
      c.queriesAt OI w ws ρ + match c.pureEval? OI ρ with
        | Option.some x => k.queriesAt OI w ws (.cons x ρ)
        | Option.none => k.queries w ws
  | _, _, .ite b c d, ρ =>
      if b.eval OI ρ then c.queriesAt OI w ws ρ else d.queriesAt OI w ws ρ
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.queriesAt OI w ws ρ
    | Option.some x => s.queriesAt OI w ws (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.queriesAt OI w ws (.cons x ρ)
    | Sum.inr y => r.queriesAt OI w ws (.cons y ρ)
  | _, _, .sample s _, _ => ws s
  | _, _, .query g _, _ => w g
  | _, _, .iter n _ body, _ => n * body.queries w ws
  | _, _, .findM K _ p, _ => K * p.queries w ws
  | _, _, .anyM K _ p, _ => K * p.queries w ws
  | _, _, .mapM K _ f, _ => K * f.queries w ws
  | _, _, .consumeFirstM K _ p _, _ => K * p.queries w ws
  | _, _, .foldM K _ _ f, _ => K * f.queries w ws

/-! ## 5. Annotation Bounds and Semantic Soundness -/

/-- Every static-cost program (`Comp.IsStatic`) has static bodies (`Comp.HasStaticBodies`). -/
theorem Comp.IsStatic.hasStaticBodies {B : Type} {O : OpSig B} {I : IfaceSig B}
    {Γ : List (Ty B)} {t : Ty B} {c : Comp O I Γ t} (h : c.IsStatic) :
    c.HasStaticBodies := by
  induction c with
  | ret | sample | query | findM | anyM => trivial
  | bind _ _ ih1 _ => exact ⟨ih1 h.1, h.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2
  | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h.2.1, ih2 h.2.2⟩
  | iter | mapM => exact h.2
  | consumeFirstM | foldM => exact h.2.2

/-- Input-specialized computation cost never exceeds the static cost `Comp.cost` on
`Comp.IsStatic` programs. -/
theorem Comp.costAt_le_cost {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (hs : c.IsStatic)
    (ρ : Env S Γ) :
    c.costAt OI ρ ≤ c.cost := by
  induction c with
  | ret e | sample _ e | query _ e =>
    have := e.costAt_le_cost OI hs ρ; simp only [Comp.costAt, Comp.cost]; omega
  | iter _ e _ | findM _ e _ | anyM _ e _ | mapM _ e _ | consumeFirstM _ e _ _ =>
    have := e.costAt_le_cost OI hs.1 ρ; simp only [Comp.costAt, Comp.cost]; omega
  | foldM _ l z _ =>
    have := l.costAt_le_cost OI hs.1 ρ; have := z.costAt_le_cost OI hs.2.1 ρ
    simp only [Comp.costAt, Comp.cost]; omega
  | bind c k ihc ihk =>
    have := ihc hs.1 ρ; simp only [Comp.costAt, Comp.cost]
    split
    · next x _ => have := ihk hs.2 (.cons x ρ); omega
    · omega
  | ite b c d ihc ihd =>
    have := b.costAt_le_cost OI hs.1 ρ; have := ihc hs.2.1 ρ; have := ihd hs.2.2 ρ
    simp only [Comp.costAt, Comp.cost]; split <;> omega
  | caseOpt e n s ihn ihs =>
    have := e.costAt_le_cost OI hs.1 ρ; have := ihn hs.2.1 ρ
    simp only [Comp.costAt, Comp.cost]
    split
    · omega
    · next x _ => have := ihs hs.2.2 (.cons x ρ); omega
  | caseSum e l r ihl ihr =>
    have := e.costAt_le_cost OI hs.1 ρ
    simp only [Comp.costAt, Comp.cost]
    split
    · next x _ => have := ihl hs.2.1 (.cons x ρ); omega
    · next y _ => have := ihr hs.2.2 (.cons y ρ); omega

/-- Input-specialized weighted query count never exceeds the static count `Comp.queries`. -/
theorem Comp.queriesAt_le_queries {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) :
    c.queriesAt OI w ws ρ ≤ c.queries w ws := by
  induction c with
  | ret | sample | query | iter | findM | anyM | mapM | consumeFirstM | foldM =>
    simp only [Comp.queriesAt, Comp.queries, le_refl]
  | bind c k ihc ihk =>
    have := ihc ρ; simp only [Comp.queriesAt, Comp.queries]
    split
    · next x _ => have := ihk (.cons x ρ); omega
    · omega
  | ite b c d ihc ihd =>
    have := ihc ρ; have := ihd ρ
    simp only [Comp.queriesAt, Comp.queries]; split <;> omega
  | caseOpt e n s ihn ihs =>
    have := ihn ρ
    simp only [Comp.queriesAt, Comp.queries]
    split
    · omega
    · next x _ => have := ihs (.cons x ρ); omega
  | caseSum e l r ihl ihr =>
    simp only [Comp.queriesAt, Comp.queries]
    split
    · next x _ => have := ihl (.cons x ρ); omega
    · next y _ => have := ihr (.cons y ρ); omega

/-- Whenever `Comp.pureEval?` succeeds with `some x`, full evaluation `Comp.eval` equals `pure x`
under every oracle interface interpretation `II`. -/
theorem Comp.pureEval?_sound {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) {x : t.denote S}
    (h : c.pureEval? OI ρ = some x) : c.eval OI II ρ = pure x := by
  induction c with
  | ret e =>
    simp only [Comp.pureEval?, Option.some.injEq] at h
    simp only [Comp.eval, h]
  | bind c k ihc ihk =>
    simp only [Comp.pureEval?, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hx⟩ := h
    simp only [Comp.eval, ihc ρ ha, pure_bind, ihk (.cons a ρ) hx]
  | ite b c d ihc ihd =>
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    split at h <;> simp_all
  | caseOpt e n s ihn ihs =>
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    rcases he : e.eval OI ρ with _ | a <;> simp only [he] at h ⊢
    · exact ihn ρ h
    · exact ihs (.cons a ρ) h
  | caseSum e l r ihl ihr =>
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    rcases he : e.eval OI ρ with a | b <;> simp only [he] at h ⊢
    · exact ihl (.cons a ρ) h
    · exact ihr (.cons b ρ) h
  | sample | query | iter | findM | anyM | mapM | consumeFirstM | foldM => cases h

private theorem isCostBounded_consumeFirstML {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {cost : ι → ℕ} {p : α → OracleComp spec Bool} {mark : α → α} {n : ℕ} {xs : List α}
    (h : ∀ a ∈ xs, OracleComp.IsCostBounded cost (p a) n) :
    OracleComp.IsCostBounded cost (consumeFirstML p mark xs) (xs.length * n) := by
  induction xs with
  | nil => exact .pure _ _
  | cons a xs ih =>
    rw [consumeFirstML, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    refine (h a List.mem_cons_self).bind fun b => ?_
    cases b
    · exact (ih fun a' ha' => h a' (List.mem_cons_of_mem a ha')).bind fun r => .pure _ 0
    · exact .pure _ _

/-- **Semantic query-budget soundness.** If each external query `g` has target cost at most `w g`
and each forwarded sampler `s` is cost-bounded by `ws s`, then `c.eval OI II ρ` obeys
`Cslib.OracleComp.IsCostBounded cost` with budget `c.queriesAt OI w ws ρ`. -/
theorem Comp.isCostBounded_eval {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (cost : ι → ℕ) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hq : ∀ g x, cost (II.enc g x) ≤ w g)
    (hs : ∀ s x, OracleComp.IsCostBounded cost (OracleComp.interpret II.fwdU (II.smp.samp s x))
      (ws s))
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) :
    OracleComp.IsCostBounded cost (c.eval OI II ρ) (c.queriesAt OI w ws ρ) := by
  induction c with
  | ret e => exact .pure _ 0
  | bind c k ihc ihk =>
    simp only [Comp.eval, Comp.queriesAt]
    rcases hp : c.pureEval? OI ρ with _ | a
    · exact (ihc ρ).bind fun a => (ihk (.cons a ρ)).mono (k.queriesAt_le_queries OI w ws _)
    · rw [c.pureEval?_sound OI II ρ hp, pure_bind]
      exact (ihk (.cons a ρ)).mono (Nat.le_add_left _ _)
  | ite b c d ihc ihd =>
    simp only [Comp.eval, Comp.queriesAt]
    split <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e n s ihn ihs =>
    simp only [Comp.eval, Comp.queriesAt]
    rcases e.eval OI ρ with _ | a
    · exact ihn ρ
    · exact ihs (.cons a ρ)
  | caseSum e l r ihl ihr =>
    simp only [Comp.eval, Comp.queriesAt]
    rcases e.eval OI ρ with a | b
    · exact ihl (.cons a ρ)
    · exact ihr (.cons b ρ)
  | sample s e => exact hs s (e.eval OI ρ)
  | query g e =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).2
      ((OracleComp.IsCostBounded.query (II.enc g (e.eval OI ρ))).mono (hq g _))
  | iter n e body ih =>
    exact OracleComp.IsCostBounded.iterate
      (fun a => (ih (.cons a ρ)).mono (body.queriesAt_le_queries OI w ws _)) n _
  | findM K l p ih =>
    exact (OracleComp.IsCostBounded.findM?
      (fun a _ => (ih (.cons a ρ)).mono (p.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | anyM K l p ih =>
    exact (OracleComp.IsCostBounded.anyM
      (fun a _ => (ih (.cons a ρ)).mono (p.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | mapM K l f ih =>
    exact (OracleComp.IsCostBounded.mapM
      (fun a _ => (ih (.cons a ρ)).mono (f.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | consumeFirstM K l p mk ih =>
    exact (isCostBounded_consumeFirstML
      (fun a _ => (ih (.cons a ρ)).mono (p.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | foldM K l z f ih =>
    exact (OracleComp.IsCostBounded.foldlM
      (fun acc a => (ih (.cons a (.cons acc ρ))).mono (f.queriesAt_le_queries OI w ws _)) _ _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))

/-- When every oracle-tag weight and every sampler weight is `0`, `Comp.queries` is `0`. -/
theorem Comp.queries_zero_of_zero {B : Type} {O : OpSig B} {I : IfaceSig B}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g, w g = 0) (hws : ∀ s, ws s = 0)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) : c.queries w ws = 0 := by
  induction c with
  | ret => rfl
  | bind _ _ ih1 ih2 => simp [Comp.queries, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [Comp.queries, ih1, ih2]
  | sample s _ => exact hws s
  | query g _ => exact hw g
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [Comp.queries, ih]

/-- Any program over `IfaceSig.coinOnly (SampSig.empty B)` is deterministic: its evaluation equals
`pure v` for some `v` under every interpretation `II`, even when `c` contains bounded loops where
`Comp.pureEval?` returns `none`. -/
theorem Comp.exists_eval_eq_pure_coinOnly_empty {B : Type} {S : SortInterp B} {O : OpSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O)
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O (IfaceSig.coinOnly (SampSig.empty B)) Γ t)
    (ρ : Env S Γ) : ∃ v, c.eval OI II ρ = pure v := by
  have h := c.isCostBounded_eval OI II (fun _ => 1) Empty.elim Empty.elim
    (fun g => g.elim) (fun s => s.elim) ρ
  have hz : c.queriesAt OI Empty.elim Empty.elim ρ = 0 :=
    Nat.eq_zero_of_le_zero <| (c.queriesAt_le_queries OI Empty.elim Empty.elim ρ).trans_eq
      (c.queries_zero_of_zero Empty.elim Empty.elim
        (fun g : Empty => nomatch g) (fun s : Empty => nomatch s))
  rw [hz] at h
  generalize c.eval OI II ρ = p at h ⊢
  cases h with
  | pure a _ => exact ⟨a, rfl⟩

/-! ## 6. Result-Size Soundness (`Comp.fits_eval_at`) -/

/-- Size-honesty obligation on `SI : SampInterp S X`: every possible output of sampler `s` grows
`Ty.Fits` by at most its declared width-delta annotation `X.sWidthDelta s`. -/
@[expose] def SampInterp.SizeHonest {B : Type} {S : SortInterp B} {X : SampSig B}
    (SI : SampInterp S X) : Prop :=
  ∀ s x W, (X.sDom s).Fits S W x →
    ∀ y ∈ (SI.samp s x).support, (X.sTy s).Fits S (W + X.sWidthDelta s) y

/-- Size-honesty of a disjoint-union sampler interpretation. -/
theorem SampInterp.sum_sizeHonest {B : Type} {S : SortInterp B} {X₁ X₂ : SampSig B}
    {SI₁ : SampInterp S X₁} {SI₂ : SampInterp S X₂}
    (h₁ : SI₁.SizeHonest) (h₂ : SI₂.SizeHonest) : (SI₁.sum SI₂).SizeHonest
  | .inl s, x, W, hx, y, hy => h₁ s x W hx y hy
  | .inr s, x, W, hx, y, hy => h₂ s x W hx y hy

/-- Size-honesty obligation on `II : IfaceInterp S I T`: its internal samplers are size-honest and
every decoded oracle response grows `Ty.Fits` by at most its declared width-delta annotation
`I.qWidthDelta g`. -/
@[expose] def IfaceInterp.SizeHonest {B : Type} {S : SortInterp B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (II : IfaceInterp S I T) : Prop :=
  II.smp.SizeHonest ∧
    ∀ g x W, (I.dom g).Fits S W x →
      ∀ r : T (II.enc g x), (I.cod g).Fits S (W + I.qWidthDelta g) (II.dec g x r)

private theorem fits_mapM_take {B : Type} {S : SortInterp B} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {t u : Ty B} {W D : ℕ} (K : ℕ) {xs : List (t.denote S)}
    {step : t.denote S → OracleComp T (u.denote S)}
    (hxs : (Ty.list t).Fits S W xs)
    (hstep : ∀ x, t.Fits S W x → ∀ y ∈ (step x).support, u.Fits S (W + D) y)
    {ys : List (u.denote S)} (hys : ys ∈ ((xs.take K).mapM step).support) :
    (Ty.list u).Fits S (W + K * (D + 1)) ys := by
  have hrel := (OracleComp.mem_supportWith_mapM_iff (fun _ => Set.univ) step (xs.take K) ys).1 hys
  have htake := Ty.fits_of_sublist (List.take_sublist K xs) hxs
  refine ⟨by rw [← hrel.length_eq]; exact htake.1.trans (Nat.le_add_right _ _), fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hrel.flip.exists_mem_of_mem hy
  have hK : 1 ≤ K := (List.length_pos_of_mem hx).trans_le (List.length_take_le K xs)
  have hmul := Nat.le_mul_of_pos_left (D + 1) hK
  exact Ty.fits_mono (by omega) _ _ (hstep x (htake.2 x hx) y hxy)

private theorem fits_consumeFirstML_take {B : Type} {S : SortInterp B} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {t : Ty B} {W D : ℕ} (K : ℕ) {xs : List (t.denote S)}
    {p : t.denote S → OracleComp T Bool} {mark : t.denote S → t.denote S}
    (hxs : (Ty.list t).Fits S W xs)
    (hmark : ∀ x, t.Fits S W x → t.Fits S (W + D) (mark x))
    {r : Bool × List (t.denote S)} (hr : r ∈ (consumeFirstML p mark (xs.take K)).support) :
    (Ty.prod .bool (.list t)).Fits S (W + K * (D + 1)) r := by
  obtain ⟨hlen, hmem⟩ := mem_support_consumeFirstML hr
  have htake := Ty.fits_of_sublist (List.take_sublist K xs) hxs
  refine ⟨trivial, by rw [hlen]; exact htake.1.trans (Nat.le_add_right _ _), fun y hy => ?_⟩
  rcases hmem y hy with h1 | ⟨x, hx, rfl⟩
  · exact Ty.fits_mono (by omega) _ _ (htake.2 y h1)
  · have hK : 1 ≤ K := (List.length_pos_of_mem hx).trans_le (List.length_take_le K xs)
    have hmul := Nat.le_mul_of_pos_left (D + 1) hK
    exact Ty.fits_mono (by omega) _ _ (hmark x (htake.2 x hx))

private theorem fits_foldlM_take {B : Type} {S : SortInterp B} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {t u : Ty B} {W₁ W₂ D : ℕ} (K : ℕ) {xs : List (t.denote S)} {z : u.denote S}
    {step : u.denote S → t.denote S → OracleComp T (u.denote S)}
    (hxs : (Ty.list t).Fits S W₁ xs) (hz : u.Fits S W₂ z)
    (hstep : ∀ x A b, max W₁ W₂ ≤ A → t.Fits S A x → u.Fits S A b →
      ∀ b' ∈ (step b x).support, u.Fits S (A + D) b')
    {y : u.denote S} (hy : y ∈ ((xs.take K).foldlM step z).support) :
    u.Fits S (max W₁ W₂ + K * D) y := by
  have hres := OracleComp.foldlM_invariant (possible := fun _ => Set.univ) (f := step)
    (xs := xs.take K) (fun i b => u.Fits S (max W₁ W₂ + i * D) b)
    (Ty.fits_mono (by omega) _ _ hz)
    (fun i b a ha hb b' hb' => by
      have haF := Ty.fits_mono (W' := max W₁ W₂ + i * D) (by omega) _ _
        (hxs.2 a (List.mem_of_mem_take ha))
      exact Ty.fits_mono (by rw [Nat.succ_mul]; omega) _ _
        (hstep a _ b (by omega) haF hb b' hb')) y hy
  have := Nat.mul_le_mul_right D (List.length_take_le K xs)
  exact Ty.fits_mono (by omega) _ _ hres

private theorem fits_iterate {B : Type} {S : SortInterp B} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {t : Ty B} {W D : ℕ} (n : ℕ) {init : t.denote S}
    {step : t.denote S → OracleComp T (t.denote S)}
    (hinit : t.Fits S W init)
    (hstep : ∀ A s, W ≤ A → t.Fits S A s → ∀ s' ∈ (step s).support, t.Fits S (A + D) s')
    {y : t.denote S} (hy : y ∈ (OracleComp.iterate n step init).support) :
    t.Fits S (W + n * D) y :=
  OracleComp.iterate_invariant (fun i s => t.Fits S (W + i * D) s)
    (by simpa using hinit) (fun i s _ hs s' hs' =>
      Ty.fits_mono (by rw [Nat.succ_mul]; omega) _ _ (hstep _ s (by omega) hs s' hs')) y hy

/-- **Result-size soundness for monadic programs.** Evaluating a `Comp.HasStaticBodies` program `c`
in an environment that fits at `W`, under size-honest interpretations `OI` and `II`, produces only
outputs in `(c.eval OI II ρ).support` that fit at `W + c.costAt OI ρ`. -/
theorem Comp.fits_eval_at {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {OI : OpsInterp S O} {II : IfaceInterp S I T}
    (hO : OI.SizeHonest) (hI : II.SizeHonest)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (hs : c.HasStaticBodies)
    (W : ℕ) (ρ : Env S Γ) (hρ : Env.Fits S W ρ) :
    ∀ y ∈ (c.eval OI II ρ).support, t.Fits S (W + c.costAt OI ρ) y := by
  induction c generalizing W with
    (intro y hy; simp only [Comp.eval, Comp.costAt] at hy ⊢)
  | ret e =>
    exact Ty.fits_mono (by omega) _ _
      (OracleComp.eq_of_mem_supportWith_pure hy ▸ Expr.fits_eval_at hO e W ρ hρ)
  | bind c k ihc ihk =>
    rcases hp : c.pureEval? OI ρ with _ | a <;> dsimp only
    · obtain ⟨a, ha, hy⟩ := OracleComp.mem_supportWith_bind_iff.1 hy
      exact Ty.fits_mono (by have := k.costAt_le_cost OI hs.2 (.cons a ρ); omega) _ _
        (ihk hs.2.hasStaticBodies _ (.cons a ρ)
          ⟨ihc hs.1 W ρ hρ a ha, Env.fits_mono (by omega) ρ hρ⟩ y hy)
    · have hc := c.pureEval?_sound OI II ρ hp; rw [hc, pure_bind] at hy
      exact Ty.fits_mono (by omega) _ _
        (ihk hs.2.hasStaticBodies _ (.cons a ρ)
          ⟨ihc hs.1 W ρ hρ a (by rw [hc]; rfl), Env.fits_mono (by omega) ρ hρ⟩ y hy)
  | ite b _ _ ihc ihd =>
    cases hb : b.eval OI ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy ⊢ <;>
      [exact Ty.fits_mono (by omega) _ _ (ihd hs.2 W ρ hρ y hy);
       exact Ty.fits_mono (by omega) _ _ (ihc hs.1 W ρ hρ y hy)]
  | caseOpt e _ _ ihn ihs =>
    rcases he : e.eval OI ρ with _ | a <;> simp only [he] at hy ⊢
    · exact Ty.fits_mono (by omega) _ _ (ihn hs.1 W ρ hρ y hy)
    · exact Ty.fits_mono (by omega) _ _ (ihs hs.2 _ (.cons a ρ)
        ⟨he ▸ Expr.fits_eval_at hO e W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩ y hy)
  | caseSum e _ _ ihl ihr =>
    have heF := Expr.fits_eval_at hO e W ρ hρ
    have hE := Env.fits_mono (Nat.le_add_right W (e.costAt OI ρ)) ρ hρ
    rcases he : e.eval OI ρ with a | b <;> simp only [he] at hy heF ⊢ <;>
      [exact Ty.fits_mono (by omega) _ _ (ihl hs.1 _ (.cons a ρ) ⟨heF, hE⟩ y hy);
       exact Ty.fits_mono (by omega) _ _ (ihr hs.2 _ (.cons b ρ) ⟨heF, hE⟩ y hy)]
  | sample s e =>
    rw [OracleComp.support, OracleComp.supportWith_interpret] at hy
    exact Ty.fits_mono ((Nat.add_le_add_left (I.smp.sWidthDelta_le_sCost s) _).trans (by omega)) _ _
      (hI.1 s _ _ (Expr.fits_eval_at hO e W ρ hρ) y
        (OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _ hy))
  | query g e =>
    obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.1 hy
    exact Ty.fits_mono ((Nat.add_le_add_left (I.qWidthDelta_le_qCost g) _).trans (by omega)) _ _
      (hI.2 g _ _ (Expr.fits_eval_at hO e W ρ hρ) r)
  | iter n e body ih =>
    exact Ty.fits_mono (by omega) _ _ (fits_iterate (D := body.cost + 1) n
      (Expr.fits_eval_at hO e W ρ hρ) (fun A s hA hs' s' hs'' => Ty.fits_mono
        (by have := body.costAt_le_cost OI hs (.cons s ρ); omega) _ _
        (ih hs.hasStaticBodies A (.cons s ρ) ⟨hs', Env.fits_mono (by omega) ρ hρ⟩ s' hs'')) hy)
  | findM _ l _ _ =>
    exact Ty.fits_opt_iff.2 fun a ha => Ty.fits_mono (by omega) _ _ ((Expr.fits_eval_at hO l W ρ
      hρ).2 a (List.mem_of_mem_take
        (OracleComp.mem_of_some_mem_supportWith_findM? (Option.mem_def.1 ha ▸ hy))))
  | anyM _ _ _ _ => trivial
  | mapM K l f ih =>
    exact Ty.fits_mono (by omega) _ _ (fits_mapM_take (D := f.cost) K
      (Expr.fits_eval_at hO l W ρ hρ) (fun x hx y' hy' => Ty.fits_mono
        (by have := f.costAt_le_cost OI hs (.cons x ρ); omega) _ _
        (ih hs.hasStaticBodies _ (.cons x ρ) ⟨hx, Env.fits_mono (by omega) ρ hρ⟩ y' hy')) hy)
  | consumeFirstM K l p mk _ =>
    exact Ty.fits_mono (by omega) _ _ (fits_consumeFirstML_take (D := p.cost + mk.cost) K
      (Expr.fits_eval_at hO l W ρ hρ) (fun x hx => Ty.fits_mono
        (by have := mk.costAt_le_cost OI hs (.cons x ρ); omega) _ _
        (Expr.fits_eval_at hO mk _ (.cons x ρ) ⟨hx, Env.fits_mono (by omega) ρ hρ⟩)) hy)
  | foldM K l z f ih =>
    exact Ty.fits_mono (by omega) _ _ (fits_foldlM_take (D := f.cost + 1) K
      (Expr.fits_eval_at hO l W ρ hρ) (Expr.fits_eval_at hO z W ρ hρ) (fun x A b hA hx hb b' hb' =>
        Ty.fits_mono (by have := f.costAt_le_cost OI hs (.cons x (.cons b ρ)); omega) _ _
          (ih hs.hasStaticBodies A (.cons x (.cons b ρ))
            ⟨hx, hb, Env.fits_mono (by omega) ρ hρ⟩ b' hb')) hy)

end Cslib.Computability.CostedIR
