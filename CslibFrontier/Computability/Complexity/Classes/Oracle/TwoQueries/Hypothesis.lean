/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Instance
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
import CslibFrontier.Tactic.PolyTime

/-!
# Two queries, one query, and the decomposition `M = p ⊕ s ∘ q`

`P^{NP[k]}` is `PWithOracleQueries (encCNF '' SAT) (fun _ => k) encBits`: the languages decided in
polynomial time with at most `k` adaptive requests to the satisfiable formulas. Under the
hypothesis `P^{NP[2]} ⊆ P^{NP[1]}` (`TwoQueryHypothesis`, equivalent to equality, since one
request is also at most two) the function `M` of Fortnow's argument, which needs two requests,
takes the one-request form `p ⊕ s ∘ q` (`Decomp`) [Fortnow2026, equation (1)], with `p` and `q`
computable in polynomial time (`Decomp.IsPoly`).

## Main definitions

* `Cslib.Complexity.TwoQueries.TwoQueryHypothesis`: `P^{NP[2]} ⊆ P^{NP[1]}`.
* `Cslib.Complexity.TwoQueries.Arg`: the argument `(u, z, y, b)` of `M`.
* `Cslib.Complexity.TwoQueries.Decomp.IsPoly`: `p` and `q` computable in polynomial time.

## Main results

* `Cslib.Complexity.TwoQueries.exists_decomp`: the hypothesis gives a polynomial-time
  decomposition of `M`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- **The two-queries hypothesis** `P^{NP[2]} ⊆ P^{NP[1]}`, for the oracle `SAT`: every language
decided in polynomial time with two adaptive requests to the satisfiable formulas is decided with
one. This is equivalent to the equality `P^{NP[1]} = P^{NP[2]}`, as one request is at most two.
[Fortnow2026, Theorem 1] shows that it collapses the polynomial hierarchy to `P^{NP[1]}`,
answering a question of Buhrman and Fortnow; this file has the first step of that proof. -/
def TwoQueryHypothesis : Prop :=
  PWithOracleQueries (encCNF '' SAT) (fun _ => 2) encBits ⊆
    PWithOracleQueries (encCNF '' SAT) (fun _ => 1) encBits

/-- The argument of `M`: an instance `u`, a string `z`, a node `y` and a bit `b`. -/
structure Arg where
  /-- The instance. -/
  u : Str
  /-- The string whose satisfiability is read when `u` is unsatisfiable. -/
  z : Str
  /-- The node of the tree of `u`. -/
  y : Str
  /-- The bit added to the value of the node. -/
  b : Bool

/-- The encoding of an argument of `M`. -/
enc_structure encArg : Arg where
  u : encBits, z : encBits, y : encBits, b : encBool

/-- Words decode to arguments of `M`. -/
private def argDecoder : Decoder encArg :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    Decoder.bool))).map
    (fun t => match t with | (u, z, y, b) => ⟨u, z, y, b⟩)
    (fun a => (a.u, a.z, a.y, a.b)) (fun _ => rfl) fun a => by
      simp [encArg_apply, encArgFields]

/-- A decomposition `M = p ⊕ s ∘ q` whose parts are computable in polynomial time. -/
structure Decomp.IsPoly {T : TreeSystem} (d : Decomp T) : Prop where
  /-- The Boolean part is computable in polynomial time. -/
  p_pt : ComputableInPolyTime (fun a : Arg => d.p a.u a.z a.y a.b) encArg encBool
  /-- The query is computable in polynomial time. -/
  q_pt : ComputableInPolyTime (fun a : Arg => d.q a.u a.z a.y a.b) encArg encBits

namespace Decomp.IsPoly

variable {T : TreeSystem} {d : Decomp T}

/-- `p` with computed arguments. -/
@[fun_prop]
theorem p_pt' (hd : d.IsPoly) {γ : Type} {enc : γ ↪ List Bool} {fu fz fy : γ → Str}
    {fb : γ → Bool} (hu : ComputableInPolyTime fu enc encBits)
    (hz : ComputableInPolyTime fz enc encBits) (hy : ComputableInPolyTime fy enc encBits)
    (hb : ComputableInPolyTime fb enc encBool) :
    ComputableInPolyTime (fun c => d.p (fu c) (fz c) (fy c) (fb c)) enc encBool :=
  hd.p_pt.comp (encArg_mk_polyTime hu hz hy hb)

/-- `q` with computed arguments. -/
@[fun_prop]
theorem q_pt' (hd : d.IsPoly) {γ : Type} {enc : γ ↪ List Bool} {fu fz fy : γ → Str}
    {fb : γ → Bool} (hu : ComputableInPolyTime fu enc encBits)
    (hz : ComputableInPolyTime fz enc encBits) (hy : ComputableInPolyTime fy enc encBits)
    (hb : ComputableInPolyTime fb enc encBool) :
    ComputableInPolyTime (fun c => d.q (fu c) (fz c) (fy c) (fb c)) enc encBits :=
  hd.q_pt.comp (encArg_mk_polyTime hu hz hy hb)

end Decomp.IsPoly

/-- The words that are not satisfiable formulas include the encoding of the empty clause. -/
private theorem exists_not_mem_image_SAT : ∃ w : Str, w ∉ encCNF '' SAT := by
  refine ⟨encCNF [[]], fun ⟨φ, hφ, he⟩ => ?_⟩
  obtain rfl := encCNF.injective he
  obtain ⟨σ, hσ⟩ := hφ
  simp [Logic.PL.CNF.eval, Logic.PL.Clause.eval] at hσ

open Classical in
/-- The predicate of an `IsPoly` tree system is membership in the satisfiable words. -/
private theorem TreeSystem.IsPoly.s_eq_decide {T : TreeSystem} (hT : T.IsPoly) (w : Str) :
    T.s w = decide (w ∈ encCNF '' SAT) := by
  rw [Bool.eq_iff_iff, hT.s_iff, decide_eq_true_iff]

section

variable {T : TreeSystem}

open Classical in
/-- **`M` is decided with two adaptive requests**: ask whether `u` is satisfiable, then whether
`u|y` is (when `u` is) or whether `z` is (when `u` is not). -/
private theorem M_mem_PWithOracleQueries_two (hT : T.IsPoly) :
    {w : Str | (fun a : Arg => T.M a.u a.z a.y a.b) (argDecoder.decode w) = true} ∈
      PWithOracleQueries (encCNF '' SAT) (fun _ => 2) encBits := by
  have hdec := argDecoder.computableInPolyTime
  have h1 : ComputableInPolyTime (fun w : Str => (argDecoder.decode w).u) encBits encBits := by
    have _ := hdec
    polytime
  obtain ⟨req₂, h2, hreq₂⟩ : ∃ req₂ : Str × Bool → Str,
      ComputableInPolyTime req₂ (encProd encBits encBool) encBits ∧ ∀ x,
        req₂ x = if x.2 then T.sub (argDecoder.decode x.1).u (argDecoder.decode x.1).y
          else (argDecoder.decode x.1).z :=
    ⟨_, by have _ := hdec; have _ := hT; polytime, fun _ => rfl⟩
  obtain ⟨post, hp, hpost⟩ : ∃ post : (Str × Bool) × Bool → Bool,
      ComputableInPolyTime post (encProd (encProd encBits encBool) encBool) encBool ∧ ∀ x,
        post x = if x.1.2 then xor x.2 (argDecoder.decode x.1.1).b else x.2 :=
    ⟨_, by have _ := hdec; polytime, fun _ => rfl⟩
  set A : Set (List Bool) := encCNF '' SAT
  have hid : ComputableInPolyTime (fun x : Str × Bool => x) (encProd encBits encBool)
      (encProd encBits encBool) := by polytime
  have hsecond := ((hid.computableInPolyTimeWithOracleQueries A (fun _ => 0)).prod
    (computableInPolyTimeWithOracleQueries_query h2 A)).map hp
  have hcomb := ComputableInPolyTimeWithOracleQueries.bind_with
    (g := fun w c₁ => post ((w, c₁), decide (req₂ (w, c₁) ∈ A))) (r₁ := fun _ => 1)
    (r₂ := fun _ => 0 + 1) (midLen := fun n => 2 * n + 2)
    (computableInPolyTimeWithOracleQueries_query h1 A) hsecond (fun _ _ _ => le_rfl)
    fun w => by simp
  refine ⟨_, hcomb.mono fun n => by simp, fun w => ?_⟩
  simp only [Set.mem_ofPred_eq, TreeSystem.M, hT.s_eq_decide, hreq₂, hpost]
  cases decide ((argDecoder.decode w).u ∈ A) <;> simp [A]

open Classical in
/-- **Equation (1) of [Fortnow2026].** A problem decided with one request to the satisfiable
formulas is `p ⊕ s ∘ q` for polynomial-time functions `p` and `q`, where `s` tells whether a
formula is satisfiable. -/
theorem exists_xor_form {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ PWithOracleQueries (encCNF '' SAT) (fun _ => 1) enc) :
    ∃ (p : α → Bool) (q : α → Str), ComputableInPolyTime p enc encBool ∧
      ComputableInPolyTime q enc encBits ∧
      ∀ a, a ∈ L ↔ xor (p a) (decide (q a ∈ encCNF '' SAT)) = true := by
  obtain ⟨req, dec, hreq, hdec, hiff⟩ := exists_request_of_mem_PWithOracleQueries_one hL
  obtain ⟨w0, hw0⟩ := exists_not_mem_image_SAT
  refine ⟨fun a => dec (a, false), fun a => if dec (a, true) = dec (a, false) then w0 else req a,
    hdec.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const false)), ?_, fun a => ?_⟩
  · have _ := hreq
    have _ := hdec
    polytime
  · rw [hiff a]
    have hw : decide (w0 ∈ encCNF '' SAT) = false := decide_eq_false hw0
    by_cases hc : dec (a, true) = dec (a, false)
    · beta_reduce
      simp only [hc, ↓reduceIte, hw]
      cases decide (req a ∈ encCNF '' SAT) <;> simp [hc]
    · beta_reduce
      simp only [hc, ↓reduceIte]
      cases decide (req a ∈ encCNF '' SAT) <;> cases h0 : dec (a, false) <;>
        cases h1 : dec (a, true) <;> simp_all

/-- **Equation (2) of [Fortnow2026].** Under the two-queries hypothesis, `M` is `p ⊕ s ∘ q` for
functions `p` and `q` computable in polynomial time. -/
theorem exists_decomp (hT : T.IsPoly) (H : TwoQueryHypothesis) :
    ∃ d : Decomp T, d.IsPoly := by
  obtain ⟨p, q, hp, hq, hiff⟩ := exists_xor_form (H (M_mem_PWithOracleQueries_two hT))
  have henc : ComputableInPolyTime (fun a : Arg => encArg a) encArg encBits :=
    .of_eq fun _ => rfl
  refine ⟨⟨fun u z y b => p (encArg ⟨u, z, y, b⟩), fun u z y b => q (encArg ⟨u, z, y, b⟩),
    fun u z y b _ => ?_⟩, ⟨?_, ?_⟩⟩
  · have h := hiff (encArg ⟨u, z, y, b⟩)
    simp only [Set.mem_ofPred_eq, argDecoder.decode_enc] at h
    rw [hT.s_eq_decide]
    cases hm : T.M u z y b <;> simp_all
  · exact hp.comp henc
  · exact hq.comp henc

end

end Cslib.Complexity.TwoQueries
