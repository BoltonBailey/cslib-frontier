/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.DMFrege
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-preserving, quadratic-size `Frege → DMFrege` simulation

Translates canonical bounded-alternation-depth Hilbert `Frege` proofs into unbounded-fan-in
De Morgan `AC⁰`-Frege (`PHP.DMFrege`) at depth `≤ d + 1` with quadratic symbol-size blowup.

## Main results

* `Cslib.Logic.PL.Frege.IsProof.toDMFrege`: depth-preserving, quadratic-size simulation of
  canonical Hilbert `Frege` proofs in `DMFrege`.
* `Cslib.Logic.PL.Frege.IsProof.toDMFrege_of_cnf`: depth-preserving, quadratic-size simulation of
  bounded-width CNF refutations from Hilbert `Frege` into `DMFrege`.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL.PHP
open scoped Cslib.Logic.PL.PHP.DMFormula Cslib.Logic.PL.PHP.DMFrege

/-! ### Private depth- and width-bounded `DMFrege` proof builders -/

section Builders

variable {V : Type*} {Γ : List (DMFormula V)}

private structure DepthSeq (Γ : List (DMFormula V)) (d : ℕ) where
  lines : List (DMFormula V)
  proof : DMFrege.IsProof Γ lines
  depth_le : ∀ f ∈ lines, f.depth ≤ d

private def DepthSeq.push {d : ℕ} (P : DepthSeq Γ d) {f : DMFormula V}
    (hp : DMFrege.IsProof Γ (f :: P.lines)) (hd : f.depth ≤ d) : DepthSeq Γ d :=
  ⟨f :: P.lines, hp, List.forall_mem_cons.mpr ⟨hd, P.depth_le⟩⟩

private def DepthSeq.pushOr {d : ℕ} (P : DepthSeq Γ (d + 1)) {fs : List (DMFormula V)}
    (hp : DMFrege.IsProof Γ (.or fs :: P.lines)) (hd : ∀ f ∈ fs, f.depth ≤ d) :
    DepthSeq Γ (d + 1) :=
  P.push hp (DMFormula.depth_or_le hd)

private def DepthSeq.append {d : ℕ} (P Q : DepthSeq Γ d) : DepthSeq Γ d :=
  ⟨P.lines ++ Q.lines, P.proof.append Q.proof,
    fun f hf => (List.mem_append.mp hf).elim (P.depth_le f) (Q.depth_le f)⟩

@[local simp, local grind =] private theorem DepthSeq.lines_push {d : ℕ} (P : DepthSeq Γ d)
    {f : DMFormula V} (hp : DMFrege.IsProof Γ (f :: P.lines)) (hd : f.depth ≤ d) :
    (P.push hp hd).lines = f :: P.lines := rfl

@[local simp, local grind =] private theorem DepthSeq.lines_pushOr {d : ℕ} (P : DepthSeq Γ (d + 1))
    {fs : List (DMFormula V)} (hp : DMFrege.IsProof Γ (.or fs :: P.lines))
    (hd : ∀ f ∈ fs, f.depth ≤ d) : (P.pushOr hp hd).lines = .or fs :: P.lines := rfl

@[local simp, local grind =] private theorem DepthSeq.lines_append {d : ℕ} (P Q : DepthSeq Γ d) :
    (P.append Q).lines = P.lines ++ Q.lines := rfl

private structure BoundedSeq (Γ : List (DMFormula V)) (d W : ℕ) where
  lines : List (DMFormula V)
  proof : DMFrege.IsProof Γ lines
  depth_le : ∀ f ∈ lines, f.depth ≤ d
  width_le : ∀ f ∈ lines, f.subSize ≤ W

private def BoundedSeq.toDepthSeq {d W : ℕ} (P : BoundedSeq Γ d W) : DepthSeq Γ d :=
  ⟨P.lines, P.proof, P.depth_le⟩

private def BoundedSeq.nil {d W : ℕ} : BoundedSeq Γ d W :=
  ⟨[], .nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩

private def BoundedSeq.pushOr {d W : ℕ} (P : BoundedSeq Γ (d + 1) W) {fs : List (DMFormula V)}
    (hp : DMFrege.IsProof Γ (.or fs :: P.lines)) (hd : ∀ f ∈ fs, f.depth ≤ d)
    (hw : 1 + (fs.map DMFormula.subSize).sum ≤ W) : BoundedSeq Γ (d + 1) W :=
  ⟨.or fs :: P.lines, hp, List.forall_mem_cons.mpr ⟨DMFormula.depth_or_le hd, P.depth_le⟩,
    List.forall_mem_cons.mpr ⟨by simpa using hw, P.width_le⟩⟩

private def BoundedSeq.append {d W : ℕ} (P Q : BoundedSeq Γ d W) : BoundedSeq Γ d W :=
  ⟨P.lines ++ Q.lines, P.proof.append Q.proof,
    fun f hf => (List.mem_append.mp hf).elim (P.depth_le f) (Q.depth_le f),
    fun f hf => (List.mem_append.mp hf).elim (P.width_le f) (Q.width_le f)⟩

@[local simp, local grind =] private theorem BoundedSeq.lines_nil {d W : ℕ} :
    (BoundedSeq.nil (Γ := Γ) (d := d) (W := W)).lines = [] := rfl

@[local simp, local grind =] private theorem BoundedSeq.lines_pushOr {d W : ℕ}
    (P : BoundedSeq Γ (d + 1) W) {fs : List (DMFormula V)}
    (hp : DMFrege.IsProof Γ (.or fs :: P.lines)) (hd : ∀ f ∈ fs, f.depth ≤ d)
    (hw : 1 + (fs.map DMFormula.subSize).sum ≤ W) :
    (P.pushOr hp hd hw).lines = .or fs :: P.lines := rfl

@[local simp, local grind =] private theorem BoundedSeq.lines_append {d W : ℕ}
    (P Q : BoundedSeq Γ d W) : (P.append Q).lines = P.lines ++ Q.lines := rfl

private def DMDerives (Γ : List (DMFormula V)) (d W n : ℕ) (f : DMFormula V) : Prop :=
  ∃ P : BoundedSeq Γ d W, f ∈ P.lines ∧ P.lines.length ≤ n

private theorem DMDerives.mono {d W n n' : ℕ} {f : DMFormula V}
    (h : DMDerives Γ d W n f) (hn : n ≤ n') : DMDerives Γ d W n' f :=
  let ⟨P, hm, hl⟩ := h
  ⟨P, hm, hl.trans hn⟩

private theorem DMDerives.weaken {fs gs : List (DMFormula V)} {d W n : ℕ}
    (h : DMDerives Γ (d + 1) W n (.or fs)) (hsub : ∀ x ∈ fs, x ∈ gs)
    (hgs : ∀ g ∈ gs, g.depth ≤ d) (hsz : 1 + (gs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n + 1) (.or gs) := by
  obtain ⟨P, hm, hl⟩ := h
  exact ⟨P.pushOr (P.proof.weaken hm hsub) hgs hsz, List.mem_cons_self, by grind⟩

private theorem DMDerives.exMid {x : DMFormula V} {fs : List (DMFormula V)} {d W : ℕ}
    (hx : x ∈ fs) (hxn : x.neg ∈ fs) (hfs : ∀ f ∈ fs, f.depth ≤ d)
    (hxW : 1 + 2 * x.subSize ≤ W) (hfsW : 1 + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W 2 (.or fs) := by
  have hxd : x.depth ≤ d := hfs x hx
  have hbase : DMDerives Γ (d + 1) W 1 (.or [x, x.neg]) :=
    ⟨BoundedSeq.nil.pushOr (DMFrege.IsProof.nil.excludedMiddle x) (by grind) (by grind),
      List.mem_cons_self, le_rfl⟩
  exact hbase.weaken (by grind) hfs hfsW

private theorem depth_le_of_mem_disjuncts {f u : DMFormula V} (hu : u ∈ f.disjuncts) :
    u.depth ≤ f.depth := by
  cases f with
  | lit _ _ | and _ => exact List.mem_singleton.mp hu ▸ le_rfl
  | or _ => exact (DMFormula.depth_lt_of_mem_or hu).le

private theorem DMDerives.mergeHead {pre post : List (DMFormula V)} {x : DMFormula V} {d W n : ℕ}
    (h : DMDerives Γ (d + 1) W n (.or (pre ++ [x] ++ post)))
    (hpre : ∀ u ∈ pre, u.depth ≤ d) (hx : x.depth ≤ d) (hpost : ∀ u ∈ post, u.depth ≤ d)
    (hW : 1 + (pre.map DMFormula.subSize).sum + x.subSize + (post.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n + 1) (.or (pre ++ x.disjuncts ++ post)) := by
  cases x with
  | lit _ _ | and _ => exact h.mono (Nat.le_succ n)
  | or xs =>
    obtain ⟨P, hm, hl⟩ := h
    exact ⟨P.pushOr (P.proof.orMerge hm) (by grind) (by grind), List.mem_cons_self, by grind⟩

private theorem DMDerives.intro_mkOr {x y : DMFormula V} {fs : List (DMFormula V)} {d W n : ℕ}
    (h : DMDerives Γ (d + 1) W n (.or (x :: y :: fs)))
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
    (hmd : (DMFormula.mkOr [x, y]).depth ≤ d) (hfs : ∀ f ∈ fs, f.depth ≤ d)
    (hW : 2 + x.subSize + y.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n + 3) (.or (DMFormula.mkOr [x, y] :: fs)) := by
  have hxsum := DMFormula.sum_subSize_disjuncts_le x
  have h1 := h.mergeHead (pre := []) (x := x) (post := y :: fs) (by grind) hxd (by grind) (by grind)
  have h2 := (by simpa [List.append_assoc] using h1 :
      DMDerives Γ (d + 1) W _ (.or (x.disjuncts ++ [y] ++ fs))).mergeHead
    (fun _ hu => (depth_le_of_mem_disjuncts hu).trans hxd) hyd hfs (by omega)
  rw [show x.disjuncts ++ y.disjuncts = DMFormula.flattenOr [x, y] by simp [DMFormula.flattenOr]]
    at h2
  have hmsz : (DMFormula.mkOr [x, y]).subSize ≤ 1 + x.subSize + y.subSize := by
    simpa [add_assoc] using DMFormula.subSize_mkOr_le [x, y]
  unfold DMFormula.mkOr at hmd hmsz ⊢
  cases hfl : DMFormula.flattenOr [x, y] with
  | nil =>
    rw [hfl, List.nil_append] at h2
    rw [hfl] at hmd
    exact h2.weaken (by grind) (by grind) (by grind)
  | cons a l =>
    rw [hfl] at h2 hmd hmsz
    cases l with
    | nil => exact h2.mono (by omega)
    | cons b l' =>
      obtain ⟨P, hm, hl⟩ := h2
      exact ⟨P.pushOr (P.proof.orUnmerge (fs₁ := []) (fs₂ := a :: b :: l') (fs₃ := fs) hm)
        (by grind) (by grind), List.mem_cons_self, by grind⟩

private theorem dm_elim_neg_disjunct {u z : DMFormula V} {fs : List (DMFormula V)} {d W : ℕ}
    (P : BoundedSeq Γ (d + 1) W) (hm : .or (u.neg :: fs) ∈ P.lines) (hz : z ∈ u.disjuncts)
    (hud : u.depth ≤ d) (hfs : ∀ f ∈ fs, f.depth ≤ d) (huW : 1 + 2 * u.subSize ≤ W)
    (hfsW : 1 + u.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    ∃ P' : BoundedSeq Γ (d + 1) W, (∀ w ∈ P.lines, w ∈ P'.lines) ∧
      P'.lines.length ≤ P.lines.length + 4 ∧ .or (z.neg :: fs) ∈ P'.lines := by
  cases u with
  | lit _ _ | and _ =>
    exact List.mem_singleton.mp hz ▸ ⟨P, fun _ h => h, Nat.le_add_right _ _, hm⟩
  | or us =>
    simp only [DMFormula.disjuncts] at hz
    have hzs : z.subSize ≤ (us.map DMFormula.subSize).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hz)
    let P1 := P.pushOr (P.proof.excludedMiddle z) (by grind) (by grind)
    let P2 := P1.pushOr (P1.proof.weaken (gs := us ++ [z.neg]) List.mem_cons_self (by grind))
      (by grind) (by grind)
    let P3 := P2.pushOr (P2.proof.orUnmerge (fs₁ := []) (fs₂ := us) (fs₃ := [z.neg])
        List.mem_cons_self) (by grind) (by grind)
    let P4 := P3.pushOr (P3.proof.cut (a := .or us) (fs := [z.neg]) (gs := fs) List.mem_cons_self
        (by grind)) (by grind) (by grind)
    exact ⟨P4, by grind, by grind, List.mem_cons_self⟩

private theorem dm_elim_neg_list {x y : DMFormula V} {fs ws : List (DMFormula V)} {d W : ℕ}
    (P0 : BoundedSeq Γ (d + 1) W) (hmx : .or (x.neg :: fs) ∈ P0.lines)
    (hmy : .or (y.neg :: fs) ∈ P0.lines) (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
    (hfs : ∀ f ∈ fs, f.depth ≤ d) (hxW : 1 + 2 * x.subSize ≤ W) (hyW : 1 + 2 * y.subSize ≤ W)
    (hxfsW : 1 + x.subSize + (fs.map DMFormula.subSize).sum ≤ W)
    (hyfsW : 1 + y.subSize + (fs.map DMFormula.subSize).sum ≤ W)
    (hws : ∀ z ∈ ws, z ∈ x.disjuncts ∨ z ∈ y.disjuncts) :
    ∃ P₁ : BoundedSeq Γ (d + 1) W, (∀ w ∈ P0.lines, w ∈ P₁.lines) ∧
      P₁.lines.length ≤ P0.lines.length + 4 * ws.length ∧
      ∀ z ∈ ws, .or (z.neg :: fs) ∈ P₁.lines := by
  induction ws with
  | nil => exact ⟨P0, fun _ h => h, by simp, fun _ h => by cases h⟩
  | cons z ws ih =>
    obtain ⟨P₁, hsub₁, hl₁, hmem₁⟩ := ih fun w hw => hws w (List.mem_cons_of_mem _ hw)
    obtain ⟨P₂, hsub₂, hl₂, hm₂⟩ := (hws z List.mem_cons_self).elim
      (fun hzx => dm_elim_neg_disjunct P₁ (hsub₁ _ hmx) hzx hxd hfs hxW hxfsW)
      (fun hzy => dm_elim_neg_disjunct P₁ (hsub₁ _ hmy) hzy hyd hfs hyW hyfsW)
    exact ⟨P₂, by grind, by grind, by grind⟩

private theorem DMDerives.intro_neg_mkOr {x y : DMFormula V} {fs : List (DMFormula V)}
    {d W n₁ n₂ : ℕ} (hxn : x.IsNormal) (hyn : y.IsNormal)
    (hx : DMDerives Γ (d + 1) W n₁ (.or (x.neg :: fs)))
    (hy : DMDerives Γ (d + 1) W n₂ (.or (y.neg :: fs)))
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
    (hmd : (DMFormula.mkOr [x, y]).depth ≤ d) (hfs : ∀ f ∈ fs, f.depth ≤ d)
    (hxW : 1 + 2 * x.subSize ≤ W) (hyW : 1 + 2 * y.subSize ≤ W)
    (hW : 2 + x.subSize + y.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n₁ + n₂ + 4 * (x.subSize + y.subSize) + 1)
      (.or ((DMFormula.mkOr [x, y]).neg :: fs)) := by
  have hmsz : (DMFormula.mkOr [x, y]).subSize ≤ 1 + x.subSize + y.subSize := by
    simpa [add_assoc] using DMFormula.subSize_mkOr_le [x, y]
  unfold DMFormula.mkOr at hmd hmsz ⊢
  cases hfl : DMFormula.flattenOr [x, y] with
  | nil =>
    rw [DMFormula.neg_or, List.map_nil]
    exact ⟨BoundedSeq.nil.pushOr (DMFrege.IsProof.nil.andIntro (gs := []) (fs := fs)
        (fun _ h => by cases h)) (by grind) (by grind), List.mem_cons_self, by grind⟩
  | cons a l =>
    rw [hfl] at hmd hmsz
    cases l with
    | nil =>
      rcases DMFormula.IsNormal.eq_of_flattenOr_pair_eq_singleton hxn hyn hfl with rfl | rfl
      · exact hx.mono (by omega)
      · exact hy.mono (by omega)
    | cons b l' =>
      rw [DMFormula.neg_or]
      obtain ⟨Px, hmx, hlx⟩ := hx
      obtain ⟨Py, hmy, hly⟩ := hy
      set zs := a :: b :: l'
      obtain ⟨P₁, -, hl₁, hmem₁⟩ := dm_elim_neg_list (Px.append Py)
        (List.mem_append_left _ hmx) (List.mem_append_right _ hmy) hxd hyd hfs hxW hyW
        (by omega) (by omega) fun z hz => by
          simpa [DMFormula.flattenOr] using (hfl ▸ hz : z ∈ DMFormula.flattenOr [x, y])
      have hlen_zs : zs.length ≤ x.subSize + y.subSize := calc
        zs.length = zs.length * 1 := (Nat.mul_one _).symm
        _ ≤ (zs.map DMFormula.subSize).sum :=
          List.length_mul_le_sum_map fun u _ => DMFormula.subSize_pos u
        _ ≤ x.subSize + y.subSize := by
          rw [show zs = DMFormula.flattenOr [x, y] from hfl.symm]
          simp only [DMFormula.flattenOr, List.append_nil, List.map_append, List.sum_append]
          exact Nat.add_le_add (DMFormula.sum_subSize_disjuncts_le x)
            (DMFormula.sum_subSize_disjuncts_le y)
      exact ⟨P₁.pushOr (P₁.proof.andIntro fun _ hg => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
          exact hmem₁ z hz) (by grind [DMFormula.neg_or]) (by grind [DMFormula.neg_or]),
        List.mem_cons_self, by grind⟩

private def dmSigned (b : Bool) (f : DMFormula V) : DMFormula V :=
  if b then f else f.neg

@[local simp, local grind =] private theorem dmSigned_true (f : DMFormula V) :
    dmSigned true f = f := rfl

@[local simp, local grind =] private theorem dmSigned_depth (b : Bool) (f : DMFormula V) :
    (dmSigned b f).depth = f.depth := by
  cases b <;> simp [dmSigned]

@[local simp, local grind =] private theorem dmSigned_subSize (b : Bool) (f : DMFormula V) :
    (dmSigned b f).subSize = f.subSize := by
  cases b <;> simp [dmSigned]

private theorem dmSigned_not_neg (b : Bool) (f : DMFormula V) :
    dmSigned (!b) f.neg = dmSigned b f := by
  cases b <;> simp [dmSigned]

private theorem DMDerives.eval_mkOr {x y : DMFormula V} {fs : List (DMFormula V)}
    {bx by_ : Bool} {d W n₁ n₂ : ℕ} (hxn : x.IsNormal) (hyn : y.IsNormal)
    (hx : DMDerives Γ (d + 1) W n₁ (.or (dmSigned bx x :: fs)))
    (hy : DMDerives Γ (d + 1) W n₂ (.or (dmSigned by_ y :: fs)))
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d)
    (hmd : (DMFormula.mkOr [x, y]).depth ≤ d) (hfs : ∀ f ∈ fs, f.depth ≤ d)
    (hxW : 1 + 2 * x.subSize ≤ W) (hyW : 1 + 2 * y.subSize ≤ W)
    (hW : 2 + x.subSize + y.subSize + (fs.map DMFormula.subSize).sum ≤ W) :
    DMDerives Γ (d + 1) W (n₁ + n₂ + 4 * (x.subSize + y.subSize) + 1)
      (.or (dmSigned (bx || by_) (DMFormula.mkOr [x, y]) :: fs)) := by
  have hpos : 1 ≤ x.subSize ∧ 1 ≤ y.subSize := ⟨DMFormula.subSize_pos x, DMFormula.subSize_pos y⟩
  cases bx with
  | true =>
    exact ((hx.weaken (gs := x :: y :: fs) (by grind) (by grind) (by grind)).intro_mkOr
      hxd hyd hmd hfs hW).mono (by omega)
  | false =>
    cases by_ with
    | true =>
      exact ((hy.weaken (gs := x :: y :: fs) (by grind) (by grind) (by grind)).intro_mkOr
        hxd hyd hmd hfs hW).mono (by omega)
    | false => exact DMDerives.intro_neg_mkOr hxn hyn hx hy hxd hyd hmd hfs hxW hyW hW

private theorem dm_eval_bin {fs : List (DMFormula V)} {d S c d_ : ℕ}
    {x y : DMFormula V} {bx by_ : Bool}
    (hfs_d : ∀ u ∈ fs, u.depth ≤ d) (hfs_s : (fs.map DMFormula.subSize).sum ≤ 3 * S)
    (hS1 : 1 ≤ S) (hx : x.IsNormal) (hy : y.IsNormal)
    (hxs : x.subSize ≤ S) (hys : y.subSize ≤ S) (hmd : (DMFormula.mkOr [x, y]).depth ≤ d)
    (hmx : x.depth ≤ d → DMDerives Γ (d + 1) (7 * S) (9 * c * S) (.or (dmSigned bx x :: fs)))
    (hmy : y.depth ≤ d → DMDerives Γ (d + 1) (7 * S) (9 * d_ * S) (.or (dmSigned by_ y :: fs))) :
    DMDerives Γ (d + 1) (7 * S) (9 * (c + d_ + 1) * S)
      (.or (dmSigned (bx || by_) (DMFormula.mkOr [x, y]) :: fs)) := by
  have hxd : x.depth ≤ d := (DMFormula.depth_le_mkOr hx List.mem_cons_self).trans hmd
  have hyd : y.depth ≤ d :=
    (DMFormula.depth_le_mkOr hy (List.mem_cons_of_mem _ List.mem_cons_self)).trans hmd
  refine (DMDerives.eval_mkOr hx hy (hmx hxd) (hmy hyd) hxd hyd hmd hfs_d (by omega) (by omega)
    (by omega)).mono ?_
  have hdist : 9 * (c + d_ + 1) * S = 9 * c * S + 9 * d_ * S + 9 * S := by ring
  omega

private theorem dm_eval_subst {σ : Fin 3 → Formula V} {val : Fin 3 → Bool}
    {fs : List (DMFormula V)} {d S : ℕ}
    (hctx : ∀ i : Fin 3, dmSigned (!val i) (Formula.toDM (σ i)) ∈ fs)
    (hfs_d : ∀ u ∈ fs, u.depth ≤ d) (hfs_s : (fs.map DMFormula.subSize).sum ≤ 3 * S)
    (P : Proposition (Fin 3)) (hPd : Formula.altDepth (P.subst σ) ≤ d)
    (hPs : (P.subst σ).size ≤ S) :
    DMDerives Γ (d + 1) (7 * S) (9 * P.size * S)
      (.or (dmSigned (P.eval val) (Formula.toDM (P.subst σ)) :: fs)) := by
  have hS1 : 1 ≤ S := (DMFormula.subSize_pos _).trans ((Formula.subSize_toDM_le _).trans hPs)
  induction P with
  | atom i =>
    have hsi : (Formula.toDM (σ i)).subSize ≤ S := (Formula.subSize_toDM_le (σ i)).trans hPs
    have hmem := hctx i
    simp only [Proposition.eval, Proposition.subst, Proposition.size, Formula.altDepth] at hPd ⊢
    refine (DMDerives.exMid (x := Formula.toDM (σ i))
      (by cases hv : val i <;> simp_all [dmSigned])
      (by cases hv : val i <;> simp_all [dmSigned])
      (by grind) (by omega) (by grind)).mono (by omega)
  | falsum =>
    refine ⟨BoundedSeq.nil.pushOr (DMFrege.IsProof.nil.andIntro (gs := []) (fs := fs)
        (fun _ h => by cases h)) (by grind) (by grind), ?_, by grind [Proposition.size]⟩
    simp only [Proposition.eval, Proposition.subst, dmSigned, Formula.toDM, DMFormula.neg_or,
      List.map_nil]
    exact List.mem_cons_self
  | or P₁ P₂ ih1 ih2 =>
    rw [subst_or, Proposition.size] at hPs
    have hs1 := Formula.subSize_toDM_le (P₁.subst σ)
    have hs2 := Formula.subSize_toDM_le (P₂.subst σ)
    exact dm_eval_bin hfs_d hfs_s hS1 (Formula.isNormal_toDM _) (Formula.isNormal_toDM _)
      (by omega) (by omega) hPd (fun h => ih1 h (by omega)) (fun h => ih2 h (by omega))
  | imp P₁ P₂ ih1 ih2 =>
    rw [subst_imp, Proposition.size] at hPs
    rw [subst_imp] at hPd ⊢
    rw [Proposition.eval_imp_bool]
    have hs1 := Formula.subSize_toDM_le (P₁.subst σ)
    have hs2 := Formula.subSize_toDM_le (P₂.subst σ)
    exact dm_eval_bin (bx := !P₁.eval val) (by_ := P₂.eval val) hfs_d hfs_s hS1
      (Formula.isNormal_toDM _).neg (Formula.isNormal_toDM _) (by grind) (by omega) hPd
      (fun h => (dmSigned_not_neg _ _).symm ▸ ih1 (by simpa [Formula.altDepth] using h) (by omega))
      (fun h => ih2 h (by omega))
  | and P₁ P₂ ih1 ih2 =>
    rw [subst_and, Proposition.size] at hPs
    have hs1 := Formula.subSize_toDM_le (P₁.subst σ)
    have hs2 := Formula.subSize_toDM_le (P₂.subst σ)
    have hmd : (DMFormula.mkOr [(Formula.toDM (P₁.subst σ)).neg,
        (Formula.toDM (P₂.subst σ)).neg]).depth ≤ d := by
      simpa [subst_and, Formula.altDepth, Formula.toDM, DMFormula.mkAnd] using hPd
    rw [Proposition.eval_and_bool,
      show (P₁.eval val && P₂.eval val) = !(!P₁.eval val || !P₂.eval val) by
        cases P₁.eval val <;> cases P₂.eval val <;> rfl,
      subst_and, Formula.toDM, DMFormula.mkAnd, List.map_cons, List.map_cons, List.map_nil,
      dmSigned_not_neg]
    exact dm_eval_bin (bx := !P₁.eval val) (by_ := !P₂.eval val) hfs_d hfs_s hS1
      (Formula.isNormal_toDM _).neg (Formula.isNormal_toDM _).neg (by grind) (by grind) hmd
      (fun h => (dmSigned_not_neg _ _).symm ▸ ih1 (by simpa [Formula.altDepth] using h) (by omega))
      (fun h => (dmSigned_not_neg _ _).symm ▸ ih2 (by simpa [Formula.altDepth] using h) (by omega))

private theorem DMDerives.cut_bool {head x : DMFormula V} {tail : List (DMFormula V)} {d W n : ℕ}
    (hhead : head.depth ≤ d) (hx : x.depth ≤ d) (htail : ∀ u ∈ tail, u.depth ≤ d)
    (hW1 : 1 + x.subSize + head.subSize + (tail.map DMFormula.subSize).sum ≤ W)
    (hW2 : 1 + 2 * (head.subSize + (tail.map DMFormula.subSize).sum) ≤ W)
    (hfalse : DMDerives Γ (d + 1) W n (.or (head :: x :: tail)))
    (htrue : DMDerives Γ (d + 1) W n (.or (head :: x.neg :: tail))) :
    DMDerives Γ (d + 1) W (2 * n + 4) (.or (head :: tail)) := by
  obtain ⟨P1, m1, hl1⟩ := hfalse.weaken (gs := x :: head :: tail) (by grind) (by grind) (by grind)
  obtain ⟨P2, m2, hl2⟩ := htrue.weaken (gs := x.neg :: head :: tail) (by grind) (by grind)
    (by grind)
  let P3 := (P1.append P2).pushOr ((P1.append P2).proof.cut (a := x) (fs := head :: tail)
      (gs := head :: tail) (List.mem_append_left _ m1) (List.mem_append_right _ m2))
    (by grind) (by grind)
  let P4 := P3.pushOr (P3.proof.weaken (gs := head :: tail) List.mem_cons_self (by grind))
    (by grind) (by grind)
  exact ⟨P4, List.mem_cons_self, by grind⟩

private theorem dm_of_isAxiom {φ : Formula V} {d : ℕ}
    (hax : IsAxiom φ) (hφd : Formula.altDepth φ ≤ d) :
    ∃ P : DepthSeq Γ (d + 1), .or [Formula.toDM φ] ∈ P.lines ∧
      DMFrege.proofSize P.lines ≤ 8192 * φ.size ^ 2 := by
  obtain ⟨P, σ, rfl, hPsize, htaut, hbd⟩ := hax.exists_schema
  set S := (P.subst σ).size
  have hS1 : 1 ≤ S := (DMFormula.subSize_pos _).trans (Formula.subSize_toDM_le _)
  have hσ (i : Fin 3) : (Formula.toDM (σ i)).subSize ≤ S ∧ (Formula.toDM (σ i)).depth ≤ d :=
    ⟨(Formula.subSize_toDM_le _).trans (hbd i).1, (hbd i).2.trans hφd⟩
  have hφs : (Formula.toDM (P.subst σ)).subSize ≤ S := Formula.subSize_toDM_le _
  have hσ0 := hσ 0
  have hσ1 := hσ 1
  have hσ2 := hσ 2
  have hleaf (b0 b1 b2 : Bool) :
      DMDerives Γ (d + 1) (7 * S) (126 * S)
        (.or [Formula.toDM (P.subst σ), dmSigned (!b2) (Formula.toDM (σ 2)),
          dmSigned (!b1) (Formula.toDM (σ 1)), dmSigned (!b0) (Formula.toDM (σ 0))]) := by
    let val : Fin 3 → Bool | 0 => b0 | 1 => b1 | 2 => b2
    have h := dm_eval_subst (Γ := Γ) (σ := σ) (val := val)
      (fs := [dmSigned (!b2) (Formula.toDM (σ 2)),
        dmSigned (!b1) (Formula.toDM (σ 1)), dmSigned (!b0) (Formula.toDM (σ 0))])
      (fun | 0 => by simp [val] | 1 => by simp [val] | 2 => by simp [val])
      (by grind) (by grind) P hφd le_rfl
    rw [htaut val] at h
    exact h.mono (Nat.mul_le_mul_right S (by omega))
  have hstep2 (b0 b1 : Bool) := DMDerives.cut_bool hφd hσ2.2 (by grind) (by grind) (by grind)
    (hleaf b0 b1 false) (hleaf b0 b1 true)
  have hstep1 (b0 : Bool) := DMDerives.cut_bool hφd hσ1.2 (by grind) (by grind) (by grind)
    (hstep2 b0 false) (hstep2 b0 true)
  obtain ⟨Q, hm, hl⟩ := DMDerives.cut_bool hφd hσ0.2 (by grind) (by grind) (by grind)
    (hstep1 false) (hstep1 true)
  refine ⟨Q.toDepthSeq, hm, (List.sum_map_le_length_mul Q.width_le).trans ?_⟩
  nlinarith

private theorem dm_unmerge_unit {pre post : List (DMFormula V)} {x : DMFormula V} {d : ℕ}
    (P : DepthSeq Γ (d + 1)) (hm : .or (pre ++ x.disjuncts ++ post) ∈ P.lines)
    (hpre : ∀ u ∈ pre, u.depth ≤ d) (hx : x.depth ≤ d) (hpost : ∀ u ∈ post, u.depth ≤ d) :
    ∃ P' : DepthSeq Γ (d + 1), (∀ w ∈ P.lines, w ∈ P'.lines) ∧
      DMFrege.proofSize P'.lines ≤ DMFrege.proofSize P.lines +
        (1 + (pre.map DMFormula.subSize).sum + x.subSize + (post.map DMFormula.subSize).sum) ∧
      .or (pre ++ [x] ++ post) ∈ P'.lines := by
  cases x with
  | lit _ _ | and _ => exact ⟨P, fun _ h => h, Nat.le_add_right _ _, hm⟩
  | or xs =>
    exact ⟨P.pushOr (P.proof.orUnmerge (fs₁ := pre) (fs₂ := xs) (fs₃ := post) hm) (by grind),
      by grind, by grind, List.mem_cons_self⟩

private theorem dm_elim_mkOr_unit {x y : DMFormula V} {d : ℕ} (P : DepthSeq Γ (d + 1))
    (hxn : x.IsNormal) (hyn : y.IsNormal) (hm : .or [DMFormula.mkOr [x, y]] ∈ P.lines)
    (hxd : x.depth ≤ d) (hyd : y.depth ≤ d) :
    ∃ P' : DepthSeq Γ (d + 1), (∀ w ∈ P.lines, w ∈ P'.lines) ∧
      DMFrege.proofSize P'.lines ≤ DMFrege.proofSize P.lines + (3 + 3 * (x.subSize + y.subSize)) ∧
      .or [x, y] ∈ P'.lines := by
  have hxdisj : ∀ u ∈ x.disjuncts, u.depth ≤ d :=
    fun _ hu => (depth_le_of_mem_disjuncts hu).trans hxd
  have hydisj : ∀ u ∈ y.disjuncts, u.depth ≤ d :=
    fun _ hu => (depth_le_of_mem_disjuncts hu).trans hyd
  have hxsum := DMFormula.sum_subSize_disjuncts_le x
  have hysum := DMFormula.sum_subSize_disjuncts_le y
  unfold DMFormula.mkOr at hm
  cases hfl : DMFormula.flattenOr [x, y] with
  | nil =>
    rw [hfl] at hm
    let P1 := P.pushOr (P.proof.orMerge (fs₁ := []) (fs₂ := []) (fs₃ := []) hm) (by grind)
    let P2 := P1.pushOr (P1.proof.weaken (gs := [x, y]) List.mem_cons_self (by grind)) (by grind)
    exact ⟨P2, by grind, by grind, List.mem_cons_self⟩
  | cons a l =>
    rw [hfl] at hm
    cases l with
    | nil =>
      have hmem := DMFormula.IsNormal.eq_of_flattenOr_pair_eq_singleton hxn hyn hfl
      exact ⟨P.pushOr (P.proof.weaken hm (by grind)) (by grind), by grind, by grind,
        List.mem_cons_self⟩
    | cons b l' =>
      have hfl_eq : a :: b :: l' = x.disjuncts ++ y.disjuncts := by
        rw [← hfl]
        simp [DMFormula.flattenOr]
      let P1 := P.pushOr (P.proof.orMerge (fs₁ := []) (fs₂ := a :: b :: l') (fs₃ := []) hm)
        (by grind)
      have hm1 : DMFormula.or ([] ++ x.disjuncts ++ y.disjuncts) ∈ P1.lines := by grind
      obtain ⟨P2, hsub2, hs2, hm2⟩ := dm_unmerge_unit P1 hm1 (by grind) hxd hydisj
      obtain ⟨P3, hsub3, hs3, hm3⟩ := dm_unmerge_unit (pre := [x]) (x := y) (post := []) P2
        (by simpa only [List.nil_append, List.append_nil] using hm2) (by grind) hyd (by grind)
      exact ⟨P3, by grind, by grind, by simpa using hm3⟩

/-- **Depth-preserving, quadratic-size `Frege → DMFrege` simulation:** every alternation-depth-`≤ d`
Hilbert `Frege` proof `L` from `Γ` translates into a `DMFrege` proof `L'` from
`Γ.map (fun γ => .or [Formula.toDM γ])` containing `.or [Formula.toDM φ]` for every `φ ∈ L`,
with every line of depth at most `d + 1` and total symbol size
`PHP.DMFrege.proofSize L' ≤ 8192 * (proofSize L) ^ 2`. -/
theorem IsProof.toDMFrege {V : Type*} {Γ L : List (Formula V)} {d : ℕ}
    (hproof : IsProof Γ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d) :
    ∃ L', PHP.DMFrege.IsProof (Γ.map fun γ => .or [Formula.toDM γ]) L' ∧
      (∀ φ ∈ L, .or [Formula.toDM φ] ∈ L') ∧
      (∀ f ∈ L', f.depth ≤ d + 1) ∧
      PHP.DMFrege.proofSize L' ≤ 8192 * (proofSize L) ^ 2 := by
  suffices ∃ P : DepthSeq (Γ.map fun γ => .or [Formula.toDM γ]) (d + 1),
      (∀ φ ∈ L, .or [Formula.toDM φ] ∈ P.lines) ∧
      PHP.DMFrege.proofSize P.lines ≤ 8192 * (proofSize L) ^ 2 by
    obtain ⟨P, hmem, hsz⟩ := this
    exact ⟨P.lines, P.proof, hmem, P.depth_le, hsz⟩
  induction hproof with
  | nil => exact ⟨⟨[], .nil, fun _ h => by cases h⟩, by simp, by simp [DMFrege.proofSize_nil]⟩
  | @hyp L₀ φ _ hγ ih =>
    have hφd : Formula.altDepth φ ≤ d := hdepth φ List.mem_cons_self
    obtain ⟨P, hmem', hsz'⟩ := ih (by grind)
    have hφs := Formula.subSize_toDM_le φ
    have hφpos : 1 ≤ φ.size := (DMFormula.subSize_pos _).trans hφs
    refine ⟨P.pushOr (P.proof.hyp (List.mem_map_of_mem hγ)) (by grind [Formula.altDepth]),
      by grind, ?_⟩
    simp only [DepthSeq.lines_pushOr, proofSize_cons, DMFrege.proofSize_cons, DMFormula.subSize_or,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_sq]
    nlinarith
  | @ax L₀ φ _ hax ih =>
    obtain ⟨P, hmem', hsz'⟩ := ih (by grind)
    obtain ⟨Pax, hmax, hsax⟩ := dm_of_isAxiom (Γ := Γ.map fun γ => .or [Formula.toDM γ])
      hax (hdepth φ List.mem_cons_self)
    refine ⟨Pax.append P, by grind, ?_⟩
    simp only [DepthSeq.lines_append, proofSize_cons, DMFrege.proofSize_append, add_sq]
    omega
  | @mp L₀ A B _ hA hAB ih =>
    have hAd : Formula.altDepth A ≤ d := hdepth A (List.mem_cons_of_mem _ hA)
    have hBd : Formula.altDepth B ≤ d := hdepth B List.mem_cons_self
    obtain ⟨P, hmem', hsz'⟩ := ih (by grind)
    obtain ⟨P₁, hsub₁, hs₁, m1⟩ := dm_elim_mkOr_unit P (Formula.isNormal_toDM A).neg
      (Formula.isNormal_toDM B) (hmem' (.imp A B) hAB) (by simpa [Formula.altDepth] using hAd) hBd
    have hAs := Formula.subSize_toDM_le A
    have hBs := Formula.subSize_toDM_le B
    have hBpos : 1 ≤ B.size := (DMFormula.subSize_pos _).trans hBs
    have hAle : A.size ≤ proofSize L₀ := List.le_sum_of_mem (List.mem_map_of_mem hA)
    refine ⟨P₁.pushOr (P₁.proof.cut (a := Formula.toDM A) (fs := []) (gs := [Formula.toDM B])
        (hsub₁ _ (hmem' A hA)) m1) (by grind [Formula.altDepth]), by grind, ?_⟩
    simp only [DepthSeq.lines_pushOr, proofSize_cons, DMFrege.proofSize_cons, List.nil_append,
      DMFormula.subSize_or, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      DMFormula.subSize_neg, add_zero, add_sq] at hs₁ ⊢
    nlinarith

private theorem dmFrege_replaceHyps {V : Type*} {Γ Δ M : List (DMFormula V)} {d B : ℕ}
    (hM : PHP.DMFrege.IsProof Δ M) (hdepM : ∀ f ∈ M, f.depth ≤ d)
    (hδ : ∀ δ ∈ Δ, δ ∈ M → ∃ P : DepthSeq Γ d, δ ∈ P.lines ∧ DMFrege.proofSize P.lines ≤ B) :
    ∃ Q : DepthSeq Γ d, (∀ f ∈ M, f ∈ Q.lines) ∧
      DMFrege.proofSize Q.lines ≤ (B + 1) * DMFrege.proofSize M := by
  let Inv (M₀ : List (DMFormula V)) : Prop :=
    (∀ f ∈ M₀, f.depth ≤ d) →
    (∀ δ ∈ Δ, δ ∈ M₀ → ∃ P : DepthSeq Γ d, δ ∈ P.lines ∧ DMFrege.proofSize P.lines ≤ B) →
    ∃ Q : DepthSeq Γ d, (∀ f ∈ M₀, f ∈ Q.lines) ∧
      DMFrege.proofSize Q.lines ≤ (B + 1) * DMFrege.proofSize M₀
  have stepCons {a : DMFormula V} {M₀ : List (DMFormula V)} (ih : Inv M₀)
      (hstep : ∀ Q : DepthSeq Γ d, (∀ f ∈ M₀, f ∈ Q.lines) → PHP.DMFrege.IsProof Γ (a :: Q.lines)) :
      Inv (a :: M₀) := fun hdep hδ' => by
    obtain ⟨Q, hsub₀, hsz₀⟩ := ih (by grind) (by grind)
    refine ⟨Q.push (hstep Q hsub₀) (hdep a List.mem_cons_self), by grind, ?_⟩
    simp only [DepthSeq.lines_push, DMFrege.proofSize_cons]
    nlinarith
  suffices Inv M from this hdepM hδ
  clear hdepM hδ
  induction hM with
  | nil =>
    exact fun _ _ => ⟨⟨[], .nil, fun _ h => by cases h⟩, by simp, by simp [DMFrege.proofSize_nil]⟩
  | @hyp M₀ δ _ hmem ih =>
    intro hdepM hδ
    obtain ⟨Q, hsub₀, hsz₀⟩ := ih (by grind) (by grind)
    obtain ⟨P, hδP, hszP⟩ := hδ δ hmem List.mem_cons_self
    have hδpos : 1 ≤ δ.subSize := DMFormula.subSize_pos δ
    refine ⟨P.append Q, by grind, ?_⟩
    simp only [DepthSeq.lines_append, DMFrege.proofSize_append, DMFrege.proofSize_cons]
    nlinarith
  | excludedMiddle g _ ih => exact stepCons ih fun Q _ => Q.proof.excludedMiddle g
  | weaken _ hm hsub ih => exact stepCons ih fun Q hs => Q.proof.weaken (hs _ hm) hsub
  | orMerge _ hm ih => exact stepCons ih fun Q hs => Q.proof.orMerge (hs _ hm)
  | orUnmerge _ hm ih => exact stepCons ih fun Q hs => Q.proof.orUnmerge (hs _ hm)
  | andIntro _ hprem ih =>
    exact stepCons ih fun Q hs => Q.proof.andIntro fun g hg => hs _ (hprem g hg)
  | cut _ h1 h2 ih => exact stepCons ih fun Q hs => Q.proof.cut (hs _ h1) (hs _ h2)

private theorem dm_ofClause_to_toDM {V : Type*} [DecidableEq V] {Γ : CNF V} {c : Clause V}
    {d W : ℕ} (hc : c ∈ Γ) (hw : c.length ≤ W)
    (hdep : (DMFormula.or [Formula.toDM (Clause.toFormula c)]).depth ≤ d + 1) :
    ∃ P : DepthSeq (Γ.map DMFormula.ofClause) (d + 1),
      .or [Formula.toDM (Clause.toFormula c)] ∈ P.lines ∧
      DMFrege.proofSize P.lines ≤ 4 * (W + 1) := by
  have hdisj := Formula.disjuncts_toDM_clause c
  have hsub_lit : ∀ x ∈ c.map (fun l => DMFormula.lit l.1 l.2),
      x ∈ c.dedup.map (fun l => DMFormula.lit l.1 l.2) := fun _ hx =>
    let ⟨_, hl, hEq⟩ := List.mem_map.mp hx
    hEq ▸ List.mem_map_of_mem (List.mem_dedup.mpr hl)
  have hsz_lits (ls : List (Literal V)) :
      ((ls.map fun l => DMFormula.lit l.1 l.2).map DMFormula.subSize).sum = ls.length := by
    simp [List.map_map, Function.comp_def, List.map_const']
  have hdedup_le : c.dedup.length ≤ c.length := (List.dedup_sublist c).length_le
  let P0 : DepthSeq (Γ.map DMFormula.ofClause) (d + 1) :=
    ⟨[DMFormula.ofClause c], DMFrege.IsProof.nil.hyp (List.mem_map_of_mem hc),
      List.forall_mem_cons.mpr ⟨(DMFormula.depth_ofClause_le c).trans (by omega),
        fun _ h => by cases h⟩⟩
  have hP0sz : DMFrege.proofSize P0.lines = 1 + c.length := by
    simp only [P0, DMFrege.proofSize_cons, DMFrege.proofSize_nil, DMFormula.ofClause,
      DMFormula.subSize_or, hsz_lits, add_zero]
  cases hf : Formula.toDM (Clause.toFormula c) with
  | lit v pos =>
    rw [hf] at hdisj hdep
    simp only [DMFormula.disjuncts] at hdisj
    refine ⟨P0.push (P0.proof.weaken List.mem_cons_self fun x hx => hdisj ▸ hsub_lit x hx) hdep,
      List.mem_cons_self, by grind [DMFormula.subSize_lit]⟩
  | and gs =>
    rw [hf] at hdisj
    obtain ⟨_, -, hEq⟩ := List.mem_map.mp
      (hdisj ▸ List.mem_cons_self : DMFormula.and gs ∈ c.dedup.map fun l => .lit l.1 l.2)
    cases hEq
  | or ds =>
    rw [hf] at hdisj hdep
    simp only [DMFormula.disjuncts] at hdisj
    subst hdisj
    let ds' := c.dedup.map fun l => DMFormula.lit l.1 l.2
    let P1 := P0.pushOr (P0.proof.weaken List.mem_cons_self hsub_lit)
      (by grind [DMFormula.depth_lit])
    let P2 := P1.push (P1.proof.orUnmerge (fs₁ := []) (fs₂ := ds') (fs₃ := []) (by grind))
      (by simpa using hdep)
    have hdl := hsz_lits c.dedup
    exact ⟨P2, by grind, by grind⟩

/-- **Depth-preserving, quadratic-size `Frege → DMFrege` simulation on bounded-width CNF
refutations:** given a depth-`≤ d` Hilbert `Frege` refutation `L` of `Γ.map Clause.toFormula`
where every clause of `Γ` has length at most `W`, produces a depth-`≤ d + 1` `DMFrege` refutation
`L'` of `Γ.map DMFormula.ofClause` with
`PHP.DMFrege.proofSize L' ≤ 65536 * (W + 1) * (proofSize L) ^ 2`.
The width bound `hw` is necessary because `Clause.toFormula` deduplicates repeated literals while
`DMFormula.ofClause` keeps every occurrence in `c`. -/
theorem IsProof.toDMFrege_of_cnf {V : Type*} [DecidableEq V] {Γ : CNF V}
    {L : List (Formula V)} {d W : ℕ}
    (hproof : IsProof (Γ.map Clause.toFormula) L)
    (hbot : (⊥ : Formula V) ∈ L)
    (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hw : ∀ c ∈ Γ, c.length ≤ W) :
    ∃ L', PHP.DMFrege.IsProof (Γ.map PHP.DMFormula.ofClause) L' ∧
      .or [] ∈ L' ∧ (∀ f ∈ L', f.depth ≤ d + 1) ∧
      PHP.DMFrege.proofSize L' ≤ 65536 * (W + 1) * (proofSize L) ^ 2 := by
  obtain ⟨M, hM, hmemM, hdepM, hszM⟩ := hproof.toDMFrege hdepth
  obtain ⟨Q, hsubQ, hszQ⟩ := dmFrege_replaceHyps hM hdepM fun _ hδ hδM => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hδ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
    exact dm_ofClause_to_toDM hc (hw c hc) (hdepM _ hδM)
  have hLpos : 1 ≤ proofSize L := by
    simpa [proofSize, Formula.size_bot] using
      List.le_sum_of_mem (List.mem_map_of_mem (f := Proposition.size) hbot)
  let Q' := Q.pushOr (Q.proof.orMerge (fs₁ := []) (fs₂ := []) (fs₃ := []) (hsubQ _ (hmemM ⊥ hbot)))
    (by grind)
  refine ⟨Q'.lines, Q'.proof, List.mem_cons_self, Q'.depth_le, ?_⟩
  have hQ' : DMFrege.proofSize Q'.lines = 1 + DMFrege.proofSize Q.lines := by grind
  nlinarith

end Builders

end Cslib.Logic.PL.Frege
