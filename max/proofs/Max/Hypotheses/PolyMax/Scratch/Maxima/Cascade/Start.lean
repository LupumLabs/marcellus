import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Seed
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Growth

/-! # Starting with one positive site

Write r = 9/10. Two axial observations at r² and r⁻² see the same
ratio of source strengths when d = (1+r+r²)/r. The nearer observation
is a saddle with the required curvature gap and the farther one is a
planar maximum. The observations are on the side opposite the source.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Start

open Electrostatics Challenge Offplane Scale Limit Types Frame Seed Retain Growth Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space}

def nearY : ℝ := 81/100
def farY : ℝ := 100/81
def depth : ℝ := 271/90
def rad : ℝ := Real.sqrt (1+nearY^2)
def left : ℝ := -rad^3/2
def right : ℝ := nearY * (nearY + depth)^2

def p (u w : Space) := site u w depth
def q := strength left right

theorem radius : 0 < rad ∧ rad^2 = 1+nearY^2 :=
  ⟨Real.sqrt_pos.mpr (by positivity),Real.sq_sqrt (by positivity)⟩

theorem signs : left < 0 ∧ 0 < right := by
  have rp := radius.1
  exact ⟨div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num),
    by norm_num [right,nearY,depth]⟩

theorem near (h : Axes u w v) : 0 < ⟪w,nearY • w⟫ ∧ Saddle (p u w) q (nearY • w) := by
  have rp := radius.1
  have sa : left / rad^3 = -1/2 := by unfold left; field_simp
  obtain ⟨root,wt,det⟩ := observation (d := depth) (y := nearY)
    (B := right) (b := nearY/(nearY+depth)) h
    (by norm_num [nearY,depth]) rp radius.2 sa
    (by norm_num [right,nearY,depth]) (by norm_num [nearY,depth])
  refine ⟨by norm_num [real_inner_smul_right,h.second,nearY],root,?_⟩
  rw [p,q,wt,det]
  norm_num [Types.Small,horiz,vert,nearY,depth]

theorem far (h : Axes u w v) : High (p u w) q v w (farY • w) := by
  obtain ⟨rp,rs⟩ := radius
  have yp : 0 < nearY := by norm_num [nearY]
  have sq : (rad/nearY)^2 = 1+farY^2 := by rw [div_pow,rs]; norm_num [nearY,farY]
  have sa : left / (rad/nearY)^3 = -nearY^3/2 := by unfold left; field_simp
  obtain ⟨root,wt,det⟩ := observation (d := depth) (y := farY)
    (B := right) (b := nearY^3*farY/(farY+depth)) h
    (by norm_num [farY,depth]) (div_pos rp yp) sq sa
    (by norm_num [right,nearY,farY,depth]) (by norm_num [nearY,farY,depth])
  refine ⟨by norm_num [real_inner_smul_right,h.second,farY],
    (maximum_iff h.third (flat h depth)).mpr ⟨root,?_,?_⟩⟩
  · rw [q,wt]
    norm_num [nearY,farY,depth]
  rw [q,det]
  norm_num [horiz,vert,nearY,farY,depth]

theorem bound (h : Axes u w v) : Stock (p u w) q v w 0 := by
  have empty (P : Space → Prop) : Plenty 0 P :=
    ⟨Fin.elim0,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  exact ⟨⟨fun _ => farY • w,fun {_ _} _ => Fin.ext (by omega),fun _ => far h⟩,
    empty _,empty _,_,near h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Start
