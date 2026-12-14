import Mhd.Kyp.Hall.Contact.Data

/-! Enclose both endpoints of every divided difference used in the proof. -/

namespace Mhd.HallContrast.Continuation

open Mhd.Certificates Term

noncomputable def direction : Input :=
  ![center 0, center 1, center 2, center 3, center 4, center 5, center 6, -2/3]

noncomputable def axis (j : Fin 7) : Input :=
  fun i => if i = j.castSucc then 1 else 0

noncomputable def trial (A : SplitContact) (δ : ℝ) (v : Vec) : Input :=
  input (design A δ v) (A.contrast - δ) (δ * v 6)

theorem center_mem : InBox center := by
  intro i
  simp
  norm_num

theorem endpoint_mem (A : SplitContact) (ha : A.Enclosure) :
    Contains endpointBox (input A.design A.contrast 0) := by
  obtain ⟨x,y,j,h,z,l,r⟩ := base_bounds A ha
  intro i
  fin_cases i <;> constructor <;>
    norm_num [endpointBox, input, SplitContact.design, A.ratio_contrast, Band.pt,
      Matrix.cons_val, Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals constructor <;> linarith only [x.lo,x.hi,y.lo,y.hi,j.lo,j.hi,h.lo,h.hi,
    z.lo,z.hi,l.lo,l.hi,r.lo,r.hi]

theorem point_mem (A : SplitContact) (ha : A.Enclosure) (δ : ℝ) (hd : 0 < δ)
    (hu : δ ≤ 0.0001) (v : Vec) (hv : InBox v) :
    Contains pointBox (trial A δ v) := by
  obtain ⟨x,y,j,h,z,l,e,r⟩ := point_bounds A ha δ hd hu v hv
  intro i
  fin_cases i <;> constructor <;>
    norm_num [pointBox, trial, input, Matrix.cons_val, Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals constructor <;> linarith only [x.lo,x.hi,y.lo,y.hi,j.lo,j.hi,h.lo,h.hi,
    z.lo,z.hi,l.lo,l.hi,e.lo,e.hi,r.lo,r.hi]

theorem direction_mem : Contains centerBox direction := by
  intro i
  fin_cases i <;> constructor <;>
    norm_num [centerBox, direction, center, Band.pt, Matrix.cons_val, Matrix.cons_val_zero',
      Matrix.cons_val_succ']
  all_goals constructor <;> norm_num <;> exact le_rfl

theorem axis_mem (j : Fin 7) : Contains (axisBox j) (axis j) := by
  intro i
  unfold axisBox axis
  split
  · exact Band.one
  · exact Band.zero

theorem trial_center (A : SplitContact) (δ : ℝ) (i : Fin 8) :
    trial A δ center i - input A.design A.contrast 0 i = δ * direction i := by
  fin_cases i <;>
    simp only [trial, input, design, SplitContact.design, direction, ratio,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.isValue] <;> ring

theorem trial_pair (A : SplitContact) (δ : ℝ) (v w : Vec) (i : Fin 8) :
    trial A δ v i - trial A δ w i = δ * ∑ j, axis j i * (v - w) j := by
  fin_cases i <;>
    norm_num [trial, input, design, axis, Fin.sum_univ_seven, Matrix.cons_val,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff] <;> ring

end Mhd.HallContrast.Continuation
