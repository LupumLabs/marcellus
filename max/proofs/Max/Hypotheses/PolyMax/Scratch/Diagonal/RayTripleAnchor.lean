import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleData
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalFrame

/-! # Both nearest cones see the triples at almost constant distances

The two triples are perpendicular to the line of the nearest pair.
Consequently each far radius differs from two by at most δ², and
each far distance to the anchor differs from √5 by at most δ².
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleAnchor

open RayTripleData RayRationalFrame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {δ : ℝ} {i j : Fin 8} {f : Chart 8}

theorem nearest (h : ∀ j, dist 0 (p δ i) ≤ dist 0 (p δ j)) : i = 0 ∨ i = 1 := by
  have test := h 0
  rw [distance,distance] at test
  have high := positive δ
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | (simp [r] at test <;> linarith)

theorem cone (fit : Fits (p δ) f 0) : f.1 = 0 ∨ f.1 = 1 := nearest fit.near

theorem radius (δ : ℝ) (hj : 2 ≤ j.val) : 4 ≤ r δ j ^ 2 ∧ r δ j ^ 2 ≤ 4 + δ^2 := by
  fin_cases j <;> norm_num at hj
  all_goals norm_num [r,square]; nlinarith [sq_nonneg δ]

theorem near_radius (δ : ℝ) (hj : 2 ≤ j.val) :
    0 ≤ r δ j - 2 ∧ r δ j - 2 ≤ δ^2 := by
  obtain ⟨lo,hi⟩ := radius δ hj
  have pos : 1 ≤ r δ j := (lower ..).trans_eq (distance δ j)
  constructor <;> nlinarith [sq_nonneg (r δ j-2)]

theorem dist_sq (near : i = 0 ∨ i = 1) (hj : 2 ≤ j.val) :
    dist (p δ i) (p δ j)^2 = r δ j^2+1 := by
  have perp : ⟪p δ i,p δ j⟫ = 0 := by
    rcases near with rfl|rfl <;> fin_cases j <;> norm_num at hj
    all_goals norm_num [p,v,a,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  rw [dist_eq_norm,norm_sub_sq_real,← dist_zero_left,← dist_zero_left (p δ j),
    distance,distance,perp]
  rcases near with rfl|rfl <;> norm_num [r] <;> ring

theorem near_anchor (near : i = 0 ∨ i = 1) (hj : 2 ≤ j.val) :
    0 ≤ dist (p δ i) (p δ j) - Real.sqrt 5 ∧
      dist (p δ i) (p δ j) - Real.sqrt 5 ≤ δ^2 := by
  have eq := dist_sq (δ := δ) near hj
  obtain ⟨lo,hi⟩ := radius δ hj
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have high : 1 ≤ Real.sqrt 5 := le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
  have low : Real.sqrt 5 ≤ dist (p δ i) (p δ j) :=
    le_of_sq_le_sq (by linarith) dist_nonneg
  exact ⟨sub_nonneg.mpr low,by nlinarith⟩

theorem upper (small : δ ≤ 1/8) (dp : 0 < δ) (i : Fin 8) : dist 0 (p δ i) ≤ 3 := by
  have e : R δ ≤ 3 := le_of_sq_le_sq (by rw [square]; nlinarith) (by norm_num)
  rw [distance]
  fin_cases i <;> norm_num [r] <;> exact e

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleAnchor
