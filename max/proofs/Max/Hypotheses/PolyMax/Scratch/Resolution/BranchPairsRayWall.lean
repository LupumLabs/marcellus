import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRegion

/-! # Quantitative confinement between the two negative levels

Inside the moving slab a positive-cone field cannot touch either
plane. Its full norm and the distance to the axis are bounded by
a common constant times 2t^m h^(2m+1), uniformly up to the fixed
outer wall. That bound also excludes the spherical boundary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWall

open BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsDirections
open BranchPairsData BranchPairsChart BranchPairsRayJet BranchPairsRayCone BranchPairsRayRegion
open BranchPairsRayFaces
open BranchPairsScale (size)
open Set Metric

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L}
  {t h r δ M : ℝ} {a : Data (N m)}

def width (C : Model u L) (M δ : ℝ) :=
  max (5*M+δ) (cost C*(2*(5*M+δ)+δ))

theorem make (C : Model u L) (mp : 0 < m) (good : Good u)
    (hp : 0 < h) (tp : 0 < t) (dp : 0 < δ)
    (off : ∀ y ∈ region m h r, ∀ i, y ≠ a.1 i)
    (near : cost C * dist a (data u (t,h)) ≤ δ*size m t h/8)
    (jet : ∀ y ∈ region m h r,
      ‖evaluate a y - evaluate (data u (t,h)) (axial y • Z) - J u (side y)‖ ≤
        ‖side y‖ / (64 * cost C) + cost C * dist a (data u (t,h)))
    (low : ∀ z, z = left m h ∨ z = right m h →
      BranchPairsScale.axial m t h z < -(δ*size m t h))
    (high : ∀ z, |z| ≤ (2*(m:ℝ)+1) * h → |BranchPairsScale.axial m t h z| < size m t h * M)
    (thin : width C M δ * size m t h < h) (fit : (2*(m:ℝ)+2) * h < r) :
    Wall a h r (width C M δ * size m t h) := by
  refine ⟨off,?_⟩
  intro y hy up
  let f := BranchPairsScale.axial m t h (axial y)
  let s := size m t h
  have pos : 0 < s := BranchPairsMargin.positive m tp hp
  have weight : 0 < δ*s := mul_pos dp pos
  have err : ‖evaluate a y - f • Z - J u (side y)‖ ≤ ‖side y‖ / (64 * cost C) + δ*s/8 := by
    have eq : evaluate (data u (t,h)) (axial y • Z) = f • Z :=
      BranchPairsAxis.actual good tp.le h _
    rw [← eq]
    exact (jet y hy).trans (add_le_add le_rfl near)
  obtain ⟨forced,tight⟩ := estimate C mp good weight.le up err
  have miss (e : axial y = left m h ∨ axial y = right m h) : False := by
    have neg : f < -(δ*s) := low _ e
    linarith only [forced,neg,weight,norm_nonneg (evaluate a y)]
  have range : |axial y| ≤ (2*(m:ℝ)+1) * h := length hp _ hy.2
  have small : f ≤ s * M := (le_abs_self _).trans (high _ range).le
  have paid : ‖evaluate a y‖ ≤ (5*M+δ)*s := by linarith only [forced,small]
  have cheap : ‖side y‖ ≤ width C M δ*s := by
    refine tight.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right ..) pos.le))
    rw [mul_assoc (cost C)]
    exact mul_le_mul_of_nonneg_left (by linarith only [paid]) (positive C).le
  have room : ‖y‖ ≤ (2*(m:ℝ)+2) * h := by
    have d := norm_le_norm_sub_add y (axial y • Z)
    rw [norm_smul,Real.norm_eq_abs,BranchSixData.norm_Z,mul_one] at d
    change ‖y‖ ≤ ‖side y‖ + |axial y| at d
    linarith only [d,range,cheap.trans_lt thin]
  exact ⟨inside (room.trans_lt fit)
      (hy.2.1.lt_of_ne fun eq => miss (Or.inl eq.symm))
      (hy.2.2.lt_of_ne fun eq => miss (Or.inr eq)),
    paid.trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le),cheap,room⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWall
