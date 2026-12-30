import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPlane

/-! # Bounding every normalized fourth-order contraction

Two polarizations after an even difference bound all contractions
by 12 on unit inputs. Only the absolute peak bound enters. This keeps
the width charged to the axial coordinate independent of the original
response strength.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPolar

open BranchQuarticTensor BranchQuarticLine BranchQuarticPeak

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {u : Fin n → Space} {b : Fin n → ℝ} {v w x y : Space}

private theorem paired (h : Peak u b) (nv : ‖v‖ ≤ 2) (nw : ‖w‖ ≤ 2) :
    |form u b v v w w| ≤ 48 := by
  have hp : ‖v+w‖ ≤ 4 := (norm_add_le ..).trans (by linarith)
  have hm : ‖v-w‖ ≤ 4 := (norm_sub_le ..).trans (by linarith)
  have a := abs_le.mp ((h.bound _).trans (pow_le_pow_left₀ (norm_nonneg _) hp _))
  have d := abs_le.mp ((h.bound _).trans (pow_le_pow_left₀ (norm_nonneg _) hm _))
  have c := abs_le.mp ((h.bound _).trans (pow_le_pow_left₀ (norm_nonneg _) nv _))
  have e := abs_le.mp ((h.bound _).trans (pow_le_pow_left₀ (norm_nonneg _) nw _))
  have p := line u b v w 1 1
  have m := line u b v w 1 (-1)
  rw [one_smul,one_smul] at p
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at m
  apply abs_le.mpr
  constructor <;> linarith

private theorem mixed (h : Peak u b) (nv : ‖v‖ ≤ 2) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) :
    |form u b v v x y| ≤ 24 := by
  have hp : ‖x+y‖ ≤ 2 := (norm_add_le ..).trans (by linarith)
  have hm : ‖x-y‖ ≤ 2 := (norm_sub_le ..).trans (by linarith)
  have a := abs_le.mp (paired h nv hp)
  have d := abs_le.mp (paired h nv hm)
  have p := pair u b v v x y 1 1
  have m := pair u b v v x y 1 (-1)
  rw [one_smul,one_smul] at p
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at m
  apply abs_le.mpr
  constructor <;> linarith only [a,d,p,m]

theorem bound (h : Peak u b) (nv : ‖v‖ ≤ 1) (nw : ‖w‖ ≤ 1)
    (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) : |form u b v w x y| ≤ 12 := by
  have hp : ‖v+w‖ ≤ 2 := (norm_add_le ..).trans (by linarith)
  have hm : ‖v-w‖ ≤ 2 := (norm_sub_le ..).trans (by linarith)
  have a := abs_le.mp (mixed h hp nx ny)
  have d := abs_le.mp (mixed h hm nx ny)
  have eq (s t : ℝ) : form u b (s • v + t • w) (s • v + t • w) x y =
      s^2 * form u b v v x y + 2*s*t * form u b v w x y + t^2 * form u b w w x y := by
    simp only [mix₁,mix₂,swap₁ u b w v]
    ring
  have p := eq 1 1
  have m := eq 1 (-1)
  rw [one_smul,one_smul] at p
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at m
  apply abs_le.mpr
  constructor <;> linarith only [a,d,p,m]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticPolar
