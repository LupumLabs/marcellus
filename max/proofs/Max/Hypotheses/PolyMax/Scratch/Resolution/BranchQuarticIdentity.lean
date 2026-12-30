import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticOrder

/-! # Eight values recover a mixed quartic contraction

The signed polarization identity works without selecting a maximizing
direction, including for the zero form. Multiplying by the Taylor factor
six gives an operator loss of 64 relative to the scalar maximum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticIdentity

open BranchQuarticTensor BranchQuarticLine

set_option autoImplicit false
noncomputable section

variable {n : ℕ} (u : Fin n → Space) (b : Fin n → ℝ)
variable {v w x y : Space} {A : ℝ}

def even (v w : Space) := quart u b (v + w) + quart u b (v - w)

theorem average (v w : Space) :
    even u b v w = 2*quart u b v + 2*quart u b w + 12*form u b v v w w := by
  have p := line u b v w 1 1
  have m := line u b v w 1 (-1)
  rw [one_smul,one_smul] at p
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at m
  rw [even,p,m]
  ring

theorem difference (v x y : Space) :
    even u b v (x+y) - even u b v (x-y) =
      2*quart u b (x+y) - 2*quart u b (x-y) + 48*form u b v v x y := by
  have p := pair u b v v x y 1 1
  have m := pair u b v v x y 1 (-1)
  rw [one_smul,one_smul] at p
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at m
  rw [average,average,p,m]
  ring

theorem polarization (v w x y : Space) :
    even u b (v+w) (x+y) - even u b (v+w) (x-y) -
      (even u b (v-w) (x+y) - even u b (v-w) (x-y)) = 192 * form u b v w x y := by
  have eq (s t : ℝ) : form u b (s • v + t • w) (s • v + t • w) x y =
      s^2 * form u b v v x y + 2*s*t * form u b v w x y + t^2 * form u b w w x y := by
    simp only [mix₁,mix₂,swap₁ u b w v]
    ring
  have p := eq 1 1
  have m := eq 1 (-1)
  rw [one_smul,one_smul] at p
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at m
  rw [difference,difference,p,m]
  ring

theorem contraction (nn : 0 ≤ A) (bound : ∀ z, |quart u b z| ≤ A * ‖z‖^4)
    (nv : ‖v‖ ≤ 1) (nw : ‖w‖ ≤ 1) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) :
    6 * |form u b v w x y| ≤ 64 * A := by
  have single (z) (hz : ‖z‖ ≤ 4) : |quart u b z| ≤ A*4^4 :=
    (bound z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 4) nn)
  have dbl (s t) (hs : ‖s‖ ≤ 2) (ht : ‖t‖ ≤ 2) : |even u b s t| ≤ 512*A := by
    unfold even
    refine (abs_add_le ..).trans ?_
    have hp := single (s+t) ((norm_add_le ..).trans (by linarith only [hs,ht]))
    have hm := single (s-t) ((norm_sub_le ..).trans (by linarith only [hs,ht]))
    linarith only [hp,hm]
  have vp : ‖v+w‖ ≤ 2 := (norm_add_le ..).trans (by linarith)
  have vm : ‖v-w‖ ≤ 2 := (norm_sub_le ..).trans (by linarith)
  have xp : ‖x+y‖ ≤ 2 := (norm_add_le ..).trans (by linarith)
  have xm : ‖x-y‖ ≤ 2 := (norm_sub_le ..).trans (by linarith)
  have h := polarization u b v w x y
  have a := abs_le.mp (dbl _ _ vp xp)
  have d := abs_le.mp (dbl _ _ vp xm)
  have e := abs_le.mp (dbl _ _ vm xp)
  have f := abs_le.mp (dbl _ _ vm xm)
  rcases le_total 0 (form u b v w x y) with pos|neg
  · rw [abs_of_nonneg pos]
    linarith only [a,d,e,f,h]
  rw [abs_of_nonpos neg]
  linarith only [a,d,e,f,h]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticIdentity
