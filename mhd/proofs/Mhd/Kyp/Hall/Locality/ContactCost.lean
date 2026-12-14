import Mhd.Kyp.Hall.Locality.ContactLift

/-!
# Harmonic cost as two evaluations and two squares

At zero cost all four nonnegative terms vanish. The two squares determine
the entries in positions 02 and 13 once position 23 is fixed.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

open FirstMode

variable {s t g k u p w e : ℝ}

def left (s k u p w e y : ℝ) :=
  2*s*p-2*u-p^2-5*k*s^2/7 + 2*y*(p+s*e-w-p*e) + y^2*first s k e

def right (s k u p w e t : ℝ) :=
  2*u-w^2-5*k*s^2/7 + 2*t*(p-s*u-w-e*w) + t^2*(k*s^2-2*s*p-2*e-e^2)

private theorem eval_nonneg {a b c : ℝ} (h : NonnegPair a b c) (x : ℝ) :
    0 ≤ a + 2*x*b + x^2*c := by
  rcases h.2.1.eq_or_lt with hc|hc
  · have hb : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa [← hc] using h.2.2)
      (sq_nonneg _))
    simpa [hb,← hc] using h.1
  apply nonneg_of_mul_nonneg_right _ hc
  linarith only [sq_nonneg (b+x*c),h.2.2]

theorem evaluations (h : valid s k u p w e) (t y : ℝ) :
    0 ≤ left s k u p w e y ∧ 0 ≤ right s k u p w e t :=
  ⟨eval_nonneg h.1 y,eval_nonneg h.2 t⟩

theorem cost_split (hg : 0 < g) (s t u p w e y : ℝ) :
    let k := 2/(7*g)
    5*k/7*cost s t g y =
      (1-s*t)*left s k u p w e y + right s k u p w e t +
        (1-s*t)*(p-edge02 s t y e)^2 + (w-edge13 s t y e)^2 := by
  dsimp only
  unfold left first right edge02 edge13 cost
  field_simp
  ring

theorem cost_nonneg (hg : 0 < g) (ht : s*t < 1) (h : valid s (2/(7*g)) u p w e)
    (y : ℝ) : 0 ≤ cost s t g y := by
  obtain ⟨ha,hb⟩ := evaluations h t y
  have hq := sub_pos.mpr ht
  apply nonneg_of_mul_nonneg_right _ (show 0 < 5*(2/(7*g))/7 by positivity)
  rw [cost_split hg]
  positivity

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
