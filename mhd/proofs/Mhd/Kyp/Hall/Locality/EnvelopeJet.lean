import Mhd.Kyp.Hall.Locality.QuarticRate

/-!
# Certifying approximate contact

The trial frequency need not be stationary. A positive discriminant
margin there suffices to certify a global upper budget.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

/-- Normalized squared rate through order nine, in v = s/√21. -/
def jet (v : ℝ) :=
  1-21/4*v^2+333/8*v^4+675/16*v^5-3159/16*v^6-49275/128*v^7+
    28107/32*v^8+7929225/2048*v^9

def shift (s t g : ℝ) := 14*g*t+7*g*s-2*s

def margin (s t g : ℝ) := 28*(shift s t g)^2*quartic s t g - (slope s t g)^2

theorem upper_test {s t g : ℝ} (hs : 0 < s) (hg : 4/(4+s^2) < g)
    (ht : 0 < shift s t g) (hm : 0 < margin s t g) (z : ℝ) : 0 < quartic s z g := by
  have hp : 0 < g := lt_trans (by positivity) hg
  have hb : 0 < (4+s^2)*g-4 := sub_pos.mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hg)
  have e : 28*(shift s t g)^2*quartic s z g =
      margin s t g +
        (98*shift s t g*(z-t)*(g*(z+t+s)-2*s/7)+slope s t g)^2 +
        196*g*shift s t g*(28*s*((4+s^2)*g-4))*(z-t)^2 := by
    unfold margin shift quartic slope
    ring
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 28*(shift s t g)^2)
  rw [e]
  positivity

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
