import Navier.StoppedTransport.Model
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-! Isolate the two limiting thresholds. The high flag constrains the
lower endpoint of the overlap and the low flag constrains the upper. -/

namespace Navier.StoppedTransport

set_option autoImplicit false
noncomputable section

def lowPolynomial (h : ℝ) : ℝ := 13000*h^3 - 78608*h^2 + 107746*h - 4913
def highPolynomial (l : ℝ) : ℝ := 128316000*l^2 + 1297384495*l - 48101654

theorem low_iff {h : ℝ} (hi : h ≤ request) : Feasible 0 h ↔ lowPolynomial h < 0 := by
  unfold request at hi
  unfold Feasible firstMin repeatMin totalMax err lowPolynomial
  have ha : 0 < 2-h/2+0/6 := by linarith
  have hb : 0 < 1/3+2*0/3-h/6 := by linarith
  have hc : 0 < 3/2-2*h/3 := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne']
  rw [div_lt_div_iff₀ (mul_pos ha hb) hc]
  constructor <;> intro e <;> linarith only [e]

theorem high_iff {l : ℝ} (hl : 0 ≤ l) : Feasible l request ↔ 0 < highPolynomial l := by
  unfold Feasible firstMin repeatMin totalMax err request highPolynomial
  have ha : 0 < 2-5/102/2+l/6 := by linarith
  have hb : 0 < 1/3+2*l/3-5/102/6 := by linarith
  have hc : (0 : ℝ) < 3/2-2*(5/102)/3 := by norm_num
  rw [div_add_div _ _ ha.ne' hb.ne']
  rw [div_lt_div_iff₀ (mul_pos ha hb) hc]
  constructor <;> intro e <;> linarith only [e]

theorem low_mono : StrictMonoOn lowPolynomial (Set.Icc 0 request) := by
  intro a ha b hb h
  have a0 := ha.1
  have b0 := hb.1
  have up : b ≤ 5/102 := hb.2
  have pos : 0 < 13000*(b^2+b*a+a^2) - 78608*(b+a) + 107746 := by
    linarith only [sq_nonneg b, sq_nonneg a, mul_nonneg b0 a0, h, up]
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr h) pos using 1
  unfold lowPolynomial
  ring

theorem high_mono : StrictMonoOn highPolynomial (Set.Icc 0 request) := by
  intro a ha b hb h
  have pos : 0 < 128316000*(b+a) + 1297384495 := by linarith only [ha.1, hb.1]
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr h) pos using 1
  unfold highPolynomial
  ring

structure Limits (a b : ℝ) : Prop where
  left : a ∈ Set.Ioo (369408994136083 / 10^16) (369408994136084 / 10^16)
  right : b ∈ Set.Ioo (472114314106500 / 10^16) (472114314106501 / 10^16)
  high : highPolynomial a = 0
  low : lowPolynomial b = 0

theorem limits_exist : ∃ a b, Limits a b := by
  obtain ⟨a, la, ea⟩ := intermediate_value_Ioo
    (show (369408994136083 / 10^16 : ℝ) ≤ 369408994136084 / 10^16 by norm_num)
    (f := highPolynomial) (by unfold highPolynomial; fun_prop)
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num [highPolynomial])
  obtain ⟨b, lb, eb⟩ := intermediate_value_Ioo
    (show (472114314106500 / 10^16 : ℝ) ≤ 472114314106501 / 10^16 by norm_num)
    (f := lowPolynomial) (by unfold lowPolynomial; fun_prop)
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num [lowPolynomial])
  exact ⟨a, b, la, lb, ea, eb⟩

end
end Navier.StoppedTransport
