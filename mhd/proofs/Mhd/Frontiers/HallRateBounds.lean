import Mhd.Frontiers.HallRateAsymptotic
import Mhd.Frontiers.HallContactBounds

/-!
# Rational bounds on the rate coefficient

Pair a trial movement with each of the four adjugates. If the results
share a strict sign their weighted sum has that sign, without having to
bound the weights or invert any approximate Jacobian.
-/

namespace Mhd.HallContrast
noncomputable section

private def Near (x a r : ℝ) : Prop := |x-a| ≤ r

namespace Near

variable {x y a b r s : ℝ}

private theorem exact_value (x : ℝ) : Near x x 0 := by simp [Near]

private theorem add (h : Near x a r) (k : Near y b s) : Near (x+y) (a+b) (r+s) := by
  unfold Near
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

private theorem opposite (h : Near x a r) : Near (-x) (-a) r := by
  simpa only [Near, neg_sub_neg, abs_sub_comm] using h

private theorem sub (h : Near x a r) (k : Near y b s) : Near (x-y) (a-b) (r+s) := by
  unfold Near
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h k)

private theorem mul (h : Near x a r) (k : Near y b s) :
    Near (x*y) (a*b) (|a| *s+r*|b|+r*s) := by
  have hr := (abs_nonneg _).trans (show |x-a| ≤ r from h)
  unfold Near
  rw [show x*y-a*b = a*(y-b)+(x-a)*b+(x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left k (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul h k (abs_nonneg _) hr

private theorem div_const (h : Near x a r) (y : ℝ) :
    Near (x/y) (a/y) (r/|y|) := by
  unfold Near
  rw [← sub_div,abs_div]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

private theorem sq (h : Near x a r) :
    Near (x^2) (a*a) (|a| *r+r*|a|+r*r) := by
  rw [pow_two]
  exact h.mul h

private theorem neg (h : Near x a r) (hr : a+r < 0) : x < 0 := by
  have := (abs_le.mp h).2
  linarith only [this,hr]

private theorem pos (h : Near x a r) (hr : r < a) : 0 < x := by
  have := (abs_le.mp h).1
  linarith only [this,hr]

end Near

private def lowerTrial : Design :=
  ⟨0.257609673516238740333287881459936799344, -0.20648585994842346315292557460792825028468,
   0.88409186307746811319097926161914174676438, -0.68121835172008558307843343984525447968294⟩

private def upperTrial : Design :=
  ⟨0.257609673516238740333287881459936799344, -0.20648585994842346315292557460880586220232,
   0.8840918630774681131909792616303877624251, -0.68121835172008558307843343985295559619173⟩

private theorem box {p : Design} (hp : Weak p critical 0) :
    Near p.X 0.257609673516238740333287881459936799344 (1/10^39) ∧
    Near p.Y (-0.336812054441078205427379975787740787368) (1/10^39) ∧
    Near p.Z 0.508114499744103711909817471279449378112 (1/10^39) ∧
    Near p.L 0.342770855577682376995707514475604161002 (1/10^39) ∧
    Near critical 0.525631510418397428310367686742688451626 (1/10^39) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := contact_bounds hp
  obtain ⟨i,j⟩ := critical_bounds
  simp only [Near,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

private def lowerSq : ℝ := 2.5540861348654265109892993179
private def upperSq : ℝ := 2.5540861348654265109892993180

-- Infer midpoint and error from the arithmetic tree. Only constant
-- denominators occur. The remaining strict comparisons are rational.
local macro "bound_test" : tactic => `(tactic| (
  first | apply Near.neg | apply Near.pos
  · with_reducible repeat' first
      | assumption
      | apply Near.sub
      | apply Near.add
      | apply Near.opposite
      | apply Near.sq
      | apply Near.div_const
      | apply Near.mul
      | apply Near.exact_value
  · norm_num))

set_option maxHeartbeats 1600000 in
private theorem lower_test {p : Design} (hp : Weak p critical 0) (i : Fin 4) :
    tests p lowerTrial critical 0 i + tests p p (critical-lowerSq) 1 i < 0 := by
  obtain ⟨hx,hy,hz,hl,hc⟩ := box hp
  fin_cases i <;>
    simp [tests, blocks, Block.support, left, right, Block.penalize, ratio, lowerTrial, lowerSq] <;>
    bound_test

set_option maxHeartbeats 1600000 in
private theorem upper_test {p : Design} (hp : Weak p critical 0) (i : Fin 4) :
    0 < tests p upperTrial critical 0 i + tests p p (critical-upperSq) 1 i := by
  obtain ⟨hx,hy,hz,hl,hc⟩ := box hp
  fin_cases i <;>
    simp [tests, blocks, Block.support, left, right, Block.penalize, ratio, upperTrial, upperSq] <;>
    bound_test

namespace Contact

variable (A : Contact)

/-- A trial movement cancels from the weighted sum. The second term
evaluates the contrast and penalty changes in a single block test. -/
theorem trial_sum (q : Design) (t : ℝ) :
    ∑ i, A.weight i * (tests A.design q critical 0 i +
      tests A.design A.design (critical-t) 1 i) = t*A.gain A.design - A.cost A.design := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, A.support_eq, A.support_eq]
  simp

theorem coefficientSq_bounds :
    2.5540861348654265109892993179 < A.coefficientSq ∧
    A.coefficientSq < 2.5540861348654265109892993180 := by
  unfold coefficientSq
  rw [lt_div_iff₀ A.gain_pos, div_lt_iff₀ A.gain_pos]
  constructor
  · change lowerSq * _ < _
    rw [← sub_neg, ← A.trial_sum lowerTrial]
    exact Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (A.positive i)
      (lower_test A.feasible i)) Finset.univ_nonempty
  · change _ < upperSq * _
    rw [← sub_pos, ← A.trial_sum upperTrial]
    exact Finset.sum_pos (fun i _ => mul_pos (A.positive i)
      (upper_test A.feasible i)) Finset.univ_nonempty

theorem coefficient_bounds :
    1.5981508485951589016192435170 < Real.sqrt A.coefficientSq ∧
    Real.sqrt A.coefficientSq < 1.5981508485951589016192435171 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr
      (lt_trans (by norm_num) A.coefficientSq_bounds.1)
  · exact (Real.sqrt_lt A.coefficientSq_pos.le (by norm_num)).mpr
      (lt_trans A.coefficientSq_bounds.2 (by norm_num))

end Contact

open Filter Topology in
/-- Sharp common-storage rate as the contrast approaches its supremum from below. -/
theorem sharp_rate :
    ∃ K : ℝ, (1.5981508485951589016192435170 < K ∧ K < 1.5981508485951589016192435171) ∧
      Tendsto (fun c => minimumRate c * Real.sqrt (critical-c)) (𝓝[<] critical) (𝓝 K) := by
  obtain ⟨A⟩ := contact_exists
  exact ⟨_,A.coefficient_bounds,A.rate_limit⟩

end
end Mhd.HallContrast
