import Max.Hypotheses.PolyMax.Projective.Isolation.Rows
import Mathlib.Topology.Order.IntermediateValue

/-! # Parametrizing a punctured neighborhood by weighted rays -/

namespace Max.Hypotheses.PolyMax.Projective.Isolation

open Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

variable {b : ℕ} {p : Fin b → ℕ}

private def direction (y z : Fin b → ℂ) (p : Fin b → ℕ) (t : ℝ) (i : Fin b) :=
  (y i - z i) / (t : ℂ)^p i

/-- Every point sufficiently close to the center lies on a weighted
ray of small positive time, except the center itself. -/
theorem rays (pos : ∀ i, 0 < p i) (y : Fin b → ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in 𝓝 y, z ≠ y → ∃ t : ℝ, 0 < t ∧ t < δ ∧
      ∃ v : Fin b → ℂ, ‖v‖ = 1 ∧ move y p v t = z := by
  let a := δ / 2
  have ha : 0 < a := half_pos hd
  have cont : Continuous (fun z => ‖direction y z p a‖) := by
    apply Continuous.norm
    exact continuous_pi fun i => (continuous_const.sub (continuous_apply i)).div_const _
  have small : ‖direction y y p a‖ < 1 := by
    simp [show direction y y p a = 0 by ext; simp [direction]]
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds small)] with z hz ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
  let s := min a (min 1 ‖y i - z i‖)
  have hs : 0 < s := lt_min ha (lt_min zero_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hi)))
  have big : 1 ≤ ‖direction y z p s‖ := by
    apply le_trans _ (norm_le_pi_norm _ i)
    rw [direction,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
      one_le_div (pow_pos hs _)]
    exact (pow_le_of_le_one hs.le ((min_le_right _ _).trans (min_le_left _ _))
      (pos i).ne').trans ((min_le_right _ _).trans (min_le_right _ _))
  have ct : ContinuousOn (fun t => ‖direction y z p t‖) (Icc s a) := by
    apply ContinuousOn.norm
    refine continuousOn_pi.mpr fun j => continuousOn_const.div
      (Complex.continuous_ofReal.continuousOn.pow (p j)) ?_
    exact fun t ht => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hs.trans_le ht.1).ne')
  obtain ⟨t,ht,top⟩ := intermediate_value_Icc' (min_le_left _ _) ct
    (show (1:ℝ) ∈ Icc _ _ from ⟨le_of_lt hz,big⟩)
  have ht0 := hs.trans_le ht.1
  refine ⟨t,ht0,ht.2.trans_lt (half_lt_self hd),direction y z p t,top,?_⟩
  funext j
  rw [move,direction,mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht0.ne')),
    sub_sub_cancel]

end
end Max.Hypotheses.PolyMax.Projective.Isolation
