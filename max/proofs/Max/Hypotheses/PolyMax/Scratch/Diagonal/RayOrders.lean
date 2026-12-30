import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCrossover

/-! # Eliminating the dominant homogeneous contribution

Write F = I + O + b, with approximate Euler rates −2, 1 and 0.
At each observation subtract a single multiple of F from its
radial derivative. The residual costs the strongest pairwise
interaction, even when two or all three contributions vanish.
The rate is a pointwise choice, with no differentiation of the choice.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayOrders

set_option autoImplicit false
noncomputable section

variable {U V M e : ℝ} {F I O b Y : Space}

def Mix (u v e : ℝ) := min u v ≤ e * max u v

theorem reverse {u v : ℝ} (h : Mix u v e) : Mix v u e := by
  rwa [Mix,min_comm,max_comm]

theorem minor {u v : ℝ} (h : Mix u v e) (le : u ≤ v) : u ≤ e * v := by
  rwa [Mix,min_eq_left le,max_eq_right le] at h

theorem reduce (eq : F = I + O + b) (i : ‖I‖ ≤ U) (o : ‖O‖ ≤ V)
    (m : 0 ≤ M) (fi : U ≤ 65536*M) (fo : V ≤ 65536*M) (hf : ‖F‖ ≤ M)
    (pos : 0 ≤ e) (io : Mix U V e) (ib : Mix U ‖b‖ e) (bo : Mix ‖b‖ V e) :
    ∃ k : ℝ, ‖(-2:ℝ) • I + O - k • F‖ ≤ 500000 * e * M := by
  have em := mul_nonneg pos m
  by_cases level : ‖b‖ ≥ max U V
  · have high : ‖b‖ ≤ 131073*M := by
      rw [show b = F-(I+O) by rw [eq]; abel]
      linarith only [norm_sub_le F (I+O),norm_add_le I O,i,o,fi,fo,hf]
    have a := minor ib (le_max_left _ _ |>.trans level)
    have c := minor (reverse bo) (le_max_right _ _ |>.trans level)
    refine ⟨0,?_⟩
    rw [zero_smul,sub_zero]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [i,o,a,c,mul_le_mul_of_nonneg_left high pos,em]
  have le := (lt_of_not_ge level).le
  rcases le_total U V with lo|lo
  · rw [max_eq_right lo] at le
    refine ⟨1,?_⟩
    rw [one_smul,eq,show (-2:ℝ) • I + O - (I + O + b) = (-3:ℝ) • I - b by module]
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [i,minor io lo,minor bo le,mul_le_mul_of_nonneg_left fo pos,em]
  rw [max_eq_left lo] at le
  refine ⟨-2,?_⟩
  rw [eq,show (-2:ℝ) • I + O - (-2:ℝ) • (I + O + b) = (3:ℝ) • O + (2:ℝ) • b by module]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [o,minor (reverse io) lo,minor (reverse ib) le,
    mul_le_mul_of_nonneg_left fi pos,em]

theorem residual (eq : F = I + O + b) (i : ‖I‖ ≤ U) (o : ‖O‖ ≤ V)
    (m : 0 ≤ M) (fi : U ≤ 65536*M) (fo : V ≤ 65536*M) (hf : ‖F‖ ≤ M)
    (pos : 0 ≤ e) (io : Mix U V e) (ib : Mix U ‖b‖ e) (bo : Mix ‖b‖ V e)
    (err : ‖Y - ((-2:ℝ) • I + O)‖ ≤ 1024 * e * M) :
    ∃ k : ℝ, ‖Y - k • F‖ ≤ 524288 * e * M := by
  obtain ⟨k,h⟩ := reduce eq i o m fi fo hf pos io ib bo
  refine ⟨k,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub Y ((-2:ℝ) • I + O) (k • F)).trans
  linarith only [err,h,mul_nonneg pos m]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayOrders
