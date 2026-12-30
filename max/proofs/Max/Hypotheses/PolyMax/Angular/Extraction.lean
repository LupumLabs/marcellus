import Max.Hypotheses.PolyMax.Angular.Rotation

/-! # Extracting a null moment from the radial coefficients -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Polynomial Real
set_option autoImplicit false
noncomputable section

private theorem factor_bound (k : ℕ) :
    1 ≤ ‖mean (fun ζ => (2 * (1 + (ζ.re : ℂ)))^k)‖ := by
  let g (ζ : ℂ) := (2 * (1 + ζ.re))^k
  have cg : CircleIntegrable g 0 1 := (show Continuous g from by unfold g; fun_prop
    ).continuousOn.circleIntegrable zero_le_one
  have cr : CircleIntegrable (fun ζ : ℂ => ζ.re) 0 1 :=
    continuous_re.continuousOn.circleIntegrable zero_le_one
  have mr : circleAverage (fun ζ : ℂ => ζ.re) 0 1 = 0 := by
    change circleAverage (reCLM ∘ id) 0 1 = _
    rw [reCLM.circleAverage_comp_comm
      (continuous_id.continuousOn.circleIntegrable zero_le_one)]
    have mi : circleAverage (id : ℂ → ℂ) 0 1 = 0 := mean_eq fun _ _ => differentiableAt_id
    rw [mi,map_zero]
  have cb : CircleIntegrable (fun ζ : ℂ => (k:ℝ) • ζ.re) 0 1 :=
    (continuous_const.smul continuous_re).continuousOn.circleIntegrable zero_le_one
  have h : circleAverage (fun ζ : ℂ => 1 + (k:ℝ) • ζ.re) 0 1 ≤ circleAverage g 0 1 := by
    apply circleAverage_mono ((circleIntegrable_const ..).add cb) cg
    intro ζ hζ
    have hr := abs_re_le_norm ζ
    rw [sphere_norm hζ, abs_le] at hr
    apply (one_add_mul_le_pow (a := ζ.re) (by linarith [hr.1]) k).trans
    exact pow_le_pow_left₀ (by linarith [hr.1]) (by linarith [hr.1]) _
  rw [circleAverage_fun_add (circleIntegrable_const ..) cb, circleAverage_const,
    circleAverage_fun_smul, mr, smul_zero, add_zero] at h
  have e : (fun ζ : ℂ => (2 * (1 + (ζ.re : ℂ)))^k) = ofRealCLM ∘ g := by
    funext ζ
    simp [g]
  rw [mean, e, ofRealCLM.circleAverage_comp_comm cg]
  exact h.trans (by simpa using le_abs_self (circleAverage g 0 1))

namespace Data

variable {ι : Type*} [Fintype ι] (D : Data ι)

private theorem poly (F : Frame) {k m : ℕ} (hk : k < m) (ζ : ℂ) :
    ∃ P : ℂ[X], P.natDegree ≤ 2*m ∧ ∀ s, D.moment k (F.curve s ζ) = P.eval s := by
  let A := F.curvePoly ζ
  refine ⟨∑ i, (C (D.da i) * A (D.X i)^k +
    C (D.a i * k) * (A (D.Y i) * A (D.X i)^(k-1))), ?_, ?_⟩
  · have deg (y : Space) := F.curve_degree ζ y
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans
      (natDegree_pow_le.trans ?_)) ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans ?_))
    · rw [mul_comm 2]
      exact Nat.mul_le_mul hk.le (deg _)
    · apply (Nat.add_le_add (deg _) (natDegree_pow_le.trans
        (Nat.mul_le_mul_left (k-1) (deg _)))).trans
      omega
  · intro s
    rw [moment,eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval_add,eval_mul,eval_C,eval_pow,A,F.eval_curve]
    ring

theorem extract {m : ℕ} (hm : 0 < m) {H : ℝ} (hH : 0 ≤ H)
    (small : ∀ F, ∀ k < m, ‖D.radial F k‖ ≤ H) :
    D.Bounds m (256^(2*m) * (2^m * H)) := by
  intro z hz k hk
  obtain ⟨F,hu,hv⟩ := Frame.through_pair z hz
  let f (s ζ : ℂ) := D.moment k (F.curve s ζ)
  have cont (a : ℝ) : Continuous (f a) := by
    simp only [f, F.curve_real, D.homogeneous]
    exact continuous_const.mul (D.continuous _ _)
  have bound (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) : ‖mean (f a)‖ ≤ 2^m * H := by
    simp only [f, F.curve_real, D.homogeneous, mean_mul, norm_mul, norm_pow,
      Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + a^2)]
    have aa : 1+a^2 ≤ 2 := by nlinarith [ha.1,ha.2]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) aa k).trans
      (pow_le_pow_right₀ (by norm_num) hk.le)) (small _ _ hk) (norm_nonneg _) (by positivity)
  have h := continue_mean (by positivity) (f := f) (D.poly F hk) cont
    (by positivity) bound norm_I.le
  have identity : f I = fun ζ => D.moment k z.coord * (2 * (1 + (ζ.re : ℂ)))^k := by
    funext ζ
    unfold f; rw [ F.curve_I z hu hv ζ, homogeneous, mul_comm]
  rw [identity,mean_mul,norm_mul] at h
  exact (le_mul_of_one_le_right (norm_nonneg _) (factor_bound k)).trans h

end Data

end
end Max.Hypotheses.PolyMax.Angular
