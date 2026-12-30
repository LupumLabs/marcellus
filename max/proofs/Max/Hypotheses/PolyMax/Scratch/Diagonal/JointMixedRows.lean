import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIsolation

/-! # The four rows as an actual linear map on spacetime -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRows

open Electrostatics SignSpread EventModel Conditioned Resolution.SplitScale
open JointMixedLinear JointMixedTide JointMixedTideStep JointWeakDeleteSpine
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Input := ℝ × Space
abbrev Output := Space × ℝ

variable {n : ℕ} (p : Fin n → Space) (q b : Fin n → ℝ) (x : Space)

private theorem add (v w : Space) : DJ p q x (v+w) = DJ p q x v + DJ p q x w := by
  ext i j
  simp only [DJ,Matrix.of_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [jet,variation,inner_add_right,PiLp.add_apply]
  ring

private theorem scale (v : Space) (r : ℝ) : DJ p q x (r • v) = r • DJ p q x v := by
  ext i j
  simp only [DJ,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [jet,variation,real_inner_smul_right,PiLp.smul_apply,smul_eq_mul]
  ring

def rows : Input →L[ℝ] Output :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => (JointMixedImpulse.linear p q b x h.1 h.2,
      JointMixedVolume.linear p q b x h.1 h.2)
    map_add' := by
      intro v w
      simp only [JointMixedImpulse.linear,JointMixedVolume.linear,Prod.fst_add,Prod.snd_add,
        map_add,add,add_smul]
      apply Prod.ext
      · simp only [Prod.fst_add]; abel
      simp only [Prod.snd_add,JointMixedVolume.volume,Matrix.mul_add,Matrix.trace_add]
      abel
    map_smul' := by
      intro r v
      simp only [RingHom.id_apply,JointMixedImpulse.linear,JointMixedVolume.linear,Prod.smul_fst,
        Prod.smul_snd,map_smul,scale,smul_eq_mul,mul_smul,← smul_add,JointMixedVolume.volume,
        Matrix.mul_smul,Matrix.trace_smul]
      rfl }

theorem apply (h : Input) :
    rows p q b x h = (JointMixedImpulse.linear p q b x h.1 h.2,
      JointMixedVolume.linear p q b x h.1 h.2) := rfl

variable [NeZero n]

def units := max (1 / gap p x) (slope p b x / slope p q x)

theorem upper (off : ∀ k, x ≠ p k) (active : ∃ k, q k ≠ 0) (h : Input) :
    JointMixedGain.radius p q b x h.1 h.2 ≤ units p q b x * ‖h‖ := by
  have gp := gap_pos off
  have sp := slope_pos active off
  have bp := slope_nonneg p b x
  apply max_le
  · rw [show ‖h.2‖ / gap p x = 1 / gap p x * ‖h.2‖ by ring]
    exact mul_le_mul (le_max_left ..) (by rw [Prod.norm_def]; exact le_max_right ..)
      (norm_nonneg _) (le_trans (by positivity) (le_max_left ..))
  rw [show |h.1| * slope p b x / slope p q x = slope p b x / slope p q x * ‖h.1‖ by
    rw [Real.norm_eq_abs]; ring]
  exact mul_le_mul (le_max_right ..) (by rw [Prod.norm_def]; exact le_max_left ..)
    (norm_nonneg _) (le_trans (by positivity) (le_max_left ..))

private theorem lower (f : Input →L[ℝ] Output) (inj : Function.Injective f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ‖h‖ ≤ C * ‖f h‖ := by
  let e := (LinearEquiv.ofInjective f.toLinearMap inj).toContinuousLinearEquiv
  let g := e.symm.toContinuousLinearMap
  refine ⟨‖g‖,g.opNorm_nonneg,fun h => ?_⟩
  have eq : g (e h) = h := e.symm_apply_apply h
  exact (congrArg norm eq.symm).le.trans (g.le_opNorm (e h))

theorem finite (off : ∀ k, x ≠ p k) (active : ∃ k, q k ≠ 0)
    (inj : Function.Injective (rows p q b x)) : ∃ m, JointMixedGain.Gain p q b x m := by
  obtain ⟨C,hc,le⟩ := lower _ inj
  let g := gap p x
  let s := slope p q x
  let A := max (g*s) (s^3)
  have gp : 0 < g := gap_pos off
  have sp : 0 < s := slope_pos active off
  have kp : 0 ≤ units p q b x := le_trans (div_nonneg zero_le_one gp.le) (le_max_left ..)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (units p q b x * C * A) (by norm_num : (1:ℝ)<2)
  refine ⟨m,fun u v => ?_⟩
  let y := rows p q b x (u,v)
  let W := ‖y.1‖ / (g*s) + |y.2| / s^3
  have pos : 0 ≤ W := by unfold W; positivity
  have up : ‖y‖ ≤ A * W := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    apply max_le
    · have sh : ‖y.1‖ / (g*s) ≤ W := le_add_of_nonneg_right (by positivity)
      exact ((div_le_iff₀ (mul_pos gp sp)).mp sh).trans
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) pos).trans_eq (mul_comm ..))
    have sh : |y.2| / s^3 ≤ W := le_add_of_nonneg_left (by positivity)
    exact ((div_le_iff₀ (by positivity)).mp sh).trans
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) pos).trans_eq (mul_comm ..))
  calc
    _ ≤ units p q b x * ‖((u,v) : Input)‖ := upper p q b x off active (u,v)
    _ ≤ units p q b x * (C * (A * W)) :=
      mul_le_mul_of_nonneg_left ((le _).trans (mul_le_mul_of_nonneg_left up hc)) kp
    _ = units p q b x * C * A * W := by ring
    _ ≤ (2:ℝ)^m * W := mul_le_mul_of_nonneg_right hm.le pos

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRows
