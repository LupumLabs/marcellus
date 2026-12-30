import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPhysical

/-! # Qualitative versus quantitative simplicity of a transfer fold

At a simple singular point all three physical factors are nonzero.
Thus a finite common precision exists. Its size is a separate issue.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPrecision

open Electrostatics Conditioned Resolution.SplitScale SignSpread FoldSpectral FoldDetRate
open JointMixedRows JointMixedComponent JointMixedDifferential JointMixedChecks
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine JointWeakDeleteMerge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q b : Fin n → ℝ}
  {i j : Fin n} {x : Space} {w : Input} {E : Axes}

omit [NeZero n] in
private theorem projects (off : ∀ k, x ≠ p k) (inj : Function.Injective (rows p q b x))
    (h : Frame (fderiv ℝ (field p q) x) E) :
    0 < |⟪E 1,field p b x⟫| := by
  have dim : Module.finrank ℝ Input = Module.finrank ℝ Output := by
    simp [Input,Output,Module.finrank_prod,add_comm]
  have onto : Function.Surjective (rows p q b x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := (rows p q b x).toLinearMap)).mp inj
  obtain ⟨⟨u,v⟩,eq⟩ := onto (E 1,0)
  have f : fderiv ℝ (field p q) x v + u • field p b x = E 1 := congrArg Prod.fst eq
  have ortho : ⟪E 1,fderiv ℝ (field p q) x v⟫ = 0 := by
    rw [← symmetric_fderiv_field off q (E 1) v,h.mid,inner_zero_left]
  have e := congrArg (inner ℝ (E 1)) f
  rw [inner_add_right,ortho,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq,
    E.norm_eq_one,one_pow] at e
  exact abs_pos.mpr (right_ne_zero_of_mul (e.trans_ne one_ne_zero))

theorem factors (r : Ready p q) (d : Directed q i j)
    (s : w ∈ singular p q (merge q i j))
    (h : Frame (fderiv ℝ (field p (load q (merge q i j) w.1)) w.2) E) :
    let a := load q (merge q i j) w.1
    0 < |⟪E 1,field p (merge q i j - q) w.2⟫| ∧
    0 < ‖fderiv ℝ (field p a) w.2‖ ∧ 0 < |cubic p a w.2 (E 1)| := by
  let a := load q (merge q i j) w.1
  let b := merge q i j - q
  have inj : Function.Injective (rows p a b w.2) := JointMixedSimple.injective r d s
  have nz : JointMixedVolume.linear p a b w.2 0 (E 1) ≠ 0 := by
    intro zero
    have ker : rows p a b w.2 (0,E 1) = 0 := by
      rw [JointMixedRows.apply]
      exact Prod.ext (show fderiv ℝ (field p a) w.2 (E 1) + (0:ℝ) • field p b w.2 = 0 by
        rw [show fderiv ℝ (field p a) w.2 (E 1) = 0 from h.mid,zero_smul,add_zero]) zero
    have bad : E 1 = 0 := congrArg Prod.snd (inj (ker.trans (map_zero _).symm))
    exact (E.orthonormal.ne_zero 1) bad
  have e := axial s (JointMixedRegions.active (r.prepared.active i) d.ne) h
  have z : -(‖fderiv ℝ (field p a) w.2‖^2) * cubic p a w.2 (E 1) ≠ 0 :=
    e.symm.trans_ne nz
  have sn : ‖fderiv ℝ (field p a) w.2‖ ≠ 0 := fun v =>
    left_ne_zero_of_mul z (by rw [v]; norm_num)
  exact ⟨projects s.2.1.1 inj h,lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg _) sn.symm,
    abs_pos.mpr (right_ne_zero_of_mul z)⟩

theorem finite (r : Ready p q) (d : Directed q i j)
    (s : w ∈ singular p q (merge q i j))
    (h : Frame (fderiv ℝ (field p (load q (merge q i j) w.1)) w.2) E) :
    ∃ m : ℕ, Checks p (load q (merge q i j) w.1) (merge q i j - q) w.2 (E 1) (2^m) := by
  let a := load q (merge q i j) w.1
  let b := merge q i j - q
  obtain ⟨v,jac,c⟩ := factors r d s h
  have g := gap_pos s.2.1.1
  obtain ⟨m,le⟩ := pow_unbounded_of_one_lt
    (max (JointMixedChecks.size p b w.2 / |⟪E 1,field p b w.2⟫|)
      (max (slope p a w.2 / ‖fderiv ℝ (field p a) w.2‖)
        (slope p a w.2 / (gap p w.2 * |cubic p a w.2 (E 1)|)))) (by norm_num : (1:ℝ)<2)
  obtain ⟨first,rest⟩ := max_le_iff.mp le.le
  obtain ⟨second,third⟩ := max_le_iff.mp rest
  refine ⟨m,(div_le_iff₀ v).mp first,(div_le_iff₀ jac).mp second,?_⟩
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos g c)).mp third

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPrecision
