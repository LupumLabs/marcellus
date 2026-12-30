import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayCalculus

/-! # Regular points on both sides of the test fold

The scalar charge graph is strictly decreasing up to zero and
strictly increasing afterwards. Every sufficiently close noncentral
point on it is a regular equilibrium in space.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySign

open Electrostatics ReplaySites ReplayAxis ReplayCalculus Filter Topology Set Metric

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

theorem regular {s u : ℝ} (eq : Equilibrium p (q u) (point s)) (h : Inside s)
    (a : axial s u ≠ 0) (b : side s u ≠ 0) (c : normal s u ≠ 0) :
    Nondegenerate p (q u) (point s) := by
  refine ⟨eq,?_⟩
  rw [fderiv_field eq.1]
  have mono : Function.Injective (jacobian p (q u) (point s)) := by
    intro v w hw
    rw [derivative h,derivative h] at hw
    ext j
    have e := congrArg (fun z : Space => z j) hw
    fin_cases j
    · exact mul_left_cancel₀ a e
    · exact mul_left_cancel₀ b e
    · exact mul_left_cancel₀ c e
  exact ⟨mono,(LinearMap.injective_iff_surjective
    (f := (jacobian p (q u) (point s)).toLinearMap)).mp mono⟩

theorem signs : ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 →
    0 < s * axial s (demand s) := by
  have h := (ReplayCalculus.slope stationary center.1).tendsto_slope_zero.eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 18))
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with s hs ne
  have a := hs ne
  change 0 < s⁻¹ • (axial (0+s) (demand (0+s)) - axial 0 (demand 0)) at a
  rw [zero_add,center.1,center.2.1,sub_zero,smul_eq_mul] at a
  have b := mul_pos (sq_pos_of_ne_zero ne) a
  rw [show s * axial s (demand s) = s^2 * (s⁻¹ * axial s (demand s)) by field_simp]
  exact b

structure Range (r : ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn demand (Icc (-r) r)
  good : ∀ s ∈ Icc (-r) r, s ≠ 0 → Nondegenerate p (q (demand s)) (point s)
  left : StrictAntiOn demand (Icc (-r) 0)
  right : StrictMonoOn demand (Icc 0 r)

theorem interval : ∃ r, Range r := by
  obtain ⟨r,pos,h⟩ := nhds_basis_closedBall.eventually_iff.mp
    (ReplaySites.near.and (transverse.and signs))
  have eq : closedBall (0:ℝ) r = Icc (-r) r := by
    ext s
    simp [abs_le]
  rw [eq] at h
  have c : ContinuousOn demand (Icc (-r) r) :=
    fun _ hs => (dd (h hs).1).continuousAt.continuousWithinAt
  refine ⟨r,pos,c,?_,?_,?_⟩
  · intro s hs ne
    obtain ⟨inside,⟨l,g⟩,a⟩ := h hs
    exact regular (root inside) inside (right_ne_zero_of_mul (a ne).ne') l g
  · have sub : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc le_rfl pos.le
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (c.mono sub)
    rw [interior_Icc]
    intro s hs
    have t := h (sub (Ioo_subset_Icc_self hs))
    rw [(dd t.1).deriv]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr t.1.2.ne'))
      (neg_of_mul_pos_right (t.2.2 hs.2.ne) hs.2.le)
  have sub : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) le_rfl
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (c.mono sub)
  rw [interior_Icc]
  intro s hs
  have t := h (sub (Ioo_subset_Icc_self hs))
  rw [(dd t.1).deriv]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr t.1.2.ne'))
    (pos_of_mul_pos_right (t.2.2 hs.1.ne') hs.1.le)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySign
