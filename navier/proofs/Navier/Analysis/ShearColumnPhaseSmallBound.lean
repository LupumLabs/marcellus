import Navier.Analysis.ShearColumnPhaseSmallEnergy

/-!
# First-harmonic transfer bound

The same launch allowance controls the full scalar and its product
with twice the cosine. The odd modes pay an additional unit of heat.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {a b c d s T : ℝ} {f : ℝ → Sector}

namespace Small

/-- Compare only on excursions above the barrier, so there is no
need for a derivative of the norm at the zero vector. -/
private theorem compare {y : ℝ → Sector} {g : ℝ → ℝ}
    (cy : ContinuousOn y (Icc 0 T)) (cg : ContinuousOn g (Icc 0 T))
    (start : ‖y 0‖ ≤ g 0) (pos : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (rate : ∀ t ∈ Ioo 0 T, g t < ‖y t‖ → ∃ w q,
      HasDerivAt y w t ∧ HasDerivAt g q t ∧ ⟪y t,w⟫_ℝ ≤ ‖y t‖ * q)
    (hs : s ∈ Icc 0 T) : ‖y s‖ ≤ g s := by
  by_contra! bad
  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have closed := isClosed_Icc.isClosed_le ((cy.mono sub).norm) (cg.mono sub)
  obtain ⟨r,⟨hr,le⟩,last⟩ := (isCompact_Icc.of_isClosed_subset closed
    (fun _ h => h.1)).exists_isGreatest ⟨0,left_mem_Icc.mpr hs.1,start⟩
  have lt : r < s := hr.2.lt_of_ne (by rintro rfl; exact bad.not_ge le)
  let u := fun t => ‖y t‖ - g t
  have slope (t : ℝ) (ht : t ∈ Ioo r s) : DifferentiableAt ℝ u t ∧ deriv u t ≤ 0 := by
    have inside : t ∈ Ioo 0 T := ⟨hr.1.trans_lt ht.1, ht.2.trans_le hs.2⟩
    have over : g t < ‖y t‖ :=
      lt_of_not_ge fun h => ht.1.not_ge (last ⟨⟨inside.1.le,ht.2.le⟩,h⟩)
    have nz := (pos t (Ioo_subset_Icc_self inside)).trans_lt over
    obtain ⟨w,q,hw,hq,e⟩ := rate t inside over
    have dn := (hw.differentiableAt.norm ℝ (norm_pos_iff.mp nz)).hasDerivAt
    have eq := hw.norm_sq.unique (dn.fun_pow 2)
    norm_num at eq
    refine ⟨(dn.sub hq).differentiableAt, ?_⟩
    erw [(dn.sub hq).deriv]
    apply sub_nonpos.mpr
    apply le_of_mul_le_mul_left _ nz
    linarith only [e,eq]
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope u lt
    ((cy.norm.sub cg).mono (Icc_subset_Icc hr.1 hs.2))
    (fun t ht => (slope t ht).1.differentiableWithinAt)
  have h := (div_le_iff₀ (sub_pos.mpr lt)).mp (eq.ge.trans (slope t ht).2)
  change ‖y r‖ ≤ g r at le
  unfold u at h
  linarith only [h, le, bad]

def envelope (v : Sector) (s : ℝ) := 8.49 * exp s + allowance v

private theorem envelope_deriv (v : Sector) (s : ℝ) :
    HasDerivAt (envelope v) (8.49 * exp s) s :=
  ((hasDerivAt_exp s).const_mul 8.49).add_const _

theorem total_bound (flow : Evolution a b c d T f) (hs : s ∈ Icc 0 T) :
    1.415 * ‖total f s‖ ≤ envelope (f 0) s := by
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 1.415)]
  apply compare (g := fun t => envelope (f 0) t / 1.415) (total_cont flow)
    (by unfold envelope; fun_prop) _ _ _ hs
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.415), mul_comm]
    simpa only [total, envelope, exp_zero, one_smul, mul_one] using (launch (f 0)).1
  · intro t _
    have := allowance_nonneg (f 0)
    unfold envelope
    positivity
  intro t ht _
  obtain ⟨w,hw,row⟩ := total_row flow ht
  refine ⟨w,_,hw,(envelope_deriv _ _).div_const _,?_⟩
  rw [show 8.49 * exp t / 1.415 = 6 * exp t by norm_num; ring]
  exact row.work

theorem cosine_bound (flow : Evolution a b c d T f) (hs : s ∈ Icc 0 T) :
    ‖cosine (total f s)‖ ≤ envelope (f 0) s := by
  apply compare (y := fun t => cosine (total f t)) (g := envelope (f 0))
    (cosine.continuous.comp_continuousOn (total_cont flow)) (by unfold envelope; fun_prop) _ _ _ hs
  · simpa only [total, envelope, exp_zero, one_smul, mul_one] using (launch (f 0)).2
  · intro t _
    have := allowance_nonneg (f 0)
    unfold envelope
    positivity
  intro t ht over
  obtain ⟨w,hw,row⟩ := total_row flow ht
  refine ⟨_,_,cosine.hasFDerivAt.comp_hasDerivAt t hw,envelope_deriv _ _,?_⟩
  have b := (total_bound flow (Ioo_subset_Icc_self ht)).trans over.le
  have sq := pow_le_pow_left₀ (by positivity) b 2
  linarith only [sq, sq_nonneg ‖total f t‖, row.cosine_work]

def transfer (a : ℝ) (v : Sector) (s : ℝ) :=
  ‖oddPart v‖ + |a| * (8.49 * (exp s - 1) + s * allowance v)

theorem transfer_nonneg (a : ℝ) (v : Sector) (hs : 0 ≤ s) : 0 ≤ transfer a v s := by
  have := allowance_nonneg v
  have := sub_nonneg.mpr (one_le_exp_iff.mpr hs)
  unfold transfer
  positivity

private theorem transfer_deriv (a : ℝ) (v : Sector) (s : ℝ) :
    HasDerivAt (transfer a v) (|a| * envelope v s) s := by
  refine (((((hasDerivAt_exp s).sub_const 1).const_mul 8.49).add
    ((hasDerivAt_id' s).mul_const (allowance v))).const_mul |a|).const_add _ |>.congr_deriv ?_
  rw [one_mul, envelope]

theorem odd_bound (flow : Evolution a b c d T f) (hs : s ∈ Icc 0 T) :
    ‖oddPart (total f s)‖ ≤ exp (-s) * transfer a (f 0) s := by
  apply compare (y := fun t => oddPart (total f t))
    (g := fun t => exp (-t) * transfer a (f 0) t)
    (oddPart.continuous.comp_continuousOn (total_cont flow))
    (by unfold transfer; fun_prop) _ _ _ hs
  · simp [total, transfer, odd_background]
  · exact fun t ht => mul_nonneg (exp_pos _).le (transfer_nonneg _ _ ht.1)
  intro t ht over
  obtain ⟨w,hw,row⟩ := total_row flow ht
  have decay : HasDerivAt (fun s => exp (-s)) (-exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  refine ⟨_,_,oddPart.hasFDerivAt.comp_hasDerivAt t hw,decay.mul (transfer_deriv _ _ _),?_⟩
  have b := mul_le_mul_of_nonneg_left (cosine_bound flow (Ioo_subset_Icc_self ht))
    (show 0 ≤ ‖oddPart (total f t)‖ * (|a| * exp (-t)) by positivity)
  linarith only [b, row.odd_work, mul_le_mul_of_nonneg_left over.le (norm_nonneg (oddPart (total f t)))]

end Small

open Small

theorem Evolution.first_bound (flow : Evolution a b c d T f) (ht : 0 ≤ T) :
    ‖f T 1‖ ≤ exp (-T)^2 * transfer a (f 0) T := by
  have h := odd_bound flow (right_mem_Icc.mpr ht)
  rw [total, map_smul, map_add, odd_background, add_zero, norm_smul,
    Real.norm_of_nonneg (exp_pos _).le] at h
  have le := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (oddPart (f T)) 1
  norm_num [odd_apply] at le
  have e := mul_le_mul_of_nonneg_left h (exp_pos (-T)).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul, ← mul_assoc, ← sq] at e
  exact le.trans e

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.first_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.first_bound
