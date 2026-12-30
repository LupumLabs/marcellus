import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePrice

/-! # The normalized old Jacobian stays bounded at each pole

Adding a vanishing matrix to a bounded family has vanishing effect
on its determinant. This does not require a directional limit for
the matrices. The end field is smooth through a pole of zero charge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteScaling

open Electrostatics Set Filter Topology Metric
open JointWeakDeleteSpine JointWeakDeleteTrace Conditioned Conditioned.WeakSite

set_option autoImplicit false
noncomputable section

abbrev Matrix3 := Space →L[ℝ] Space

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {k : Fin n} {x : Space}

theorem det_mul (c : ℝ) (A : Matrix3) : (c • A).det = c ^ 3 * A.det := by
  change LinearMap.det (c • A.toLinearMap) = _
  rw [LinearMap.det_smul, show Module.finrank ℝ Space = 3 by simp [Space]]

theorem small {A B : Space → Matrix3} {l : Filter Space} {R : ℝ}
    (cap : ∀ᶠ x in l, ‖A x‖ ≤ R) (low : Tendsto B l (𝓝 0)) :
    Tendsto (fun x => (A x + B x).det - (A x).det) l (𝓝 0) := by
  apply tendsto_def.mpr
  intro S hs
  have good : ∀ᶠ M in 𝓝 (0 : Matrix3), ∀ N ∈ closedBall (0 : Matrix3) R,
      (N+M).det - N.det ∈ S := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro N _
    have cont : Continuous (fun v : Matrix3 × Matrix3 => (v.2+v.1).det - v.2.det) :=
      (ContinuousLinearMap.continuous_det.comp (continuous_snd.add continuous_fst)).sub
        (ContinuousLinearMap.continuous_det.comp continuous_snd)
    exact cont.continuousAt.eventually (by simpa using hs)
  filter_upwards [cap,low.eventually good] with x h test
  exact test _ (mem_closedBall.mpr ((dist_zero_right (A x)).trans_le h))

theorem near (hp : Function.Injective p) (k : Fin n) :
    ∀ᶠ x in 𝓝[≠] (p k), (∀ i, x ≠ p i) ∧ ∀ i, dist x (p k) ≤ dist x (p i) := by
  have c (i : Fin n) : ContinuousAt (fun x => dist x (p i)) (p k) := by fun_prop
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    by_cases e : k = i
    · subst i; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (hp.ne e)).filter_mono nhdsWithin_le_nhds
  apply eventually_all.mpr
  intro i
  by_cases e : k = i
  · subst i; exact Eventually.of_forall fun _ => le_rfl
  have strict := (c k).eventually_lt (c i) (by simpa using hp.ne e)
  exact (strict.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

theorem old (hp : Function.Injective p) (q : Fin n → ℝ) (k : Fin n) :
    ∀ᶠ x in 𝓝[≠] (p k),
      ‖dist x (p k)^3 • fderiv ℝ (field p q) x‖ ≤ 4 * ∑ i, |q i| := by
  filter_upwards [near hp k] with x h
  have off := h.1
  have low (i : Fin n) := dist_pos.mpr (off i)
  have le : dist x (p k)^3 * slope p q x ≤ ∑ i, |q i| := by
    rw [Conditioned.slope,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (h.2 i) 3)
      (by positivity)).trans ?_
    exact le_of_eq (mul_div_cancel₀ _ (pow_ne_zero _ (low i).ne'))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),fderiv_field off]
  have jac : ‖jacobian p q x‖ ≤ 4*slope p q x := by
    apply ContinuousLinearMap.opNorm_le_bound
    · unfold Conditioned.slope; positivity
    intro v
    rw [mul_assoc]
    exact jacobian_bound q off v
  exact (mul_le_mul_of_nonneg_left jac (by positivity)).trans (by linarith only [le])

theorem smooth (hp : Function.Injective p) (done : Q k = 0) :
    AnalyticAt ℝ (field p Q) (p k) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let P := p ∘ k.succAbove
    let R := Q ∘ k.succAbove
    have eq : field p Q = field P R := by
      funext y
      rw [field,field,Fin.sum_univ_succAbove (n := m) _ k]
      simp only [Electrostatics.weight,done,zero_div,zero_smul,zero_add,P,R,Function.comp_apply]
    rw [eq]
    exact analyticAt_field (fun j => hp.ne (k.succAbove_ne j).symm) R

theorem derivative (off : ∀ i, x ≠ p i) (q Q : Fin n → ℝ) (t : ℝ) :
    fderiv ℝ (field p (load q Q t)) x =
      (1-t) • fderiv ℝ (field p q) x + t • fderiv ℝ (field p Q) x := by
  have eq : field p (load q Q t) = (1-t) • field p q + t • field p Q := by
    funext y
    simp only [field_load,travel,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
      sub_smul,one_smul,smul_sub]
    abel
  have a := (analyticAt_field off q).differentiableAt
  have b := (analyticAt_field off Q).differentiableAt
  rw [eq,fderiv_add (a.const_smul _) (b.const_smul _),
    fderiv_const_smul a,fderiv_const_smul b]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteScaling
