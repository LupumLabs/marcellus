import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbSources

/-! # Uniform Hessian estimate in the shrinking disk

Write z = centre(t) + t h. At z the contribution of the nearby pole to
the Hessian is exactly c times the unit-source Hessian at h with pole u.
It has no t dependence. The second pole stays separated, and its Hessian
contribution tends to zero. All estimates are uniform over tangent directions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbLimit

open Electrostatics Challenge Offplane.Side PerturbSeed PerturbBall PerturbSources
open Filter Topology Set Metric Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y z : Space} {b t : ℝ}
  (A : Seed p q v x) (B : Seed p q v y)

/-- Physical observation at scaled displacement h. -/
def trial (t : ℝ) (h : Space) : Space := centre A t + t • h

/-- The nonsingularity conditions in the scaled variables. They extend to t = 0. -/
def Regular (t : ℝ) (h : Space) : Prop :=
  h ≠ A.u ∧ trial A t h ≠ pole B t ∧ ∀ j, trial A t h ≠ p j

/-- A formula for the charged second variation which is continuous through t = 0. -/
def variation (t : ℝ) (h w : Space) : ℝ :=
  A.c * bend A.u h w +
    (B.c * t ^ 3 * bend (pole B t) (trial A t h) w +
      ∑ j, q j * bend (p j) (trial A t h) w)

theorem regular_zero (ne : x ≠ y) : Regular A B 0 0 := by
  have hu : (0 : Space) ≠ A.u := by
    intro h
    have := A.unit
    rw [← h, norm_zero] at this
    exact zero_ne_one this
  simpa [Regular, trial, centre_zero, pole_zero, hu, ne] using (mem_iff.mp A.eq).1

theorem regular_near (ne : x ≠ y) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0, 0), Regular A B z.1 z.2 := by
  obtain ⟨hu, hn, hp⟩ := regular_zero A B ne
  have tr : Continuous (fun z : ℝ × Space => trial A z.1 z.2) := by
    unfold trial centre
    fun_prop
  have pl : Continuous (fun z : ℝ × Space => pole B z.1) := by
    unfold pole centre
    fun_prop
  refine Eventually.and (continuous_snd.continuousAt.eventually (eventually_ne_nhds hu))
    (Eventually.and ?_ (eventually_all.mpr fun j => ?_))
  · have h := (tr.sub pl).tendsto ((0, 0) : ℝ × Space)
    exact (h.eventually (eventually_ne_nhds (sub_ne_zero.mpr hn))).mono
      fun _ hz => sub_ne_zero.mp hz
  · exact (tr.tendsto (0, 0)).eventually (eventually_ne_nhds (hp j))

theorem off (ht : 0 < t) {h : Space} (hr : Regular A B t h) :
    ∀ j, trial A t h ≠ sites A B t j := by
  rw [off_iff]
  refine ⟨fun eq => hr.1 ?_, hr.2⟩
  rw [trial, pole] at eq
  have he : t • h = t • A.u := add_left_cancel eq
  simpa only [inv_smul_smul₀ ht.ne'] using congrArg (fun z : Space => t⁻¹ • z) he

theorem variation_eq (ht : 0 < t) {h : Space} (hr : Regular A B t h) (w : Space) :
    iteratedFDeriv ℝ 2 (potential (strengths A B t) (sites A B t)) (trial A t h) ![w, w] =
      variation A B t h w := by
  rw [hessian_eq_sum (off A B ht hr)]
  simp only [sites, strengths, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, variation]
  congr 1
  have diff : trial A t h - pole A t = t • (h - A.u) := by
    rw [trial, pole, add_sub_add_left_eq_sub, smul_sub]
  have D : dist (trial A t h) (pole A t) = t * dist h A.u := by
    rw [dist_eq_norm, diff, norm_smul, Real.norm_of_nonneg ht.le, dist_eq_norm]
  have nz := dist_ne_zero.mpr hr.1
  rw [bend, D, diff, real_inner_smul_left, bend]
  field_simp

theorem variation_zero (w : Space) :
    variation A B 0 0 w = iteratedFDeriv ℝ 2 (potential q p) x ![w, w] +
      A.c * (3 * ⟪w, A.u⟫ ^ 2 - ‖w‖ ^ 2) := by
  rw [hessian_eq_sum (mem_iff.mp A.eq).1]
  simp only [variation, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
    zero_mul, zero_add, trial, centre_zero, zero_smul, add_zero]
  rw [add_comm, bend, zero_sub, inner_neg_left, neg_sq, dist_zero_left, A.unit, real_inner_comm]
  simp

private theorem bend_cont {E : Type*} [TopologicalSpace E] {a : E} {P X W : E → Space}
    (hp : ContinuousAt P a) (hx : ContinuousAt X a) (hw : ContinuousAt W a)
    (ne : X a ≠ P a) : ContinuousAt (fun z => bend (P z) (X z) (W z)) a := by
  have hn := dist_ne_zero.mpr ne
  unfold bend
  exact ((continuousAt_const.mul (((hx.sub hp).inner hw).pow 2)).div
    ((hx.dist hp).pow 5) (pow_ne_zero _ hn)).sub
    ((hw.norm.pow 2).div ((hx.dist hp).pow 3) (pow_ne_zero _ hn))

theorem variation_cont (ne : x ≠ y) (w : Space) :
    ContinuousAt (fun z : (ℝ × Space × ℝ) × Space =>
      variation A B z.1.1 z.1.2.1 z.2) ((0, 0, 0), w) := by
  have ht : Continuous (fun z : (ℝ × Space × ℝ) × Space => trial A z.1.1 z.1.2.1) := by
    unfold trial centre
    fun_prop
  have hb : Continuous (fun z : (ℝ × Space × ℝ) × Space => pole B z.1.1) := by
    unfold pole centre
    fun_prop
  obtain ⟨hu, hn, hp⟩ := regular_zero A B ne
  let a : (ℝ × Space × ℝ) × Space := ((0, 0, 0), w)
  have c : ContinuousAt (fun z : (ℝ × Space × ℝ) × Space => z.2) a := by fun_prop
  have h₁ : ContinuousAt (fun z : (ℝ × Space × ℝ) × Space => z.1.2.1) a := by fun_prop
  have h₂ : ContinuousAt (fun z : (ℝ × Space × ℝ) × Space => B.c * z.1.1 ^ 3) a := by
    fun_prop
  have f := bend_cont (P := fun _ => A.u) continuousAt_const h₁ c hu
  have g := bend_cont hb.continuousAt ht.continuousAt c hn
  have k (j : Fin n) := bend_cont (P := fun _ => p j) continuousAt_const ht.continuousAt c (hp j)
  let term (j : Fin n) (z : (ℝ × Space × ℝ) × Space) :=
    q j * bend (p j) (trial A z.1.1 z.1.2.1) z.2
  have sum : ContinuousAt (fun z => ∑ j, term j z) a :=
    tendsto_finsetSum (f := term) (a := fun j => term j a) _ fun j _ =>
      (tendsto_const_nhds (x := q j)).mul (k j)
  exact ((continuousAt_const (y := A.c)).mul f).add ((h₂.mul g).add sum)

theorem uniform (ne : x ≠ y) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ z ∈ closedBall (centre A t) (t * ε), Bound (sites A B t) (strengths A B t) v z δ := by
  let C := sphere (0 : Space) 1 ∩ {w | ⟪v, w⟫ = 0}
  have cpt : IsCompact C := (isCompact_sphere ..).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have near : ∀ᶠ z : ℝ × Space × ℝ in 𝓝 (0, 0, 0),
      ∀ w ∈ C, variation A B z.1 z.2.1 w < -z.2.2 := by
    refine cpt.eventually_forall_of_forall_eventually fun w hw => ?_
    have lt : variation A B 0 0 w < -(0 : ℝ) := by
      rw [variation_zero, neg_zero]
      apply A.negative w hw.2
      exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw.1).trans_ne one_ne_zero)
    exact (variation_cont A B ne w).eventually_lt (by fun_prop) lt
  have aux : ∀ᶠ z : ℝ × Space × ℝ in 𝓝 (0, 0, 0), Regular A B z.1 z.2.1 := by
    have hc : Continuous (fun z : ℝ × Space × ℝ => (z.1, z.2.1)) := by fun_prop
    exact (hc.tendsto (0, 0, 0)).eventually (regular_near A B ne)
  obtain ⟨r, hr, hrule⟩ := Metric.eventually_nhds_iff_ball.mp (aux.and near)
  have h₁ : 0 < r / 2 := by positivity
  have h₂ : r / 2 < r := by linarith
  refine ⟨r / 2, r / 2, h₁, h₁, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with t ht tr
  have tp : 0 < t := ht
  intro z hz
  let h := t⁻¹ • (z - centre A t)
  have eq : z = trial A t h := by
    rw [trial, show h = _ from rfl, smul_inv_smul₀ tp.ne', add_sub_cancel]
  have le : ‖h‖ ≤ r / 2 := by
    rw [show h = _ from rfl, norm_smul, norm_inv, Real.norm_of_nonneg tp.le,
      inv_mul_le_iff₀ tp, ← dist_eq_norm]
    exact hz
  have mem : (t, h, r / 2) ∈ ball ((0, 0, 0) : ℝ × Space × ℝ) r := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right,
      dist_zero_right, Real.norm_of_nonneg tp.le, Real.norm_of_nonneg h₁.le,
      max_lt_iff, max_lt_iff]
    exact ⟨tr, le.trans_lt h₂, h₂⟩
  obtain ⟨reg, test⟩ := hrule _ mem
  rw [eq]
  refine bound_of_unit (off A B tp reg) fun w hw hu => ?_
  rw [variation_eq A B tp reg]
  exact test w ⟨mem_sphere_zero_iff_norm.mpr hu, hw⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbLimit
