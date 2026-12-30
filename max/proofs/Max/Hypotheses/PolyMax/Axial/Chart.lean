import Max.Hypotheses.PolyMax.Axial.Kernel

/-! # Moving one pole to infinity

Use the chart with coordinate `(x - b)⁻¹`. The term at the chosen pole
becomes constant after removal of a common nonvanishing analytic factor.
Every other pole is finite in the new chart, which is regular at zero.
-/

namespace Max.Hypotheses.PolyMax.Axial

open Finset Filter Topology

set_option autoImplicit false
noncomputable section

def chart (b x : ℝ) := (x - b)⁻¹

theorem chart_injective (b : ℝ) : Function.Injective (chart b) :=
  inv_injective.comp sub_left_injective

variable {ι : Type*} {I : Finset ι} {a c : ι → ℝ} {m : ℕ} {i : ι} {x : ℝ}

def rescale (a c : ι → ℝ) (m : ℕ) (b : ℝ) (j : ι) :=
  c j * kernel m (b - a j)

private theorem kernel_transform (m : ℕ) {a b x : ℝ} (ne : b ≠ a) (hx : x ≠ b) :
    kernel m (x - a) =
      kernel m (x - b) * (kernel m (b - a) * kernel m (chart b x - chart b a)) := by
  rw [← kernel_mul, ← kernel_mul]
  congr 1
  have h := sub_ne_zero.mpr ne.symm
  have h' := sub_ne_zero.mpr hx
  unfold chart
  field_simp
  ring

/-- Inversion preserves the order of every ordinary zero. -/
theorem order_in_chart [DecidableEq ι] (hi : i ∉ I)
    (sep : ∀ j ∈ I, a i ≠ a j) (away : ∀ j ∈ insert i I, x ≠ a j)
    (c : ι → ℝ) (m : ℕ) :
    analyticOrderAt (reciprocalSum (insert i I) a c m) x =
      analyticOrderAt (fun s => c i +
        reciprocalSum I (chart (a i) ∘ a) (rescale a c m (a i)) m s) (chart (a i) x) := by
  let J := chart (a i)
  let u (y) := kernel m (y - a i)
  let f (s) := c i + reciprocalSum I (J ∘ a) (rescale a c m (a i)) m s
  have hx := away i (mem_insert_self _ _)
  have hn := sub_ne_zero.mpr hx
  have eq : reciprocalSum (insert i I) a c m =ᶠ[𝓝 x] u * (f ∘ J) := by
    filter_upwards [isOpen_ne.eventually_mem hx] with y hy
    simp only [reciprocalSum, sum_insert hi, Pi.mul_apply, Function.comp_apply, f, u,
      rescale, mul_add, mul_sum]
    rw [mul_comm (c i)]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [kernel_transform m (sep j hj) hy]
    unfold J
    ring
  have hj : AnalyticAt ℝ J x := (analyticAt_id.sub analyticAt_const).inv hn
  have dj : deriv J x ≠ 0 := by
    have d := ((hasDerivAt_id' x).sub_const (a i)).fun_inv hn
    exact d.deriv.trans_ne (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hn))
  have au : AnalyticAt ℝ u x := (analytic_kernel m hn).comp
    (f := fun y => y - a i) (analyticAt_id.sub analyticAt_const)
  have good : ∀ j ∈ I, J x ≠ (J ∘ a) j :=
    fun j hj => (chart_injective _).ne (away j (mem_insert_of_mem hj))
  have af : AnalyticAt ℝ f (J x) := analyticAt_const.add (analytic_sum good _ _)
  rw [analyticOrderAt_congr eq, analyticOrderAt_mul au (af.comp hj),
    au.analyticOrderAt_eq_zero.mpr (kernel_ne_zero m hn), zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hj dj]
/-- In the chart at infinity the homogenized linear forms are `1 - t * a i`. -/
def atInfinity (I : Finset ι) (a c : ι → ℝ) (m : ℕ) (t : ℝ) :=
  ∑ i ∈ I, c i * kernel m (1 - t * a i)

theorem analytic_infinity (I : Finset ι) (a c : ι → ℝ) (m : ℕ) :
    AnalyticAt ℝ (atInfinity I a c m) 0 := by
  refine analyticAt_fun_sum I (f := fun i t => c i * kernel m (1 - t * a i)) fun i _ => ?_
  have hn : 1 - 0 * a i ≠ 0 := by simp
  exact analyticAt_const.mul ((analytic_kernel m hn).comp
    (f := fun t => 1 - t * a i) (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)))

/-- The new origin records precisely the old order at infinity. -/
theorem order_at_infinity [DecidableEq ι] (hi : i ∉ I)
    (sep : ∀ j ∈ I, a i ≠ a j) (c : ι → ℝ) (m : ℕ) :
    analyticOrderAt (atInfinity (insert i I) a c m) 0 =
      analyticOrderAt (fun s => c i +
        reciprocalSum I (chart (a i) ∘ a) (rescale a c m (a i)) m s) 0 := by
  let v (s : ℝ) := 1 + s * a i
  let J (s : ℝ) := s / v s
  let u (s) := kernel m (v s)
  let f := atInfinity (insert i I) a c m
  have v0 : v 0 = 1 := by simp [v]
  have j0 : J 0 = 0 := by simp [J]
  have eq : (fun s => c i + reciprocalSum I (chart (a i) ∘ a) (rescale a c m (a i)) m s)
      =ᶠ[𝓝 0] u * (f ∘ J) := by
    have vc : Continuous v := by unfold v; fun_prop
    filter_upwards [vc.continuousAt.eventually_ne (v0.trans_ne one_ne_zero)] with s hs
    have split (j) : v s * (1 - J s * a j) = 1 + s * (a i - a j) := by
      unfold J
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hs]
      unfold v
      ring
    simp only [reciprocalSum, Function.comp_apply, rescale, Pi.mul_apply, u, f,
      atInfinity, sum_insert hi, mul_add, mul_sum]
    have leading : kernel m (v s) * (c i * kernel m (1 - J s * a i)) = c i := by
      rw [mul_left_comm, ← kernel_mul, split]
      simp [kernel]
    rw [leading]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [mul_left_comm (kernel m (v s)), ← kernel_mul, split, mul_assoc, ← kernel_mul]
    have hn := sub_ne_zero.mpr (sep j hj).symm
    congr 2
    unfold chart
    field_simp
    ring
  have hv : AnalyticAt ℝ v 0 := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hn := v0.trans_ne one_ne_zero
  have hj : AnalyticAt ℝ J 0 := analyticAt_id.div hv hn
  have dj : deriv J 0 ≠ 0 := by
    have d := (hasDerivAt_id' (0 : ℝ)).div (hv.differentiableAt.hasDerivAt) hn
    simp only [zero_mul, sub_zero, one_mul, v0, one_pow, div_one] at d
    exact d.deriv.trans_ne one_ne_zero
  have au : AnalyticAt ℝ u 0 := (analytic_kernel m hn).comp hv
  have af : AnalyticAt ℝ f (J 0) := j0.symm ▸ analytic_infinity _ _ _ _
  rw [analyticOrderAt_congr eq, analyticOrderAt_mul au (af.comp hj),
    au.analyticOrderAt_eq_zero.mpr (kernel_ne_zero m hn), zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hj dj, j0]

end
end Max.Hypotheses.PolyMax.Axial
