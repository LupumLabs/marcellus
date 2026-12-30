import Max.Hypotheses.PolyMax.Circles.Rigidity
import Max.Hypotheses.PolyMax.Circles.Field

/-! # Spatial orders of the paired equilibrium circles

On a ray in the testing plane the parameter changes to first order in
some direction, except at a collapsed endpoint. There it changes to
second order in every nonzero direction.
-/

namespace Max.Hypotheses.PolyMax.Circles

open Electrostatics Filter Topology
open scoped ENat

set_option autoImplicit false
noncomputable section

def contact (t : ℝ) : ℕ := if t ^ 2 = 1 then 2 else 1

private def linearTerm (x v : Space) : ℝ :=
  2 * v 0 - parameter x * (2 * x 0 * v 0 + 2 * x 2 * v 2)

private def quadraticTerm (x v : Space) : ℝ :=
  -parameter x * (v 0 ^ 2 + v 2 ^ 2)

private def remainder (x v : Space) (s : ℝ) : ℝ :=
  if parameter x ^ 2 = 1 then quadraticTerm x v
  else linearTerm x v + s * quadraticTerm x v

private theorem parameter_scale (x : Space) : parameter x * scale x = 2 * x 0 :=
  div_mul_cancel₀ _ (scale_pos x).ne'

private theorem factor_parameter {x : Space} (hx : x 1 = 0) (v : Space) (s : ℝ) :
    parameter (x + s • v) - parameter x =
      s ^ contact (parameter x) * (remainder x v s / scale (x + s • v)) := by
  rw [← mul_left_inj' (scale_pos (x + s • v)).ne', sub_mul, parameter_scale,
    mul_assoc, div_mul_cancel₀ _ (scale_pos _).ne']
  have h : 2 * (x + s • v) 0 - parameter x * scale (x + s • v) =
      s * (linearTerm x v + s * quadraticTerm x v) := by
    have e := parameter_scale x
    simp only [linearTerm, quadraticTerm, scale, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at e ⊢
    linear_combination -e
  rw [h, contact, remainder]
  split
  · rename_i he
    have a := (fiber_endpoint he).mp (show x ∈ fiber (parameter x) from ⟨hx, rfl⟩)
    have e₀ : x 0 = parameter x := congrArg (fun y : Space => y 0) a
    have e₂ : x 2 = 0 := congrArg (fun y : Space => y 2) a
    unfold linearTerm
    rw [e₀, e₂]
    linear_combination -2 * s * v 0 * he
  · rw [pow_one]

private theorem some_direction (x : Space) :
    ∃ v : Space, v 1 = 0 ∧ remainder x v 0 ≠ 0 := by
  by_cases h : parameter x ^ 2 = 1
  · have nz : parameter x ≠ 0 := by intro e; simp [e] at h
    exact ⟨!₂[1,0,0], rfl, by simp [remainder, h, quadraticTerm, nz]⟩
  by_cases a : parameter x * x 0 = 1
  · have b : parameter x * x 2 ≠ 0 := by
      intro e
      apply h
      have d := parameter_scale x
      unfold scale at d
      linear_combination parameter x * d - (parameter x * x 0 - 1) * a - (parameter x * x 2) * e
    refine ⟨!₂[0,0,1], rfl, ?_⟩
    simp [remainder, h, linearTerm]
    exact ⟨left_ne_zero_of_mul b, right_ne_zero_of_mul b⟩
  refine ⟨!₂[1,0,0], rfl, ?_⟩
  simp [remainder, h, linearTerm]
  intro e
  apply a
  linarith

variable {ι : Type*} [Fintype ι] {u c : ι → ℝ} {x : Space} {k : ℕ}

private theorem ray_limit (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (hx : x 1 = 0)
    {g : ℝ → ℝ} (hg : ContinuousAt g (parameter x))
    (fac : ∀ᶠ z in 𝓝 (parameter x), test u c z = (z - parameter x) ^ k • g z)
    {v : Space} (hv : v 1 = 0) :
    RayLimit (field (site u) (charge c)) x (contact (parameter x) * k) v
      ((-2 * scale x ^ (-(3/2 : ℝ)) *
        ((remainder x v 0 / scale x) ^ k * g (parameter x))) • normal) := by
  have ray : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds (x := v)))
  have sc := (show Continuous scale by unfold scale; fun_prop).continuousAt.tendsto.comp ray
  have par := (show ContinuousAt parameter x by
    unfold parameter
    exact (by fun_prop : ContinuousAt (fun y : Space => 2 * y 0) x).div
      (by unfold scale; fun_prop) (scale_pos x).ne').tendsto.comp ray
  have rem : ContinuousAt (remainder x v) 0 := by
    unfold remainder
    split <;> fun_prop
  have power := sc.rpow_const (p := -(3/2 : ℝ)) (Or.inl (scale_pos x).ne')
  have val := (((rem.tendsto.mono_left nhdsWithin_le_nhds).div sc (scale_pos x).ne').pow k).mul
    (hg.tendsto.comp par)
  apply ((power.const_mul (-2)).mul val |>.smul (tendsto_const_nhds (x := normal))).congr'
  filter_upwards [par.eventually fac, self_mem_nhdsWithin] with t ht tp
  change 0 < t at tp
  simp only [Pi.div_apply, Function.comp_apply] at ht ⊢
  rw [field_plane hu (by simp [hx, hv]), ht, factor_parameter hx, smul_eq_mul, smul_smul,
    mul_pow, ← pow_mul]
  congr 1
  field_simp


/-- A scalar zero of order k produces full spatial order k on an interior
fiber and order 2k at either endpoint. The conclusion also covers k = 0. -/
theorem test_order_spatial (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (hx : x 1 = 0)
    (ord : analyticOrderAt (test u c) (parameter x) = (k : ℕ∞)) :
    (∀ j < contact (parameter x) * k, iteratedFDeriv ℝ j (field (site u) (charge c)) x = 0) ∧
      iteratedFDeriv ℝ (contact (parameter x) * k) (field (site u) (charge c)) x ≠ 0 := by
  have an : AnalyticAt ℝ (test u c) (parameter x) :=
    analytic_profile hu _ _ (parameter_mem x)
  obtain ⟨g, hg, nz, fac⟩ := an.analyticOrderAt_eq_natCast.mp ord
  have off := off_sites hu hx
  have away : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ site u i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (off i)
  refine spatial_order (analyticAt_field off (charge c))
    (away.mono fun _ hy => symmetric_fderiv_field hy _)
    (away.mono fun _ hy => trace_fderiv_field hy _)
    (fun _ hv => ⟨_, ray_limit hu hx hg.continuousAt fac hv⟩) ?_
  obtain ⟨v, hv, h⟩ := some_direction x
  refine ⟨v, _, ?_, ray_limit hu hx hg.continuousAt fac hv⟩
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Real.rpow_pos_of_pos (scale_pos x) _).ne')
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero h (scale_pos x).ne')) nz)) normal_ne_zero

end
end Max.Hypotheses.PolyMax.Circles
