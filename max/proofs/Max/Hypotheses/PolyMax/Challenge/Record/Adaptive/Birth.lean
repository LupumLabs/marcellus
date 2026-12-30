import Max.Hypotheses.PolyMax.Challenge.Record.Adaptive.Zoom
import Max.Hypotheses.PolyMax.Challenge.Record.Birth

/-! # The newborn equilibrium passes the adaptive test at one bit

In units of the separation the two observation distances tend to
c/|1−c| and 1/|1−c|. The mass ratio tends to c. Thus the strict
one-bit margin reduces to 1+c < 2 max(1,c).
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Birth Conditioned

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space} {i : Fin n}
    {c t b : ℝ}

private theorem strict_margin (pos : 0 < t) (hc : 0 < c) (hne : 1-c ≠ 0)
    (rel : t / c^2 = t - b) :
    let u := c * |1-c|⁻¹
    let v := |1-c|⁻¹
    t / u^3 + (t-b) / v^3 < 2 * max u v * |t / u^3 - (t-b) / v^3| := by
  intro u v
  have hv : 0 < v := inv_pos.mpr (abs_pos.mpr hne)
  have hu : 0 < u := mul_pos hc hv
  let m := t / u^3
  have hm : 0 < m := by unfold m; positivity
  have eq : (t-b) / v^3 = c*m := by
    rw [← rel]
    change t / c^2 / v^3 = c * (t / (c*v)^3)
    field_simp
  have le : 1+c < 2*max c 1 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hne) with lt|lt <;>
      linarith [le_max_left c 1,le_max_right c 1]
  have big : max u v = max c 1 * v := by rw [max_mul_of_nonneg _ _ hv.le,one_mul]
  have inv : v * |1-c| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hne)
  rw [eq,big,show t/u^3 - c*m = (1-c)*m by unfold m; ring,abs_mul,abs_of_pos hm]
  calc
    _ = (1+c)*m := by unfold m; ring
    _ < (2*max c 1)*m := mul_lt_mul_of_pos_right le hm
    _ = _ := by linear_combination -2 * max c 1 * m * inv

private theorem limits {y : ℝ → Space} (he : ‖e‖ = 1) (hc : 0 < c) (hne : 1-c ≠ 0)
    (lim : Tendsto (fun s : ℝ => s⁻¹ • (y s - p i)) (𝓝[≠] 0) (𝓝 ((1-c)⁻¹ • e))) :
    Tendsto (fun s => dist (y s) (shift p i e s 0) / |s|) (𝓝[≠] 0) (𝓝 (c * |1-c|⁻¹)) ∧
    Tendsto (fun s => dist (y s) (shift p i e s i.succ) / |s|) (𝓝[≠] 0) (𝓝 |1-c|⁻¹) := by
  have a := (lim.sub (tendsto_const_nhds (x := e))).norm
  have eq : (1-c)⁻¹ • e - e = (c*(1-c)⁻¹) • e := by
    rw [show c*(1-c)⁻¹ = (1-c)⁻¹-1 by field_simp; ring,sub_smul,one_smul]
  rw [eq,norm_smul,he,mul_one,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hc] at a
  constructor
  · refine a.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have nz : s ≠ 0 := hs
    change ‖s⁻¹ • (y s - p i) - e‖ = _
    rw [shift_zero,dist_eq_norm,← sub_sub,div_eq_inv_mul,← abs_inv,← Real.norm_eq_abs,
      ← norm_smul,smul_sub _ (y s - p i),inv_smul_smul₀ nz]
  simpa only [norm_smul,Real.norm_eq_abs,abs_inv,he,mul_one,shift_succ,
    div_eq_inv_mul,dist_eq_norm] using lim.norm

/-- The strict open test is useful for further perturbation and integer dilation. -/
theorem birth_ahead (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0) (he : ‖e‖ = 1) :
    ∀ᶠ t in atTop, ∃ y : ℝ → Space, Tendsto y (𝓝[≠] 0) (𝓝 (p i)) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℝ), Nondegenerate (shift p i e s) (split q i t) (y s) ∧
        Ahead (shift p i e s) (split q i t) (y s) 0 i.succ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (q i),ratio_spec hi,
    birth_asymptotic hp i hi he zero_lt_one] with t ht big spec born
  obtain ⟨hc,hne,rel⟩ := spec
  obtain ⟨y,near,reg,_,lim⟩ := born
  have pos := inv_pos.mpr (abs_pos.mpr hne)
  obtain ⟨a,b⟩ := limits he hc hne lim
  have ahead := ahead_of_zoom hp he ht big near (mul_pos hc pos) pos a b
    (strict_margin ht hc hne rel)
  exact ⟨y,near,(reg.and ahead).mono fun _ h => ⟨h.1.1,h.2⟩⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
