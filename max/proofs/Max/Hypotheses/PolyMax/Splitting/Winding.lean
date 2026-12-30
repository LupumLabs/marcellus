import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Stability of a transverse complex power under continuous perturbations -/

namespace Max.Hypotheses.PolyMax

open Metric Set
open scoped Real

set_option autoImplicit false
noncomputable section

/-- A positive integral power admits no continuous logarithm on a
circle centered at its zero. -/
theorem no_log_power {g : ℂ → ℂ} {r : ℝ} {n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hc : ContinuousOn g (sphere 0 r))
    (hg : ∀ z ∈ sphere (0 : ℂ) r, Complex.exp (g z) = z ^ n) : False := by
  let c (t : ℝ) := (r : ℂ) * Complex.exp (t * Complex.I)
  have hc0 : c 0 = r := by simp [c]
  have mem (t) : c t ∈ sphere (0 : ℂ) r := by
    simp [c, abs_of_pos hr]
  have lift : EqOn (g ∘ c) (fun t : ℝ => g r + n * ((t : ℂ) * Complex.I)) univ := by
    refine Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_univ
      (hc.comp (by unfold c; fun_prop) fun t _ => mem t)
      (by fun_prop) (fun t _ => Subtype.ext ?_) (a := (0 : ℝ)) (mem_univ _) (by simp [hc0])
    change Complex.exp (g (c t)) = Complex.exp (g r + n * ((t : ℂ) * Complex.I))
    rw [hg _ (mem t), Complex.exp_add, hg _ (hc0 ▸ mem 0), Complex.exp_nat_mul]
    exact mul_pow _ _ _
  have loop := lift (mem_univ (2 * π))
  simp only [Function.comp_apply, c, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I, mul_one, left_eq_add] at loop
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)) loop

/-- A continuous disk map close to a nonconstant power on one interior
circle has a zero. No holomorphicity of the perturbation is required. -/
theorem exists_zero_near_power {f : ℂ → ℂ} {r R : ℝ} {n : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hlt : r < R) (hf : ContinuousOn f (ball 0 R))
    (near : ∀ z ∈ sphere (0 : ℂ) r, ‖f z - z ^ n‖ < r ^ n) :
    ∃ z ∈ ball (0 : ℂ) R, f z = 0 := by
  by_contra! nz
  let U := ball (0 : ℂ) R
  letI : ContractibleSpace U := (convex_ball (0 : ℂ) R).contractibleSpace
    ⟨0,mem_ball_self (hr.trans hlt)⟩
  have sc : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  obtain ⟨l,cl,hl⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc isOpen_ball hf
    (by rintro ⟨z,hz,eq⟩; exact nz z hz eq)
  have sub : sphere (0 : ℂ) r ⊆ U := sphere_subset_ball hlt
  have ne (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : z ^ n ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (hr.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm))
  have slit (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : f z / z ^ n ∈ Complex.slitPlane := by
    have hh : ‖(f z - z ^ n) / z ^ n‖ < 1 := by
      rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.mp hz, div_lt_one (by positivity)]
      exact near z hz
    simpa [sub_div, div_self (ne z hz)] using Complex.mem_slitPlane_of_norm_lt_one hh
  refine no_log_power (g := fun z => l z - Complex.log (f z / z ^ n)) hr hn
    ((cl.mono sub).sub ?_) ?_
  · intro z hz
    apply (continuousAt_clog (slit z hz)).comp_continuousWithinAt (f := fun z => f z / z ^ n)
    exact ((hf.mono sub) z hz).div (continuousAt_id.continuousWithinAt.pow _) (ne z hz)
  · intro z hz
    rw [Complex.exp_sub, show Complex.exp (l z) = f z from hl (sub hz),
      Complex.exp_log (div_ne_zero (nz _ (sub hz)) (ne z hz))]
    field_simp [nz _ (sub hz), ne z hz]

end
end Max.Hypotheses.PolyMax
