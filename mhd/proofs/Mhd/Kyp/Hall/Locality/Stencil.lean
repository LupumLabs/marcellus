import Mhd.Kyp.Hall.Locality.StencilStorage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A common rate at a prescribed physical radius

The scaled Chebyshev residual oscillates in the interval from -1 to 1
on all live frequencies. Its value at the excluded frequency zero grows
as the hyperbolic cosine of π times the radius fraction.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Mhd.HallCycle Polynomial.Chebyshev

namespace Stencil

/-- The product has zero slope at zero and nonpositive second derivative. -/
private theorem cos_cosh_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π/2) :
    cos t * cosh t ≤ 1 := by
  let f (x : ℝ) := cos x * cosh x
  let g (x : ℝ) := -sin x * cosh x + cos x * sinh x
  have h (x : ℝ) : HasDerivAt f (g x) x := (hasDerivAt_cos x).mul (hasDerivAt_cosh x)
  have k (x : ℝ) : HasDerivAt g (-2*sin x*sinh x) x := by
    convert! (((hasDerivAt_sin x).neg.mul (hasDerivAt_cosh x)).add
      ((hasDerivAt_cos x).mul (hasDerivAt_sinh x))) using 1
    simp only [Pi.neg_apply]
    ring
  have mid : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x => (k x).continuousAt).continuousOn
      (fun x _ => (k x).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨lo,hi⟩ := Set.mem_Icc.mp (interior_subset hx)
    have s := sin_nonneg_of_nonneg_of_le_pi lo (by linarith [pi_pos])
    have v := sinh_nonneg_iff.mpr lo
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) s) v
  have last : AntitoneOn f (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
      (fun x _ => (h x).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    simpa [g] using mid (Set.left_mem_Icc.mpr ht) hx' hx'.1
  simpa [f] using last (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

private theorem image {t s : ℝ} (ht : 0 < t) (hu : t ≤ π/2)
    (hs : sin t ≤ s) (hv : s ≤ 1) :
    -1 ≤ cosh (2*t) - (cosh (2*t)+1)*s^2 ∧ cosh (2*t) - (cosh (2*t)+1)*s^2 ≤ 1 := by
  have h₀ := sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith [pi_pos])
  have h₁ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hu
  have h₂ := pow_le_pow_left₀ (mul_nonneg h₁ (cosh_pos t).le) (cos_cosh_le ht.le hu) 2
  have h₃ : cosh (2*t)+1 = 2*(cosh t)^2 := by
    rw [cosh_two_mul]
    linarith only [cosh_sq_sub_sinh_sq t]
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hs 2)
    (show 0 ≤ cosh (2*t)+1 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h₀.trans hs) hv 2)
    (show 0 ≤ cosh (2*t)+1 by positivity)
  refine ⟨by linarith only [h₅],?_⟩
  rw [mul_pow] at h₂
  have h₆ := congrArg (fun z => z*(cosh t)^2) (sin_sq_add_cos_sq t)
  have h₇ := congrArg (fun z => z*(sin t)^2) h₃
  linarith only [h₂,h₃,h₄,h₆,h₇]

private theorem bound {x : ℝ} (h : -1 ≤ x ∧ x ≤ 1) (d : ℕ) : |cheb x d| ≤ 1 := by
  rw [cheb,← cos_arccos h.1 h.2,T_real_cos]
  exact abs_cos_le_one _

/-- The normalized gain differs from 3/5 by at most 3/(5D). -/
theorem gain {t s D : ℝ} {d : ℕ} (ht : 0 < t) (hu : t ≤ π/2)
    (hs : sin t ≤ s) (hv : s ≤ 1) (hD : D = cosh (d*(2*t))) :
    let z := (3/5)/D * symbol (cosh (2*t)) s d
    1 + (D-6)/(5*D) ≤ 2*s^2*z ∧ 2*s^2*z ≤ 7/5 - (D-6)/(5*D) := by
  have h : cheb (cosh (2*t)) d = D := by
    rw [cheb,T_real_cosh,hD]
    push_cast
    rfl
  have hp : 0 < D := hD.symm ▸ cosh_pos _
  have he := symbol_spec (cosh (2*t)) s d
  rw [h] at he
  obtain ⟨lo,hi⟩ := abs_le.mp (bound (image ht hu hs hv) d)
  dsimp only
  constructor <;> field_simp <;> linarith only [he,lo,hi]

end Stencil

variable {m d : ℕ} [NeZero (2*m)] {l D : ℝ}

/-- A physical radius of `2*d` suffices when the Chebyshev denominator
exceeds six and the rate pays for the remaining gain margin. -/
theorem stencil_trial (hm : 3 ≤ m) (hl : 0 < l)
    (hD : D = cosh (d*(2*(π/m)))) (hd : 6 < D)
    (ht : 5/2 ≤ (D-6)/(5*D)*(l*sin (π/m)^2)^2) :
    ∃ B : Storage m, Radius (2*d) B ∧ Admissible B ∧ Strict 0 l B := by
  let t := π/(m:ℝ)
  let a := cosh (2*t)
  let b := (3/5)/D/l
  have hm' : (2:ℝ) < m := by exact_mod_cast show 2 < m by omega
  have hp : 0 < t := div_pos pi_pos (by linarith)
  have hu : t ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm'.le
  have hr : 0 < sin t := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have hδ : 0 < (D-6)/(5*D) := div_pos (by linarith) (by linarith)
  obtain ⟨w⟩ := waves_nonempty m
  refine ⟨Stencil.matrix m a b d,Stencil.radius _ _ _,w.of_action hm (Stencil.action w a b d) ?_⟩
  intro i hi
  obtain ⟨hs,hv⟩ := w.range hm i hi
  obtain ⟨lo,up⟩ := Stencil.gain hp hu hs hv hD
  rw [show b * Stencil.symbol a (w.s i) d =
      ((3/5)/D * Stencil.symbol a (w.s i) d)/l by unfold b; ring]
  refine Stencil.trial (hr.trans_le hs) hv hl hδ lo up (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hs 2) hl.le) 2) hδ.le

end
end Mhd.Kyp.Hall.Model.Cycle
