import Max.Hypotheses.PolyMax.Conditioned.Directional.Harmonic
import Mathlib.Analysis.Calculus.Taylor

/-! # A Taylor polynomial with geometric error for each projection

The vector polynomial does not use the projection or the radius of the
ball. Thus one and the same polynomial can serve a whole family of
roots, even when their well-conditioned output coordinates differ.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Filter Topology Index Set
open scoped Real

set_option autoImplicit false
noncomputable section

variable {x y v : Space} {R B : ℝ} {f : Space → ℝ}

private def diag (f : Space → ℝ) (x v : Space) (d : ℕ) :=
  iteratedFDeriv ℝ d f x (fun _ => v)

private theorem diag_succ (h : Harm f x) (v : Space) (d : ℕ) :
    diag f x v (d+1) = diag (directional f v) x v d := by
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have a := h.smooth.fderiv_right (m := ⊤) (by simp)
  change iteratedFDeriv ℝ (d+1) f x _ = iteratedFDeriv ℝ d (A ∘ fderiv ℝ f) x _
  rw [iteratedFDeriv_succ_apply_right, A.iteratedFDeriv_comp_left a le_top]
  rfl

private theorem diag_bound (v : Space) (hr : 0 < R) (d : ℕ)
    (h : ∀ z, dist x z ≤ d * R → Harm f z)
    (small : ∀ z, dist x z ≤ d * R → |f z| ≤ B) :
    |diag f x v d| ≤ (256 * ‖v‖ / R)^d * B := by
  induction d generalizing f B with
  | zero =>
    simpa [diag] using small x (by simp)
  | succ d ih =>
    rw [Nat.cast_succ] at h small
    have sub {z w : Space} (hz : dist x z ≤ d * R) (hw : dist z w ≤ R) :
        dist x w ≤ (d + 1 : ℝ) * R := by linarith [dist_triangle x z w]
    have hx := h x (by rw [dist_self]; positivity)
    rw [diag_succ hx, pow_succ, mul_assoc]
    exact ih (fun z hz => (h z (sub hz (by rw [dist_self]; positivity))).deriv v)
      fun z hz => Harm.bound hr (fun _ hw => h _ (sub hz hw))
        (fun _ hw => small _ (sub hz hw)) v

private theorem line_deriv (x v : Space) {t : ℝ} (h : Harm f (x + t • v)) (d : ℕ) :
    iteratedDeriv d (fun s : ℝ => f (x + s • v)) t = diag f (x + t • v) v d := by
  induction d generalizing f with
  | zero => simp [diag]
  | succ d ih =>
    have line (s : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
    have germ : deriv (fun s : ℝ => f (x + s • v)) =ᶠ[𝓝 t]
        fun s => directional f v (x + s • v) := by
      filter_upwards [(line t).continuousAt.eventually h.eventually] with s hs
      exact ((hs.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (line s)).deriv
    rw [iteratedDeriv_succ', germ.iteratedDeriv_eq, diag_succ h, ih (h.deriv v)]

private theorem expansion (x v : Space) (d : ℕ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Harm f (x + t • v)) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      f (x + v) - (∑ j ∈ Finset.range d, diag f x v j / (j.factorial : ℝ)) =
        diag f (x + t • v) v d / (d.factorial : ℝ) := by
  cases d with
  | zero => exact ⟨1,by simp,by simp [diag]⟩
  | succ d =>
    let g : ℝ → ℝ := fun s => f (x + s • v)
    rw [← uIcc_of_le zero_le_one] at h ⊢
    have smooth (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ ⊤ g t :=
      (h t ht).smooth.comp t (f := fun s : ℝ => x + s • v) (by fun_prop)
    have sm : ContDiffOn ℝ (d+1) g (uIcc 0 1) :=
      fun t ht => ((smooth t ht).of_le le_top).contDiffWithinAt
    obtain ⟨t,ht,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv zero_ne_one sm
    have ht' : t ∈ uIcc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have uniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact uniqueDiffOn_Icc zero_lt_one
    have poly : taylorWithinEval g d (uIcc 0 1) 0 1 =
        ∑ j ∈ Finset.range (d+1), diag f x v j / (j.factorial : ℝ) := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [iteratedDerivWithin_eq_iteratedDeriv uniq ((smooth _ left_mem_uIcc).of_le le_top)
        left_mem_uIcc, smul_eq_mul]
      dsimp only [g]
      rw [line_deriv x v (h _ left_mem_uIcc), zero_smul, add_zero, sub_zero, one_pow]
      ring
    refine ⟨t,ht',?_⟩
    rw [poly] at eq
    simpa only [g, one_smul, sub_zero, one_pow, mul_one, line_deriv x v (h _ ht')] using eq

private theorem growth (d : ℕ) : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ 4 ^ d := by
  have e : Real.exp 1 ≤ 4 := by
    have h : Real.exp (1/2) ≤ 2 := by
      have a := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
      norm_num at a
      exact a
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le h).trans_eq (by norm_num)
  refine (Real.pow_div_factorial_le_exp d (by positivity) d).trans ?_
  rw [← mul_one (d:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le e _

private theorem scalar_error (hr : 0 < R) (d : ℕ) (hd : 0 < d)
    (h : ∀ z, dist x z ≤ R → Harm f z)
    (small : ∀ z, dist x z ≤ R → |f z| ≤ B) (hv : ‖v‖ ≤ R/2) :
    |f (x+v) - (∑ j ∈ Finset.range d, diag f x v j / (j.factorial : ℝ))| ≤
      (2048 * ‖v‖ / R)^d * B := by
  have hb := (abs_nonneg _).trans (small x (by rw [dist_self]; positivity))
  have sub (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist x (x + t • v) ≤ R/2 := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  obtain ⟨t,ht,eq⟩ := expansion x v d fun s hs => h _ ((sub s hs).trans (by linarith))
  have dt : 0 < (d:ℝ) := by positivity
  have pos : 0 < R/(2*d) := by positivity
  have near (z : Space) (hz : dist (x + t • v) z ≤ (d:ℝ) * (R/(2*d))) :
      dist x z ≤ R := by
    rw [show (d:ℝ) * (R/(2*d)) = R/2 by field_simp] at hz
    linarith [dist_triangle x (x + t • v) z, sub t ht]
  rw [eq, abs_div, abs_of_pos (by positivity : 0 < (d.factorial : ℝ))]
  refine (div_le_div_of_nonneg_right
    (diag_bound v pos d (fun z hz => h z (near z hz)) (fun z hz => small z (near z hz)))
      (by positivity)).trans ?_
  calc
    _ = ((d:ℝ)^d / d.factorial) * (512 * ‖v‖ / R)^d * B := by
      rw [show 256 * ‖v‖ / (R/(2*d)) = (d:ℝ) * (512 * ‖v‖ / R) by field_simp; ring, mul_pow]
      ring
    _ ≤ 4^d * (512 * ‖v‖ / R)^d * B := by gcongr; exact growth d
    _ = _ := by rw [← mul_pow]; ring_nf

/-- The degree less than `d` Taylor polynomial on displacement vectors. -/
def approx (F : Space → Space) (x : Space) (d : ℕ) (v : Space) : Space :=
  ∑ j ∈ Finset.range d, (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F x (fun _ => v)

/-- One vector Taylor polynomial works simultaneously in all bounded projections. -/
theorem error {F : Space → Space} (hf : ContDiffAt ℝ ⊤ F x) (b : Space →L[ℝ] ℝ)
    (hr : 0 < R) (d : ℕ) (hd : 0 < d)
    (h : ∀ z, dist x z ≤ R → Harm (b ∘ F) z)
    (small : ∀ z, dist x z ≤ R → |b (F z)| ≤ B) (hv : ‖v‖ ≤ R/2) :
    |b (F (x+v) - approx F x d v)| ≤ (2048 * ‖v‖ / R)^d * B := by
  have e (j : ℕ) : diag (b ∘ F) x v j / (j.factorial : ℝ) =
      b ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F x (fun _ => v)) := by
    rw [diag, b.iteratedFDeriv_comp_left hf le_top, map_smul, smul_eq_mul, div_eq_inv_mul]
    rfl
  rw [map_sub, approx, map_sum]
  simpa only [e, Function.comp_apply] using scalar_error hr d hd h small hv

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
