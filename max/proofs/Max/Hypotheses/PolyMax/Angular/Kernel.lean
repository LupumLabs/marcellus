import Max.Hypotheses.PolyMax.Angular.Frame

/-! # A transverse circle representation of the Coulomb kernel -/

namespace Max.Hypotheses.PolyMax.Angular

open Complex Filter Topology Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem partial_fraction {d D T P Q Z A B ζ q : ℂ}
    (hd : d ≠ 0) (hD : D ≠ 0) (hT : T + d*D ≠ 0)
    (disc : T^2 - P*Q = (d*D)^2)
    (z : 2*d^2*Z = 2*T + P*ζ + Q*ζ⁻¹) (hz : Z ≠ 0)
    (a : A = -P / (T+d*D)) (b : B = -Q / (T+d*D))
    (hζ : ζ ≠ 0) (ha : 1-A*ζ ≠ 0) (hb : 1-B*ζ⁻¹ ≠ 0) :
    q / d / Z = q / D / (1-A*ζ) + q / D / (1-B*ζ⁻¹) - q / D := by
  have p : A * B = (T-d*D)/(T+d*D) := by
    rw [a,b]
    field_simp
    linear_combination -disc
  have prod : (1-A*ζ)*(1-B*ζ⁻¹) = 2*d^2*Z/(T+d*D) := by
    calc
      _ = 1 + A*B - (A*ζ+B*ζ⁻¹) := by field_simp; ring
      _ = _ := by rw [p,z,a,b]; ring_nf; field_simp; ring
  have num : 1 - B*ζ⁻¹ + (1-A*ζ) - (1-A*ζ)*(1-B*ζ⁻¹) = 2*d*D/(T+d*D) := by
    calc
      _ = 1 - A*B := by field_simp; ring
      _ = _ := by rw [p]; field_simp; ring
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  rw [show (q / D / (1-A*ζ) + q / D / (1-B*ζ⁻¹) - q/D) * ((1-A*ζ)*(1-B*ζ⁻¹)) =
      q/D * (1-B*ζ⁻¹ + (1-A*ζ) - (1-A*ζ)*(1-B*ζ⁻¹)) by
    generalize 1-A*ζ = U at ha ⊢
    generalize 1-B*ζ⁻¹ = V at hb ⊢
    field_simp, num, prod]
  field_simp

namespace Frame

variable (F : Frame) (a : Space) (h : ℝ)

def shift (y : Space) := y + h • F.u

def T (y : Space) := dist y a ^ 2 + h * ⟪F.u,y-a⟫

def trans (c : ℝ) (y : Space) : ℂ :=
  h * (I * (⟪F.v,y-a⟫ : ℂ) + c * (⟪F.w,y-a⟫ : ℂ))

def pole (c : ℝ) (y : Space) : ℂ :=
  -F.trans a h c y / ((F.T a h y + dist y a * dist (F.shift h y) a : ℝ) : ℂ)

variable {a h} {y : Space}

theorem shifted (far : |h| < dist y a) : 0 < dist (F.shift h y) a := by
  have d : dist y (F.shift h y) = |h| := by
    rw [dist_comm,dist_eq_norm,shift,add_sub_cancel_left,norm_smul,F.nu,mul_one,Real.norm_eq_abs]
  linarith [dist_triangle y (F.shift h y) a]

private theorem Tpos (far : |h| < dist y a) : 0 < F.T a h y := by
  have d := norm_inner_le_norm (𝕜 := ℝ) F.u (y-a)
  rw [Real.norm_eq_abs,F.nu,one_mul,← dist_eq_norm] at d
  have e := (mul_le_mul_of_nonneg_left d (abs_nonneg h)).trans_lt
    (mul_lt_mul_of_pos_right far ((abs_nonneg _).trans_lt far))
  rw [← abs_mul] at e
  unfold T
  nlinarith [neg_le_abs (h*⟪F.u,y-a⟫)]

private theorem disc :
    F.T a h y ^ 2 + h^2 * (⟪F.v,y-a⟫^2 + ⟪F.w,y-a⟫^2) =
      (dist y a * dist (F.shift h y) a)^2 := by
  have d : dist (F.shift h y) a ^ 2 = dist y a ^ 2 + 2*h*⟪F.u,y-a⟫ + h^2 := by
    rw [dist_eq_norm,shift,add_sub_right_comm,norm_add_sq_real,norm_smul,F.nu,
      Real.norm_eq_abs,real_inner_smul_right,real_inner_comm F.u,dist_eq_norm,mul_one,sq_abs]
    ring
  rw [mul_pow,d,T]
  have e := F.parseval (y-a)
  rw [← dist_eq_norm] at e
  linear_combination h^2 * e

theorem pole_small (far : |h| < dist y a) {c : ℝ} (hc : c^2 = 1) :
    ‖F.pole a h c y‖ < 1 := by
  have hd := mul_pos ((abs_nonneg _).trans_lt far) (F.shifted far)
  have hp := F.Tpos far
  have s : ‖F.trans a h c y‖^2 = h^2 * (⟪F.v,y-a⟫^2 + ⟪F.w,y-a⟫^2) := by
    rw [trans,norm_mul,mul_pow,Complex.norm_real, Real.norm_eq_abs, sq_abs,Complex.sq_norm,
      Complex.normSq_apply]
    congr 1
    simp
    linear_combination ⟪F.w,y-a⟫^2 * hc
  rw [pole,norm_div,norm_neg,Complex.norm_of_nonneg (add_pos hp hd).le,
    div_lt_one (add_pos hp hd)]
  apply lt_of_pow_lt_pow_left₀ 2 (add_pos hp hd).le
  rw [s]
  nlinarith [F.disc (a := a) (h := h) (y := y)]

def ratio (a : Space) (h : ℝ) (ζ : ℂ) (y : Space) : ℂ :=
  -(h : ℂ) * (F.proj ζ (y-a) / (dist y a : ℂ)^2)

def weight (a : Space) (q : ℝ) (y : Space) : ℂ := (q / dist y a : ℝ)

def kernel (a : Space) (q h : ℝ) (y : Space) (ζ : ℂ) : ℂ :=
  weight a q y / (1 - F.ratio a h ζ y)

theorem ratio_bound (far : |h| < dist y a) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖F.ratio a h ζ y‖ < 1 := by
  have d := (abs_nonneg _).trans_lt far
  have h₁ : ‖F.proj ζ (y-a)‖ ≤ dist y a := by
    rw [dist_eq_norm]
    exact (F.null ζ hζ).coord_norm_le F.nu _
  rw [ratio,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_div,norm_pow,
    Complex.norm_of_nonneg d.le]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg h)]

theorem kernel_split (far : |h| < dist y a) (q : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    F.kernel a q h y ζ =
      weight a q (F.shift h y) / (1-F.pole a h 1 y*ζ) +
      weight a q (F.shift h y) / (1-F.pole a h (-1) y*ζ⁻¹) -
      weight a q (F.shift h y) := by
  have nd := (abs_nonneg _).trans_lt far
  have nD := F.shifted far
  have sum := add_pos (F.Tpos far) (mul_pos nd nD)
  have d : (dist y a : ℂ) ≠ 0 := ofReal_ne_zero.mpr nd.ne'
  have e : (dist (F.shift h y) a : ℂ) ≠ 0 := ofReal_ne_zero.mpr nD.ne'
  have small (c : ℝ) (hc : c^2 = 1) (u : ℂ) (hu : ‖u‖ = 1) :
      1 - F.pole a h c y * u ≠ 0 := by
    refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
    rw [norm_mul,hu,mul_one]
    exact F.pole_small far hc
  simp only [kernel,weight,ofReal_div]
  refine partial_fraction (T := (F.T a h y : ℂ)) (P := F.trans a h 1 y)
    (Q := F.trans a h (-1) y) d e ?_ ?_ ?_ (isUnit_one_sub_of_norm_lt_one
      (F.ratio_bound far hζ)).ne_zero ?_ ?_ (norm_ne_zero_iff.mp (by simp [hζ]))
      (small _ (by norm_num) _ hζ) (small _ (by norm_num) _ (unit_inv hζ))
  · exact_mod_cast sum.ne'
  · have disc' := congrArg Complex.ofReal (F.disc (a := a) (h := h) (y := y))
    simp only [ofReal_add,ofReal_mul,ofReal_pow] at disc'
    simp only [trans,ofReal_neg,ofReal_one]
    linear_combination disc' - (h:ℂ)^2 * (⟪F.v,y-a⟫:ℂ)^2 * I_sq
  · rw [ratio, F.proj_apply, trans, trans, T, inv_eq_conj hζ]
    push_cast
    rw [show ζ = (ζ.re : ℂ) + ζ.im * I from (re_add_im ζ).symm]
    simp only [ofReal_re,ofReal_im,add_re,add_im,mul_re,mul_im,I_re,I_im,conj_ofReal,
      map_add,map_mul,conj_I,mul_zero,mul_one,sub_zero,zero_add,add_zero]
    field_simp
    ring
  · simp [pole]
  · simp [pole]

theorem weight_diff (ne : y ≠ a) (q : ℝ) : DifferentiableAt ℝ (weight a q) y := by
  have hc : ContDiffAt ℝ 1 (fun y => q / dist y a) y :=
    contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const ne) (dist_ne_zero.mpr ne)
  exact ofRealCLM.differentiableAt.comp y (hc.differentiableAt one_ne_zero)

theorem dist_diff (ne : y ≠ a) : DifferentiableAt ℝ (fun y => dist y a) y :=
  differentiableAt_id.dist ℝ (differentiableAt_const a) ne

theorem ratio_diff (ne : y ≠ a) (h : ℝ) (ζ : ℂ) :
    DifferentiableAt ℝ (F.ratio a h ζ) y := by
  have hd : DifferentiableAt ℝ (fun y => (dist y a : ℂ)) y :=
    ofRealCLM.differentiableAt.comp y (dist_diff ne)
  have hz : DifferentiableAt ℝ (fun y => F.proj ζ (y-a)) y :=
    (F.proj ζ).differentiableAt.comp y (differentiableAt_id.sub_const a)
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (hz.fun_mul ((hd.fun_pow 2).fun_inv
    (pow_ne_zero _ (ofReal_ne_zero.mpr (dist_ne_zero.mpr ne))))).const_mul _

theorem shift_diff (h : ℝ) (y : Space) : DifferentiableAt ℝ (F.shift h) y :=
  differentiableAt_id.add_const _

theorem pole_diff (far : |h| < dist y a) (c : ℝ) :
    DifferentiableAt ℝ (F.pole a h c) y := by
  have nd := (abs_nonneg _).trans_lt far
  have nD := F.shifted far
  have pos := add_pos (F.Tpos far) (mul_pos nd nD)
  have d := dist_diff (dist_pos.mp nd)
  have D := (dist_diff (dist_pos.mp nD)).comp y (F.shift_diff h y)
  have dh (u : Space) : DifferentiableAt ℝ (fun y => ⟪u,y-a⟫) y :=
    (innerSL ℝ u).differentiableAt.comp y (differentiableAt_id.sub_const a)
  have t : DifferentiableAt ℝ (F.T a h) y := (d.fun_pow 2).fun_add ((dh F.u).const_mul _)
  have den : DifferentiableAt ℝ
      (fun y => ((F.T a h y + dist y a * dist (F.shift h y) a : ℝ) : ℂ)) y :=
    ofRealCLM.differentiableAt.comp y (t.fun_add (d.fun_mul D))
  have dc (u : Space) := ofRealCLM.differentiableAt.comp y (dh u)
  have num : DifferentiableAt ℝ (F.trans a h c) y :=
    (((dc F.v).const_mul I).fun_add ((dc F.w).const_mul (c : ℂ))).const_mul _
  unfold pole
  simp only [div_eq_mul_inv]
  exact num.neg.fun_mul (den.fun_inv (ofReal_ne_zero.mpr pos.ne'))

theorem mean_kernel (far : |h| < dist y a) (q : ℝ) (b : Space) :
    let g := fun ζ => fderiv ℝ (fun x => F.kernel a q h x ζ) y b
    mean g = fderiv ℝ (weight a q ∘ F.shift h) y b ∧ ContinuousOn g (sphere 0 1) := by
  refine mean_split (K := F.kernel a q h)
    ((weight_diff (dist_pos.mp (F.shifted far)) q).comp y (F.shift_diff h y))
    (F.pole_diff far 1) (F.pole_diff far (-1)) (F.pole_small far (by norm_num))
    (F.pole_small far (by norm_num)) ?_ b
  intro ζ hζ
  have ev : ∀ᶠ x in 𝓝 y, |h| < dist x a :=
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds far)
  exact ev.mono fun _ hx => F.kernel_split hx q hζ

end Frame
end
end Max.Hypotheses.PolyMax.Angular
