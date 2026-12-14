import Navier.Stokes3Analytic.Observation.Row
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Analytic tails of the static sharp row let a finite box enumeration
certify the row hypothesis `‖leray L l (row l)‖ <= M w_rho l` of `bridge_row`.

Every bound is on the Leray projection. The viscous row is at most `nu area |kappa_l|`, and on
the normal component at most the edge constant `4 nu sqrt(h_b^2 + h_c^2)`, uniformly in `l`:
`leray` kills `kappaC`, so `2 kappa_a e_a` may be traded for its tangential part, and
`|kappa_b ∫ e^{i kappa_b x} dx| <= 2`. The pressure row is at most `2 area A_0(v)`, and for a
reference supported in `|kappa_m| <= Mv` at most `2 area H_0(v) / (|kappa_j| - Mv)` beyond `Mv`,
since `leray_j kappa_{m+j} = leray_j kappa_m`. Outside a box of half-widths `N`, the check
`K L_a < 2 (157/50) (N_a + 1)` puts every mode beyond the cutoff `K`, where these bounds become
`T w_rho l` with `T` decaying like `e^{-rho K}` (normal) or `K e^{-rho K}` (tangential,
`K >= 1/rho`). -/

namespace Navier.Stokes3Analytic.Observation

open Bilinear Pressure Trace

/-! ### Leray linearity -/

theorem leray_add (L : Lengths) (l : Mode) (x y : EuclideanSpace ℂ (Fin 3)) :
    leray L l (x + y) = leray L l x + leray L l y := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · simp only [leray_eq_starProjection L zero, map_add]

theorem leray_sub (L : Lengths) (l : Mode) (x y : EuclideanSpace ℂ (Fin 3)) :
    leray L l (x - y) = leray L l x - leray L l y := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · simp only [leray_eq_starProjection L zero, map_sub]

theorem leray_smul (L : Lengths) (l : Mode) (c : ℂ) (x : EuclideanSpace ℂ (Fin 3)) :
    leray L l (c • x) = c • leray L l x := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · simp only [leray_eq_starProjection L zero, map_smul]

/-- At a fixed mode `leray` is a continuous linear map, so it commutes with the series. -/
theorem leray_tsum (L : Lengths) (l : Mode) {f : Mode → EuclideanSpace ℂ (Fin 3)}
    (summable : Summable f) : leray L l (∑' m, f m) = ∑' m, leray L l (f m) := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · simp only [leray_eq_starProjection L zero]
    exact ContinuousLinearMap.map_tsum _ summable

theorem leray_kappaC (L : Lengths) (l : Mode) : leray L l (kappaC L l) = 0 := by
  by_cases zero : l = 0
  · simp [leray, zero]
  have nonzero : ‖kappaC L l‖ ≠ 0 := by
    rw [norm_kappaC, norm_ne_zero_iff, Ne, kappa_eq_zero_iff]
    exact zero
  have self : inner ℂ (kappaC L l) (kappaC L l) = ((‖kappaC L l‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (kappaC L l)
  rw [leray, if_neg zero, self, div_self (by exact_mod_cast pow_ne_zero 2 nonzero), one_smul,
    sub_self]

theorem kappaC_add (L : Lengths) (m j : Mode) : kappaC L (m + j) = kappaC L m + kappaC L j := by
  ext k
  simp [kappaC, kappa_add]

/-- The pressure row's shift: `leray_j kappa_{m+j} = leray_j kappa_m`. -/
theorem leray_kappaC_add (L : Lengths) (m j : Mode) :
    leray L j (kappaC L (m + j)) = leray L j (kappaC L m) := by
  rw [kappaC_add, leray_add, leray_kappaC, add_zero]

/-- Any multiple of `kappaC` may be removed before projecting. -/
theorem norm_leray_le_sub (L : Lengths) (l : Mode) (w : EuclideanSpace ℂ (Fin 3)) (c : ℂ) :
    ‖leray L l w‖ ≤ ‖w - c • kappaC L l‖ := by
  have := norm_leray_le L l (w - c • kappaC L l)
  rwa [leray_sub, leray_smul, leray_kappaC, smul_zero, sub_zero] at this

/-! ### The segment and the patch -/

/-- `|k ∫_s^{s+h} e^{i k x} dx| <= 2`: for `k ≠ 0` the integral is
`(e^{i k (s+h)} - e^{i k s}) / (i k)`. -/
theorem norm_mul_segment_le (k s h : ℝ) : ‖((k : ℝ) : ℂ) * Trace.segment k s h‖ ≤ 2 := by
  by_cases zero : k = 0
  · simp [zero]
  have real : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr zero
  have nonzero : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero real Complex.I_ne_zero
  have closed : Trace.segment k s h = (Complex.exp ((k : ℂ) * Complex.I * ((s + h : ℝ) : ℂ)) -
      Complex.exp ((k : ℂ) * Complex.I * (s : ℂ))) / ((k : ℂ) * Complex.I) := by
    rw [Trace.segment, ← integral_exp_mul_complex nonzero]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [phase, Complex.ofReal_mul]
    ring_nf
  have cancel : (k : ℂ) * ((Complex.exp ((k : ℂ) * Complex.I * ((s + h : ℝ) : ℂ)) -
      Complex.exp ((k : ℂ) * Complex.I * (s : ℂ))) / ((k : ℂ) * Complex.I)) =
      (Complex.exp ((k : ℂ) * Complex.I * ((s + h : ℝ) : ℂ)) -
        Complex.exp ((k : ℂ) * Complex.I * (s : ℂ))) / Complex.I := by
    field_simp
  rw [closed, cancel, norm_div, Complex.norm_I, div_one]
  refine (norm_sub_le _ _).trans ?_
  simp [Complex.norm_exp]
  norm_num

/-- `∑_k f k = f a + f b + f c` over the axis and its cyclic tangents. -/
theorem sum_axis (a : Fin 3) (f : Fin 3 → ℝ) :
    ∑ k, f k = f a + f (tangent a 0) + f (tangent a 1) := by
  fin_cases a <;> simp [tangent, Fin.sum_univ_three] <;> ring

theorem tangent_ne (a : Fin 3) (j : Fin 2) : tangent a j ≠ a := by
  fin_cases a <;> fin_cases j <;> decide

/-- `|W kappa_b| <= 2 h_c`: the tangent wave number cancels against its own segment. -/
theorem norm_patchIntegral_mul_first_le (L : Lengths) (P : Patch) (l : Mode) :
    ‖patchIntegral L P l * ((kappa L l (tangent P.axis 0) : ℝ) : ℂ)‖ ≤ 2 * P.span 1 := by
  rw [patchIntegral, norm_mul, norm_mul, norm_mul, norm_phase, one_mul]
  calc ‖Trace.segment (kappa L l (tangent P.axis 0)) (P.start 0) (P.span 0)‖ *
        ‖Trace.segment (kappa L l (tangent P.axis 1)) (P.start 1) (P.span 1)‖ *
        ‖((kappa L l (tangent P.axis 0) : ℝ) : ℂ)‖
      = ‖((kappa L l (tangent P.axis 0) : ℝ) : ℂ) *
          Trace.segment (kappa L l (tangent P.axis 0)) (P.start 0) (P.span 0)‖ *
        ‖Trace.segment (kappa L l (tangent P.axis 1)) (P.start 1) (P.span 1)‖ := by
        rw [norm_mul]
        ring
    _ ≤ 2 * P.span 1 := mul_le_mul (norm_mul_segment_le _ _ _)
        (norm_segment_le _ _ (P.span_nonneg 1)) (norm_nonneg _) zero_le_two

/-- `|W kappa_c| <= 2 h_b`. -/
theorem norm_patchIntegral_mul_second_le (L : Lengths) (P : Patch) (l : Mode) :
    ‖patchIntegral L P l * ((kappa L l (tangent P.axis 1) : ℝ) : ℂ)‖ ≤ 2 * P.span 0 := by
  rw [patchIntegral, norm_mul, norm_mul, norm_mul, norm_phase, one_mul, mul_assoc, ← norm_mul,
    mul_comm (Trace.segment _ _ _) ((kappa L l (tangent P.axis 1) : ℝ) : ℂ), mul_comm (2 : ℝ)]
  exact mul_le_mul (norm_segment_le _ _ (P.span_nonneg 0)) (norm_mul_segment_le _ _ _)
    (norm_nonneg _) (P.span_nonneg 0)

/-! ### The viscous row -/

/-- The scalar of the viscous row has modulus `|W| nu`. -/
theorem norm_rowVisc_scalar {nu : ℝ} (L : Lengths) (P : Patch) (l : Mode) (viscosity : 0 ≤ nu) :
    ‖P.sign * (patchIntegral L P l * (Complex.I * nu))‖ = ‖patchIntegral L P l‖ * nu := by
  rw [norm_mul, P.norm_sign, one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg viscosity]

/-- Off the normal, `|kappa_a e_i + kappa_i e_a| <= |kappa|`. -/
theorem norm_direction_le (x : EuclideanSpace ℝ (Fin 3)) {i a : Fin 3} (distinct : i ≠ a) :
    ‖((x a : ℝ) : ℂ) • EuclideanSpace.single i (1 : ℂ) +
      ((x i : ℝ) : ℂ) • EuclideanSpace.single a 1‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  fin_cases i <;> fin_cases a <;> simp [Fin.sum_univ_three] at distinct ⊢ <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- On the normal, `2 kappa_a e_a - kappa` is the reflection of `kappa`. -/
theorem norm_reflection (L : Lengths) (l : Mode) (a : Fin 3) :
    ‖((kappa L l a : ℝ) : ℂ) • EuclideanSpace.single a (1 : ℂ) +
      ((kappa L l a : ℝ) : ℂ) • EuclideanSpace.single a 1 - kappaC L l‖ = ‖kappa L l‖ := by
  rw [← norm_kappaC, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases on_axis : k = a
  · subst on_axis
    simp [kappaC]
  · simp [kappaC, on_axis]

/-- The generic viscous bound `‖leray (rowVisc l)‖ <= nu area |kappa_l|`. -/
theorem norm_leray_rowVisc_le {nu : ℝ} (L : Lengths) (P : Patch) (i : Fin 3) (l : Mode)
    (viscosity : 0 ≤ nu) : ‖leray L l (rowVisc nu L P i l)‖ ≤ nu * P.area * ‖kappa L l‖ := by
  have scalar : ‖P.sign * (patchIntegral L P l * (Complex.I * nu))‖ ≤ nu * P.area := by
    rw [norm_rowVisc_scalar L P l viscosity, mul_comm]
    exact mul_le_mul_of_nonneg_left (patch_integral_norm_le L P l) viscosity
  by_cases on_axis : i = P.axis
  · rw [on_axis]
    refine (norm_leray_le_sub L l _ (P.sign * (patchIntegral L P l * (Complex.I * nu)))).trans ?_
    rw [rowVisc, ← smul_sub, norm_smul, norm_reflection]
    exact mul_le_mul_of_nonneg_right scalar (norm_nonneg _)
  · refine (norm_leray_le L l _).trans ?_
    rw [rowVisc, norm_smul]
    exact mul_le_mul scalar (norm_direction_le _ on_axis) (norm_nonneg _)
      (mul_nonneg viscosity P.area_nonneg)

/-- The edge bound on the normal component, uniform in `l`:
`‖leray (rowVisc a l)‖ <= 4 nu sqrt(h_b^2 + h_c^2)`. -/
theorem norm_leray_rowVisc_normal_le {nu : ℝ} (L : Lengths) (P : Patch) (l : Mode)
    (viscosity : 0 ≤ nu) :
    ‖leray L l (rowVisc nu L P P.axis l)‖ ≤ 4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) := by
  set C := P.sign * (patchIntegral L P l * (Complex.I * nu)) with C_def
  refine (norm_leray_le_sub L l _ (2 * C)).trans ?_
  set w := rowVisc nu L P P.axis l - (2 * C) • kappaC L l
  have at_axis : w P.axis = 0 := by
    simp only [w, rowVisc, kappaC, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      PiLp.single_apply, smul_eq_mul, if_true, C_def]
    ring
  have at_tangent : ∀ j, ‖w (tangent P.axis j)‖ =
      2 * nu * ‖patchIntegral L P l * ((kappa L l (tangent P.axis j) : ℝ) : ℂ)‖ := fun j => by
    have value : w (tangent P.axis j) = -(2 * (P.sign * Complex.I * nu)) *
        (patchIntegral L P l * ((kappa L l (tangent P.axis j) : ℝ) : ℂ)) := by
      simp only [w, rowVisc, kappaC, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        PiLp.single_apply, smul_eq_mul, tangent_ne, if_false, C_def]
      ring
    rw [value, norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, P.norm_sign, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg viscosity]
    norm_num
  have first := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_patchIntegral_mul_first_le L P l)
      (by positivity : (0 : ℝ) ≤ 2 * nu)) 2
  have second := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_patchIntegral_mul_second_le L P l)
      (by positivity : (0 : ℝ) ≤ 2 * nu)) 2
  rw [EuclideanSpace.norm_eq, sum_axis P.axis, at_axis, at_tangent, at_tangent]
  calc √(‖(0 : ℂ)‖ ^ 2 +
        (2 * nu * ‖patchIntegral L P l * ((kappa L l (tangent P.axis 0) : ℝ) : ℂ)‖) ^ 2 +
        (2 * nu * ‖patchIntegral L P l * ((kappa L l (tangent P.axis 1) : ℝ) : ℂ)‖) ^ 2)
      ≤ √((4 * nu) ^ 2 * (P.span 0 ^ 2 + P.span 1 ^ 2)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [norm_zero]
        nlinarith
    _ = 4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-! ### The pressure row -/

theorem norm_rowPress_term_le (L : Lengths) (P : Patch) (v : Coeff) (j m : Mode) :
    ‖(patchIntegral L P (m + j) * dot L (m + j) (v m) /
      ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + j)‖ ≤ P.area * ‖v m‖ := by
  rw [norm_smul, norm_kappaC, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have trade : ‖dot L (m + j) (v m)‖ * ‖kappa L (m + j)‖ ≤ ‖v m‖ * ‖kappa L (m + j)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (norm_dot_le L _ (v m)) (norm_nonneg _)).trans_eq (by ring)
  calc ‖patchIntegral L P (m + j)‖ * ‖dot L (m + j) (v m)‖ / ‖kappa L (m + j)‖ ^ 2 *
        ‖kappa L (m + j)‖
      = ‖patchIntegral L P (m + j)‖ *
          (‖dot L (m + j) (v m)‖ * ‖kappa L (m + j)‖ / ‖kappa L (m + j)‖ ^ 2) := by ring
    _ ≤ P.area * ‖v m‖ := mul_le_mul (patch_integral_norm_le L P _)
        (div_le_of_le_mul₀ (by positivity) (norm_nonneg _) trade) (by positivity) P.area_nonneg

theorem norm_rowPress_scalar_le (P : Patch) (i : Fin 3) :
    ‖(if i = P.axis then 2 * P.sign else 0 : ℂ)‖ ≤ 2 := by
  split_ifs <;> simp [P.norm_sign]

/-- The uniform pressure bound `‖rowPress j‖ <= 2 area A_0(v)`. -/
theorem norm_rowPress_le (L : Lengths) (P : Patch) {v : Coeff} (finite_v : InX 0 L v)
    (i : Fin 3) (j : Mode) : ‖rowPress L P v i j‖ ≤ 2 * P.area * normRho 0 L v := by
  have series : ‖∑' m, (patchIntegral L P (m + j) * dot L (m + j) (v m) /
      ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + j)‖ ≤ P.area * normRho 0 L v := by
    rw [normRho, ← tsum_mul_left]
    exact tsum_of_norm_bounded (finite_v.mul_left P.area).hasSum fun m =>
      (norm_rowPress_term_le L P v j m).trans_eq (by rw [weight_zero, one_mul])
  rw [rowPress, norm_smul, mul_assoc]
  exact mul_le_mul (norm_rowPress_scalar_le P i) series (norm_nonneg _) zero_le_two

/-- The high-frequency pressure bound: for `v` supported in `|kappa_m| <= Mv < |kappa_j|`,
`‖leray (rowPress j)‖ <= 2 area H_0(v) / (|kappa_j| - Mv)`. -/
theorem norm_leray_rowPress_le {Mv : ℝ} (L : Lengths) (P : Patch) {v : Coeff}
    (finite_v : InX 0 L v) (moment_v : InH 0 L v)
    (support : ∀ m, v m ≠ 0 → ‖kappa L m‖ ≤ Mv) (i : Fin 3) {j : Mode}
    (high : Mv < ‖kappa L j‖) :
    ‖leray L j (rowPress L P v i j)‖ ≤ 2 * P.area * H 0 L v / (‖kappa L j‖ - Mv) := by
  have gap : 0 < ‖kappa L j‖ - Mv := sub_pos.mpr high
  have term : ∀ m, ‖leray L j ((patchIntegral L P (m + j) * dot L (m + j) (v m) /
      ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + j))‖ ≤
        P.area * (weight 0 L m * ‖kappa L m‖ * ‖v m‖) / (‖kappa L j‖ - Mv) := fun m => by
    have area := P.area_nonneg
    have nonneg : 0 ≤ P.area * (‖kappa L m‖ * ‖v m‖) / (‖kappa L j‖ - Mv) :=
      div_nonneg (mul_nonneg area (mul_nonneg (norm_nonneg _) (norm_nonneg _))) gap.le
    rw [leray_smul, leray_kappaC_add, norm_smul, weight_zero, one_mul]
    by_cases vanishing : v m = 0
    · have : dot L (m + j) (v m) = 0 := by simp [vanishing, dot]
      rw [this, mul_zero, zero_div, norm_zero, zero_mul]
      exact nonneg
    have below : ‖kappa L j‖ - Mv ≤ ‖kappa L (m + j)‖ := by
      have split : kappa L j = kappa L (m + j) - kappa L m := by
        rw [kappa_add]
        abel
      have := norm_sub_le (kappa L (m + j)) (kappa L m)
      rw [← split] at this
      linarith [support m vanishing]
    have positive : 0 < ‖kappa L (m + j)‖ := gap.trans_le below
    have projected := norm_leray_le L j (kappaC L m)
    rw [norm_kappaC] at projected
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖patchIntegral L P (m + j)‖ * ‖dot L (m + j) (v m)‖ / ‖kappa L (m + j)‖ ^ 2 *
          ‖leray L j (kappaC L m)‖
        ≤ P.area * (‖kappa L (m + j)‖ * ‖v m‖) / ‖kappa L (m + j)‖ ^ 2 * ‖kappa L m‖ := by
          gcongr
          · exact patch_integral_norm_le L P _
          · exact norm_dot_le L _ _
      _ = P.area * (‖kappa L m‖ * ‖v m‖) / ‖kappa L (m + j)‖ := by
          field_simp
      _ ≤ P.area * (‖kappa L m‖ * ‖v m‖) / (‖kappa L j‖ - Mv) :=
          div_le_div_of_nonneg_left (mul_nonneg area (mul_nonneg (norm_nonneg _)
            (norm_nonneg _))) gap below
  have series : ‖∑' m, leray L j ((patchIntegral L P (m + j) * dot L (m + j) (v m) /
      ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + j))‖ ≤
        P.area * H 0 L v / (‖kappa L j‖ - Mv) := by
    rw [H, ← tsum_mul_left, ← tsum_div_const]
    exact tsum_of_norm_bounded ((moment_v.mul_left P.area).div_const _).hasSum term
  rw [rowPress, leray_smul, norm_smul, leray_tsum L j (rowPress_summable L P finite_v j),
    mul_div_assoc, mul_assoc]
  exact mul_le_mul (norm_rowPress_scalar_le P i) (series.trans_eq (by ring)) (norm_nonneg _)
    zero_le_two

/-! ### Weighted tails -/

theorem H_nonneg (ρ : ℝ) (L : Lengths) (v : Coeff) : 0 ≤ H ρ L v :=
  tsum_nonneg fun m => mul_nonneg (mul_nonneg (weight_pos ρ L m).le (norm_nonneg _))
    (norm_nonneg _)

/-- Beyond the cutoff, `1 <= e^{-rho K} w_rho l`. -/
theorem one_le_exp_mul_weight {ρ K : ℝ} (radius : 0 ≤ ρ) (L : Lengths) {l : Mode}
    (outside : K < ‖kappa L l‖) : 1 ≤ Real.exp (-(ρ * K)) * weight ρ L l := by
  rw [weight, ← Real.exp_add]
  exact Real.one_le_exp (by nlinarith [mul_nonneg radius (sub_nonneg.mpr outside.le)])

/-- `x e^{-rho x}` decreases for `x >= 1/rho`: `x <= K e^{-rho K} e^{rho x}` for
`1/rho <= K <= x`. -/
theorem le_mul_exp {ρ K x : ℝ} (radius : 0 < ρ) (large : 1 / ρ ≤ K) (above : K ≤ x) :
    x ≤ K * Real.exp (-(ρ * K)) * Real.exp (ρ * x) := by
  have K_pos : 0 < K := lt_of_lt_of_le (by positivity) large
  have product : 1 ≤ ρ * K := by
    rw [div_le_iff₀ radius] at large
    linarith
  have tangent_line := Real.add_one_le_exp (ρ * (x - K))
  rw [mul_assoc, ← Real.exp_add, show -(ρ * K) + ρ * x = ρ * (x - K) by ring]
  nlinarith [mul_le_mul_of_nonneg_left tangent_line K_pos.le,
    mul_nonneg (sub_nonneg.mpr above) (sub_nonneg.mpr product)]

/-- The normal tail: beyond a cutoff `K > Mv`,
`‖leray (row a l)‖ <= (4 nu sqrt(h_b^2 + h_c^2) + 2 area H_0(v) / (K - Mv)) e^{-rho K} w_rho l`. -/
theorem tail_normal {nu ρ K Mv : ℝ} {L : Lengths} (P : Patch) {v : Coeff} (viscosity : 0 ≤ nu)
    (radius : 0 ≤ ρ) (finite_v : InX 0 L v) (moment_v : InH 0 L v)
    (support : ∀ m, v m ≠ 0 → ‖kappa L m‖ ≤ Mv) (cutoff : Mv < K) {l : Mode}
    (outside : K < ‖kappa L l‖) :
    ‖leray L l (row nu L P v P.axis l)‖ ≤
      (4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * H 0 L v / (K - Mv)) *
        Real.exp (-(ρ * K)) * weight ρ L l := by
  have bound : ‖leray L l (row nu L P v P.axis l)‖ ≤
      4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * H 0 L v / (K - Mv) := by
    rw [row, leray_add]
    refine (norm_add_le _ _).trans (add_le_add (norm_leray_rowVisc_normal_le L P l viscosity) ?_)
    refine (norm_leray_rowPress_le L P finite_v moment_v support P.axis
      (cutoff.trans outside)).trans ?_
    have := P.area_nonneg
    exact div_le_div_of_nonneg_left (by positivity [H_nonneg 0 L v]) (sub_pos.mpr cutoff)
      (by linarith)
  have nonneg : 0 ≤ 4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * H 0 L v / (K - Mv) := by
    have := P.area_nonneg
    have := H_nonneg 0 L v
    have := sub_pos.mpr cutoff
    positivity
  calc ‖leray L l (row nu L P v P.axis l)‖ ≤ _ := bound
    _ ≤ _ * (Real.exp (-(ρ * K)) * weight ρ L l) :=
        le_mul_of_one_le_right nonneg (one_le_exp_mul_weight radius L outside)
    _ = _ := by ring

/-- The tangential tail at any mode: `‖leray (row i l)‖ <= nu area / (e rho) w_rho l`. -/
theorem tail_tangent {nu ρ : ℝ} {L : Lengths} (P : Patch) (v : Coeff) (viscosity : 0 ≤ nu)
    (radius : 0 < ρ) {i : Fin 3} (tangential : i ≠ P.axis) (l : Mode) :
    ‖leray L l (row nu L P v i l)‖ ≤ nu * P.area * (1 / (Real.exp 1 * ρ)) * weight ρ L l := by
  rw [row_tangent nu L P v tangential]
  refine (norm_leray_rowVisc_le L P i l viscosity).trans ?_
  have := P.area_nonneg
  calc nu * P.area * ‖kappa L l‖ ≤ nu * P.area * (weight ρ L l / (Real.exp 1 * ρ)) :=
        mul_le_mul_of_nonneg_left (le_exp_div radius _) (by positivity)
    _ = nu * P.area * (1 / (Real.exp 1 * ρ)) * weight ρ L l := by ring

/-- The tangential tail beyond a cutoff `K >= 1/rho`:
`‖leray (row i l)‖ <= nu area K e^{-rho K} w_rho l`. -/
theorem tail_tangent_cutoff {nu ρ K : ℝ} {L : Lengths} (P : Patch) (v : Coeff)
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (large : 1 / ρ ≤ K) {i : Fin 3}
    (tangential : i ≠ P.axis) {l : Mode} (outside : K < ‖kappa L l‖) :
    ‖leray L l (row nu L P v i l)‖ ≤ nu * P.area * (K * Real.exp (-(ρ * K))) * weight ρ L l := by
  rw [row_tangent nu L P v tangential]
  refine (norm_leray_rowVisc_le L P i l viscosity).trans ?_
  have := P.area_nonneg
  calc nu * P.area * ‖kappa L l‖ ≤ nu * P.area * (K * Real.exp (-(ρ * K)) * weight ρ L l) :=
        mul_le_mul_of_nonneg_left (le_mul_exp radius large outside.le) (by positivity)
    _ = _ := by ring

/-! ### The box exterior -/

/-- The floor formula of `RowPlan` supplies the strict rational box check,
including when the scaled cutoff is integral. -/
theorem cutoff_check_of_floor {K : ℝ} {L : Lengths} {N : Fin 3 → ℕ}
    (floor_eq : ∀ a, (N a : ℤ) = ⌊(25 / 157 : ℝ) * K * L.L a⌋) :
    ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1) := by
  intro a
  have step := Int.lt_floor_add_one ((25 / 157 : ℝ) * K * L.L a)
  rw [← floor_eq a, Int.cast_natCast] at step
  linarith only [step]

/-- Outside the box, every mode is beyond the cutoff `K` under the rational check
`K L_a < 2 (157/50) (N_a + 1)`, from `π > 3.14`. -/
theorem cutoff_lt_of_not_inBox {K : ℝ} {L : Lengths} {N : Fin 3 → ℕ}
    (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1)) {l : Mode}
    (outside : ¬ InBox N l) : K < ‖kappa L l‖ := by
  simp only [InBox, not_forall, not_le] at outside
  obtain ⟨a, beyond⟩ := outside
  have step : (N a : ℝ) + 1 ≤ |(l a : ℝ)| := by
    have : (N a : ℤ) + 1 ≤ |l a| := beyond
    exact_mod_cast this
  have positive := L.positive a
  have coordinate : |kappa L l a| ≤ ‖kappa L l‖ := by
    simpa using PiLp.norm_apply_le (kappa L l) a
  rw [kappa_apply, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    abs_of_pos positive] at coordinate
  have pi : (157 / 50 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d2
    norm_num at this
    linarith
  have reach : K < 2 * Real.pi * |(l a : ℝ)| / L.L a := by
    rw [lt_div_iff₀ positive]
    calc K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1) := check a
      _ ≤ 2 * Real.pi * |(l a : ℝ)| := by gcongr
  linarith

/-! ### Assembly -/

/-- The normal row hypothesis of `bridge_row` from a box enumeration and the normal tail. -/
theorem row_le_of_box_tail {nu ρ K Mv Mbox : ℝ} {L : Lengths} (P : Patch) {v : Coeff}
    (N : Fin 3 → ℕ) (viscosity : 0 ≤ nu) (radius : 0 ≤ ρ) (finite_v : InX 0 L v)
    (moment_v : InH 0 L v) (support : ∀ m, v m ≠ 0 → ‖kappa L m‖ ≤ Mv) (cutoff : Mv < K)
    (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l, InBox N l → ‖leray L l (row nu L P v P.axis l)‖ ≤ Mbox * weight ρ L l)
    (l : Mode) :
    ‖leray L l (row nu L P v P.axis l)‖ ≤
      max Mbox ((4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * H 0 L v / (K - Mv)) *
        Real.exp (-(ρ * K))) * weight ρ L l :=
  row_le_of_box N box (fun _ outside => tail_normal P viscosity radius finite_v moment_v support
    cutoff (cutoff_lt_of_not_inBox check outside)) l

/-- The tangential row hypothesis of `bridge_row` from a box enumeration and the cutoff tail. -/
theorem row_le_of_box_tail_tangent {nu ρ K Mbox : ℝ} {L : Lengths} (P : Patch) (v : Coeff)
    (N : Fin 3 → ℕ) (viscosity : 0 ≤ nu) (radius : 0 < ρ) (large : 1 / ρ ≤ K) {i : Fin 3}
    (tangential : i ≠ P.axis) (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l, InBox N l → ‖leray L l (row nu L P v i l)‖ ≤ Mbox * weight ρ L l) (l : Mode) :
    ‖leray L l (row nu L P v i l)‖ ≤
      max Mbox (nu * P.area * (K * Real.exp (-(ρ * K)))) * weight ρ L l :=
  row_le_of_box N box (fun _ outside => tail_tangent_cutoff P v viscosity radius large tangential
    (cutoff_lt_of_not_inBox check outside)) l

/-- The normal static sharp row from a box enumeration: with
`T = (4 nu sqrt(h_b^2 + h_c^2) + 2 area H_0(v) / (K - Mv)) e^{-rho K}`,
`|(traction u - traction v) a| <= max Mbox T A_rho(e) + area A_0(e)^2 / 2`. -/
theorem bridge_row_of_box {nu ρ K Mv Mbox : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (N : Fin 3 → ℕ) (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u) (mean_v : MeanZero v)
    (moment_v : InH 0 L v) (support : ∀ m, v m ≠ 0 → ‖kappa L m‖ ≤ Mv) (cutoff : Mv < K)
    (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l, InBox N l → ‖leray L l (row nu L P v P.axis l)‖ ≤ Mbox * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) P.axis‖ ≤
      max Mbox ((4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * H 0 L v / (K - Mv)) *
        Real.exp (-(ρ * K))) * normRho ρ L (u - v) +
        P.area * (1 / 2 * normRho 0 L (u - v) ^ 2) :=
  bridge_row P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v mean_u mean_v
    P.axis (row_le_of_box_tail P N viscosity radius.le (inX_zero radius.le finite_v) moment_v
      support cutoff check box)

/-- The tangential static sharp row from a box enumeration:
`|(traction u - traction v) i| <= max Mbox (nu area K e^{-rho K}) A_rho(e)` for `K >= 1/rho`. -/
theorem bridge_row_tangent_of_box {nu ρ K Mbox : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (N : Fin 3 → ℕ) (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u) (mean_v : MeanZero v)
    (large : 1 / ρ ≤ K) {i : Fin 3} (tangential : i ≠ P.axis)
    (check : ∀ a, K * L.L a < 2 * (157 / 50) * ((N a : ℝ) + 1))
    (box : ∀ l, InBox N l → ‖leray L l (row nu L P v i l)‖ ≤ Mbox * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      max Mbox (nu * P.area * (K * Real.exp (-(ρ * K)))) * normRho ρ L (u - v) :=
  bridge_row_tangent P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    mean_u mean_v tangential (row_le_of_box_tail_tangent P v N viscosity radius large tangential
      check box)

/-! ### Fixture -/

/-- The edge constant of the fixture's X patch, physical spans `4/5` and `6/5`, `nu = 1/20`:
`4 nu sqrt(h_b^2 + h_c^2) = sqrt 52 / 25 <= 2885/10000`. -/
theorem fixture_edge_constant :
    4 * (1 / 20 : ℝ) * √((4 / 5) ^ 2 + (6 / 5) ^ 2) ≤ 2885 / 10000 := by
  have root : √((4 / 5 : ℝ) ^ 2 + (6 / 5) ^ 2) ≤ 2885 / 2000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

end Navier.Stokes3Analytic.Observation

/-- info: 'Navier.Stokes3Analytic.Observation.leray_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.leray_add

/-- info: 'Navier.Stokes3Analytic.Observation.leray_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.leray_sub

/-- info: 'Navier.Stokes3Analytic.Observation.leray_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.leray_smul

/-- info: 'Navier.Stokes3Analytic.Observation.leray_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.leray_tsum

/-- info: 'Navier.Stokes3Analytic.Observation.leray_kappaC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.leray_kappaC

/-- info: 'Navier.Stokes3Analytic.Observation.kappaC_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.kappaC_add

/-- info: 'Navier.Stokes3Analytic.Observation.leray_kappaC_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.leray_kappaC_add

/-- info: 'Navier.Stokes3Analytic.Observation.norm_leray_le_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_leray_le_sub

/-- info: 'Navier.Stokes3Analytic.Observation.norm_mul_segment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_mul_segment_le

/-- info: 'Navier.Stokes3Analytic.Observation.sum_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.sum_axis

/-- info: 'Navier.Stokes3Analytic.Observation.tangent_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.tangent_ne

/-- info: 'Navier.Stokes3Analytic.Observation.norm_patchIntegral_mul_first_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_patchIntegral_mul_first_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_patchIntegral_mul_second_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_patchIntegral_mul_second_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_rowVisc_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_rowVisc_scalar

/-- info: 'Navier.Stokes3Analytic.Observation.norm_direction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_direction_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_reflection

/-- info: 'Navier.Stokes3Analytic.Observation.norm_leray_rowVisc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_leray_rowVisc_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_leray_rowVisc_normal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_leray_rowVisc_normal_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_rowPress_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_rowPress_term_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_rowPress_scalar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_rowPress_scalar_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_rowPress_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_rowPress_le

/-- info: 'Navier.Stokes3Analytic.Observation.norm_leray_rowPress_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_leray_rowPress_le

/-- info: 'Navier.Stokes3Analytic.Observation.H_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.H_nonneg

/-- info: 'Navier.Stokes3Analytic.Observation.one_le_exp_mul_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.one_le_exp_mul_weight

/-- info: 'Navier.Stokes3Analytic.Observation.le_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.le_mul_exp

/-- info: 'Navier.Stokes3Analytic.Observation.tail_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.tail_normal

/-- info: 'Navier.Stokes3Analytic.Observation.tail_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.tail_tangent

/-- info: 'Navier.Stokes3Analytic.Observation.tail_tangent_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.tail_tangent_cutoff

/-- info: 'Navier.Stokes3Analytic.Observation.cutoff_lt_of_not_inBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.cutoff_lt_of_not_inBox

/-- info: 'Navier.Stokes3Analytic.Observation.cutoff_check_of_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.cutoff_check_of_floor

/-- info: 'Navier.Stokes3Analytic.Observation.row_le_of_box_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_le_of_box_tail

/-- info: 'Navier.Stokes3Analytic.Observation.row_le_of_box_tail_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_le_of_box_tail_tangent

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_of_box

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_tangent_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_tangent_of_box

/-- info: 'Navier.Stokes3Analytic.Observation.fixture_edge_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.fixture_edge_constant
