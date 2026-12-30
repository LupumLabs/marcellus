import Max.Hypotheses.Electrostatics.CommonCapKernelFejer
import Max.Hypotheses.Electrostatics.CommonCapKernelNorm
import Max.Hypotheses.Electrostatics.CommonCapAnalyticBounds

/-! # Energy retained by the Fejér kernel near the pole -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial

/-- Estimate a Taylor coefficient from the values on the shorter cap.
We use the circle of radius `h/2`, then absorb the extra factor `2^i`. -/
private theorem cap_coeff_le {h B : ℝ} {p : ℝ[X]} {N i : ℕ}
    (hh : 0 < h) (dq : (p.comp (C (h/512)*X + C (1-h/512))).natDegree ≤ N) (hi : i ≤ N)
    (bound : ∀ x ∈ Set.Icc (-1:ℝ) 1, |(p.comp (C (h/512)*X + C (1-h/512))).eval x| ≤ B) :
    |(p.comp (1-X)).coeff i| * h^i ≤ B * 2^(11*N) := by
  let q := p.comp (C (h/512)*X + C (1-h/512))
  have circle (z : ℂ) (hz : ‖z‖ = h/2) :
      ‖aeval z (p.comp (1-X))‖ ≤ B * 1024^N := by
    let w : ℂ := 1 - 512*z/h
    have hw : ‖w‖ ≤ 257 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hh, hz]
      field_simp
      linarith
    have eq : aeval z (p.comp (1-X)) = aeval w q := by
      simp only [q, aeval_comp, map_sub, map_one, aeval_X, map_add, map_mul, aeval_C,
        map_div₀, map_ofNat]
      congr 2
      change 1 - z = (h:ℂ)/512 * w + (1-(h:ℂ)/512)
      unfold w
      have ne : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp
      ring
    rw [eq]
    refine norm_aeval_le_ellipse dq bound (by norm_num) ?_
    have a := norm_sub_le w 1
    have b := norm_add_le w 1
    rw [norm_one] at a b
    linarith
  have c := abs_coeff_mul_pow_le (by positivity) circle i
  calc
    _ = |(p.comp (1-X)).coeff i| * (h/2)^i * 2^i := by
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    _ ≤ B * 1024^N * 2^N := by
      have bp := (show 0 ≤ |(p.comp (1-X)).coeff i| * (h/2)^i by positivity).trans c
      exact mul_le_mul c (pow_le_pow_right₀ (by norm_num) hi) (by positivity) bp
    _ = _ := by rw [mul_assoc, ← mul_pow, pow_mul]; norm_num

private theorem cap_energy_arithmetic {N k : ℕ} {h w M B S E : ℝ}
    (hn : 8 ≤ N) (hk : k ≤ 10*N+1) (hw : 0 < w) (scale : 512*w ≤ h * (2:ℝ)^(2*N))
    (mass : 0 < M) (coeff : M ≤ B * 2^(11*N)) (point : B^2 ≤ ((N:ℝ)+1)^2 * S)
    (short : h/512 * S ≤ ((2:ℝ)^k)^2 * E) :
    2*(M/(2:ℝ)^(25*N))^2 * w < E := by
  have sn : 0 ≤ S := nonneg_of_mul_nonneg_right ((sq_nonneg B).trans point) (by positivity)
  have count : (N:ℝ)+1 ≤ (2:ℝ)^N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
  have scaled : S*w ≤ 2^(2*N) * (((2:ℝ)^k)^2 * E) := by
    calc
      _ ≤ S * (h * (2:ℝ)^(2*N)/512) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mpr (by linarith)) sn
      _ = (2:ℝ)^(2*N) * (h/512 * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left short (by positivity)
  have full : M^2*w ≤ (2:ℝ)^(26*N+2*k) * E := by
    calc
      _ ≤ (B * 2^(11*N))^2 * w :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ mass.le coeff _) hw.le
      _ = (2^(11*N))^2 * (B^2*w) := by rw [mul_pow, mul_comm (B^2), mul_assoc]
      _ ≤ (2^(11*N))^2 * ((2^N)^2 * (2^(2*N) * (((2:ℝ)^k)^2 * E))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (mul_le_mul_of_nonneg_right point hw.le).trans ?_
        rw [mul_assoc]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) count 2) scaled
          (mul_nonneg sn hw.le) (sq_nonneg _)
      _ = _ := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← pow_add, ← pow_add, ← pow_add]
        congr 2
        omega
  rw [div_pow, ← pow_mul, ← mul_div_assoc, div_mul_eq_mul_div, mul_assoc,
    div_lt_iff₀ (by positivity)]
  have pos := pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos mass) hw).trans_le full)
    (by positivity)
  calc
    _ ≤ 2 * ((2:ℝ)^(26*N+2*k) * E) := mul_le_mul_of_nonneg_left full (by norm_num)
    _ = E * 2^(26*N+2*k+1) := by rw [pow_succ]; ring
    _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) (by omega)) pos

private theorem cap_energy_at_weight {h w M : ℝ} {N i k : ℕ} {p H : ℝ[X]}
    (hh : 0 < h) (hu : h ≤ 1) (hn : 8 ≤ N) (hk : k ≤ 10*N+1)
    (hw : 0 < w) (scale : 512*w ≤ h * (2:ℝ)^(2*N))
    (deg : p.natDegree ≤ N) (hi : i ≤ N) (mass : 0 < M)
    (coef : M ≤ |(p.comp (1-X)).coeff i| * h^i)
    (big : ∀ x ∈ Set.Icc (1-h/256) 1, 1/2 ≤ H.eval x) :
    2*(M/(2:ℝ)^(25*N))^2 * w < mean ((p * H^k)^2) := by
  let q := p.comp (C (h/512)*X + C (1-h/512))
  have dq : q.natDegree ≤ N := by
    unfold q
    rw [natDegree_comp]
    refine le_trans ?_ deg
    apply mul_le_of_le_one_right (Nat.zero_le _)
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      (by simp))
  obtain ⟨x, hx, best⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)) q.continuous.abs.continuousOn
  refine cap_energy_arithmetic hn hk hw scale mass (coef.trans (cap_coeff_le hh dq hi
    (B := |q.eval x|) (fun _ hy => best hy))) ?_ (cap_norm_le hh hu big k)
  rw [sq_abs]
  exact cap_eval_sq_le dq hx

/-- A coefficient visible at scale `h` gives enough energy on the short cap
to dominate the error and outer bounds in positive completion. -/
theorem cap_energy {h M : ℝ} {N i : ℕ} {p H : ℝ[X]}
    (hh : 0 < h) (hu : h ≤ 1) (hn : 8 ≤ N) (scale : 512 ≤ h * (2:ℝ)^(2*N))
    (deg : p.natDegree ≤ N) (hi : i ≤ N) (mass : 0 < M)
    (coef : M ≤ |(p.comp (1-X)).coeff i| * h^i)
    (big : ∀ x ∈ Set.Icc (1-h/256) 1, 1/2 ≤ H.eval x) :
    2*(M/(2:ℝ)^(25*N))^2 < mean ((p * H^(10*N))^2) := by
  simpa only [mul_one] using cap_energy_at_weight hh hu hn (Nat.le_succ (10*N))
    zero_lt_one (by rwa [mul_one]) deg hi mass coef big

/-- Keeping the cap width in the lower bound allows one additional kernel
factor without a lower bound on the width. -/
theorem cap_weighted_energy {h M : ℝ} {N i : ℕ} {p H : ℝ[X]}
    (hh : 0 < h) (hu : h ≤ 1) (hn : 8 ≤ N)
    (deg : p.natDegree ≤ N) (hi : i ≤ N) (mass : 0 < M)
    (coef : M ≤ |(p.comp (1-X)).coeff i| * h^i)
    (big : ∀ x ∈ Set.Icc (1-h/256) 1, 1/2 ≤ H.eval x) :
    2*(M/(2:ℝ)^(25*N))^2 * h < mean ((p * H^(10*N) * H)^2) := by
  have scale : 512*h ≤ h * (2:ℝ)^(2*N) := by
    rw [mul_comm, show (512:ℝ) = 2^9 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hh.le
  rw [mul_assoc p, ← pow_succ]
  exact cap_energy_at_weight hh hu hn le_rfl hh scale deg hi mass coef big

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
