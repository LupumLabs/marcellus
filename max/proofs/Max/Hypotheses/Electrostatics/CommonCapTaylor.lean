import Max.Hypotheses.Electrostatics.CommonCapLocalization

/-! # Relative error of a Taylor polynomial localized at the pole -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

variable {h t u M : ℝ} {m N : ℕ} {q : ℝ[X]}

private def partialSum (q : ℝ[X]) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ range (N+1), C (q.coeff j) * X^j

private theorem partial_eval :
    (partialSum q N).eval t = ∑ j ∈ range (N+1), q.coeff j * t^j := by
  simp only [partialSum, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

private theorem weighted_series {a : ℕ → ℝ} {B : ℝ} (n : ℕ) (hb : 0 ≤ B)
    (bound : ∀ j ∈ range n, |a j| ≤ B * (1/2:ℝ)^j) :
    |∑ j ∈ range n, a j| ≤ B * 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum bound).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hb

/-- On the Taylor disk, charge the first omitted power to the kernel.
Higher powers decay geometrically without any further localization. -/
private theorem near_error (coef : ∀ j, |q.coeff j| ≤ 128 * (8:ℝ)^j)
    (hh : 0 < h) (ht : 0 ≤ t) (near : t ≤ 1/16)
    (hu : 0 ≤ u) (localize : t*u ≤ h) :
    |(q.eval t - (partialSum q N).eval t) * u^(N+1)| ≤ 256 * (8*h)^(N+1) := by
  let d := q.natDegree + N + 1
  rw [partial_eval, eval_eq_sum_range' (n := d) (by unfold d; omega),
    ← sum_Ico_eq_sub _ (by unfold d; omega), sum_Ico_eq_sum_range, sum_mul]
  rw [show 256 * (8*h)^(N+1) = 128 * (8*h)^(N+1) * 2 by ring]
  refine weighted_series _ (by positivity) ?_
  intro j _
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht _), abs_of_nonneg (pow_nonneg hu _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coef _) (pow_nonneg ht _)) (pow_nonneg hu _)).trans ?_
  rw [show 128 * (8:ℝ)^(N+1+j) * t^(N+1+j) * u^(N+1) =
      128 * (8*(t*u))^(N+1) * (8*t)^j by simp only [pow_add, mul_pow]; ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num))
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)

private theorem partial_weight (coef : ∀ j, |q.coeff j| ≤ 128 * (8:ℝ)^j)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (unit : u ≤ 1) (small : t*u ≤ 1/16) :
    |(partialSum q N).eval t * u^N| ≤ 256 := by
  rw [partial_eval, sum_mul, show (256:ℝ) = 128 * 2 by norm_num]
  refine weighted_series _ (by norm_num) ?_
  intro j hj
  have le : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht _), abs_of_nonneg (pow_nonneg hu _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (coef j) (pow_nonneg ht _))
    (pow_le_pow_of_le_one hu unit le) (by positivity) (by positivity)).trans ?_
  rw [show 128 * (8:ℝ)^j * t^j * u^j = 128 * (8*(t*u))^j by simp only [mul_pow]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)

/-- Outside the Taylor disk the degree-N partial sum uses N powers of u.
The remaining powers suppress both it and the original polynomial. -/
private theorem global_error (coef : ∀ j, |q.coeff j| ≤ 128 * (8:ℝ)^j)
    (hh : 0 < h) (small : h ≤ 1) (hn : 1 ≤ N) (ht : 0 ≤ t) (total : |q.eval t| ≤ 128)
    (hu : 0 ≤ u) (unit : u ≤ 1) (localize : 32*t*u ≤ h) :
    |(q.eval t - (partialSum q N).eval t) * u^(10*N)| ≤ 512 * (8*h)^(N+1) := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hu _)]
  by_cases near : t ≤ 1/16
  · have hnear := near_error (N := N) coef hh ht near hu (by linarith)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu _)] at hnear
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu unit (by omega : N+1 ≤ 10*N))
      (abs_nonneg _)).trans (hnear.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  have hfar : u ≤ 8*h := by nlinarith
  have hp := partial_weight (N := N) coef ht hu unit (by linarith)
  have diff : |q.eval t - (partialSum q N).eval t| * u^N ≤ 512 := by
    rw [← abs_of_nonneg (pow_nonneg hu N), ← abs_mul, sub_mul]
    have hq : |q.eval t * u^N| ≤ 128 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu unit)).trans total
    exact (abs_sub _ _).trans (by linarith)
  rw [show 10*N = N + 9*N by omega, pow_add, ← mul_assoc]
  exact mul_le_mul diff ((pow_le_pow_of_le_one hu unit (by omega : N+1 ≤ 9*N)).trans
    (pow_le_pow_left₀ hu hfar _)) (by positivity) (by norm_num)

private theorem outer_small (scale : ∀ j ≤ N, |q.coeff j| * h^j ≤ M)
    (hh : 0 < h) (outside : h ≤ t) (hm : 0 < M) (hu : 0 ≤ u) (localize : 32*t*u ≤ h) :
    |(partialSum q N).eval t * u^(10*N)| ≤ M / (2:ℝ)^(25*N) := by
  have ht : 0 ≤ t := hh.le.trans outside
  have weak : u ≤ 1/32 := by
    apply le_of_mul_le_mul_left _ (hh.trans_le outside)
    linarith
  rw [partial_eval, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _j ∈ range (N+1), M * (1/32:ℝ)^(10*N)) (sum_le_sum ?_) ?_)
  · intro j hj
    have le : j ≤ 10*N := by have := mem_range.mp hj; omega
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht _), abs_of_nonneg (pow_nonneg hu _),
      ← Nat.add_sub_of_le le, pow_add, pow_add, ← mul_assoc, ← mul_assoc,
      mul_assoc |q.coeff j|, ← mul_pow]
    have ty : t*u ≤ h*(1/32) := by linarith
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ty j)
      (abs_nonneg _)).trans (by rw [mul_pow, ← mul_assoc]; gcongr; exact scale j (by
        have := mem_range.mp hj; omega))) (pow_le_pow_left₀ hu weak _) (by positivity) (by positivity)
  · rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_comm _ M, mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hm.le
    have count : ((N+1:ℕ):ℝ) ≤ (2:ℝ)^N := by exact_mod_cast (show N+1 ≤ 2^N from Nat.lt_two_pow_self)
    refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ (1/32:ℝ)^(10*N))).trans ?_
    rw [pow_mul, pow_mul, ← mul_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _

private theorem relative_error (hh : 0 < h) (tiny : h ≤ 1 / (2:ℝ)^64)
    (mass : (h/2)^m ≤ M) :
    512 * (8*h)^(2*m+1) ≤ M / (2:ℝ)^(25*(2*m)) := by
  rw [le_div_iff₀ (by positivity), pow_succ, pow_mul, ← mul_assoc 25, pow_mul]
  calc
    _ = (4096*h) * ((8*h)^2 * (2:ℝ)^(25*2))^m := by rw [mul_pow ((8*h)^2)]; ring
    _ ≤ 1 * (h/2)^m := by
      have step : (8*h)^2 * (2:ℝ)^(25*2) ≤ h/2 := by
        nlinarith only [mul_le_mul_of_nonneg_left tiny hh.le, hh]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) step _) (by positivity)
        (by norm_num)
    _ ≤ M := by simpa

/-- Truncate at twice the order of a known large coefficient. All comparisons
use the largest coefficient scaled to the missing interval. -/
theorem scaled_taylor {f H : ℝ[X]} {R : ℝ} (hh : 0 < h)
    (hr : 0 < R) (tiny : h/R ≤ 1 / (2:ℝ)^64)
    (hm : 1 ≤ m)
    (total : ∀ x ∈ Set.Icc (-1:ℝ) 1, |f.eval x| ≤ 128)
    (large : ∃ i ≤ m, 1 ≤ (2:ℝ)^m * |(f.comp (1-C R*X)).coeff i|)
    (coef : ∀ j, |(f.comp (1-C R*X)).coeff j| ≤ 128 * (8:ℝ)^j)
    (kernel : ∀ x ∈ Set.Icc (-1:ℝ) 1,
      0 ≤ H.eval x ∧ H.eval x ≤ 1 ∧ 32 * (1-x) * H.eval x ≤ h) :
    ∃ (p : ℝ[X]) (i : ℕ) (M : ℝ), p.natDegree ≤ 2*m ∧ i ≤ 2*m ∧ 0 < M ∧
      M ≤ |(p.comp (1-X)).coeff i| * h^i ∧
      (∀ x ∈ Set.Icc (-1:ℝ) (1-h),
        (p * H^(10*(2*m))).eval x ≤ M / (2:ℝ)^(25*(2*m))) ∧
      ∀ x ∈ Set.Icc (-1:ℝ) 1,
        |(p * H^(10*(2*m)) - H^(10*(2*m)) * f).eval x| ≤ M / (2:ℝ)^(25*(2*m)) := by
  let q := f.comp (1-C R*X)
  let p := (partialSum q (2*m)).comp (C R⁻¹ * (1-X))
  have hd := div_pos hh hr
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range (2*m+1)) (fun j => |q.coeff j| * (h/R)^j)
    (nonempty_range_iff.mpr (by omega))
  let M := |q.coeff i| * (h/R)^i
  have scale (j : ℕ) (hj : j ≤ 2*m) : |q.coeff j| * (h/R)^j ≤ M :=
    hmax j (mem_range.mpr (by omega))
  have hu : h/R ≤ 1 := by linarith
  have mass : (h/R/2)^m ≤ M := by
    obtain ⟨j, hj, low⟩ := large
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hq : 1 ≤ (2:ℝ)^m * |q.coeff j| := low
    calc
      _ ≤ (h/R)^j := pow_le_pow_of_le_one hd.le hu hj
      _ ≤ (h/R)^j * ((2:ℝ)^m * |q.coeff j|) := le_mul_of_one_le_right (by positivity) hq
      _ = |q.coeff j| * (h/R)^j * (2:ℝ)^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (scale j (by omega)) (by positivity)
  have deg : (partialSum q (2*m)).natDegree ≤ 2*m := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  have sub (x : ℝ) : p.eval x = (partialSum q (2*m)).eval ((1-x)/R) := by
    simp only [p, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_one, div_eq_inv_mul]
  have localize (x : ℝ) (loc : 32*(1-x)*H.eval x ≤ h) :
      32*((1-x)/R)*H.eval x ≤ h/R := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right loc hr.le
  have pos : 0 < M := lt_of_lt_of_le (by positivity) mass
  refine ⟨p, i, M, ?_, Nat.le_of_lt_succ (mem_range.mp hi), pos, ?_, ?_, ?_⟩
  · unfold p
    rw [natDegree_comp]
    have dx : (1-X:ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul deg ((natDegree_C_mul_le _ _).trans dx)).trans (by simp)
  · have eq : p.comp (1-X) = (partialSum q (2*m)).comp (C R⁻¹*X) := by
      unfold p
      rw [comp_assoc, mul_comp, C_comp, sub_comp, one_comp, X_comp, sub_sub_cancel]
    rw [eq, comp_C_mul_X_coeff, partialSum, finsetSum_coeff, sum_eq_single_of_mem i hi]
    · simp only [coeff_C_mul_X_pow, if_true, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R⁻¹^i)]
      unfold M
      rw [div_eq_inv_mul, mul_pow, mul_assoc]
    · intro j _ ne
      simp [Ne.symm ne]
  · intro x hx
    obtain ⟨nonneg, _, loc⟩ := kernel x ⟨hx.1, by linarith [hx.2]⟩
    rw [eval_mul, eval_pow, sub]
    exact (le_abs_self _).trans (outer_small scale hd
      (div_le_div_of_nonneg_right (by linarith [hx.2]) hr.le) pos nonneg (localize x loc))
  · intro x hx
    obtain ⟨nonneg, unit, loc⟩ := kernel x hx
    have eq : q.eval ((1-x)/R) = f.eval x := by
      simp [q, eval_comp, mul_div_cancel₀ _ hr.ne']
    rw [eval_sub, eval_mul, eval_mul, eval_pow, sub, mul_comm _ (f.eval x), ← sub_mul,
      abs_mul, abs_sub_comm, ← abs_mul, ← eq]
    exact (global_error coef hd hu (by omega) (div_nonneg (sub_nonneg.mpr hx.2) hr.le)
      (eq.symm ▸ total x hx) nonneg unit (localize x loc)).trans (relative_error hd tiny mass)

/-- Unit scale suffices at half radius. -/
theorem localized_taylor {f H : ℝ[X]} (hh : 0 < h) (tiny : h ≤ 1 / (2:ℝ)^64)
    (hm : 1 ≤ m)
    (total : ∀ x ∈ Set.Icc (-1:ℝ) 1, |f.eval x| ≤ 128)
    (large : ∃ i ≤ m, 1 ≤ (2:ℝ)^m * |(f.comp (1-X)).coeff i|)
    (coef : ∀ j, |(f.comp (1-X)).coeff j| ≤ 128 * (8:ℝ)^j)
    (kernel : ∀ x ∈ Set.Icc (-1:ℝ) 1,
      0 ≤ H.eval x ∧ H.eval x ≤ 1 ∧ 32 * (1-x) * H.eval x ≤ h) :
    ∃ (p : ℝ[X]) (i : ℕ) (M : ℝ), p.natDegree ≤ 2*m ∧ i ≤ 2*m ∧ 0 < M ∧
      M ≤ |(p.comp (1-X)).coeff i| * h^i ∧
      (∀ x ∈ Set.Icc (-1:ℝ) (1-h),
        (p * H^(10*(2*m))).eval x ≤ M / (2:ℝ)^(25*(2*m))) ∧
      ∀ x ∈ Set.Icc (-1:ℝ) 1,
        |(p * H^(10*(2*m)) - H^(10*(2*m)) * f).eval x| ≤ M / (2:ℝ)^(25*(2*m)) := by
  exact scaled_taylor (R := 1) hh one_pos (by simpa using tiny) hm total
    (by simpa using large) (by simpa using coef) kernel

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
