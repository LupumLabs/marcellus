import Max.Hypotheses.PolyMax.Packing.Coulomb.Gap

/-! # The distance gap for mixed signs

The absolute inverse-cube weights give a second moment. The signed
barycenter equation still bounds their first moment from below, with
a factor measuring cancellation. The gap is taken at the smaller scale
permitted by that factor.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Fraction of the total absolute inverse-cube weight left after cancellation. -/
def cancellation (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  |∑ i, weight p q x i| / ∑ i, weight p |q| x i

private theorem abs_weight (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :
    |weight p q x i| = weight p |q| x i := by
  rw [weight, weight, Pi.abs_apply, abs_div, abs_of_nonneg (by positivity : 0 ≤ dist x (p i) ^ 3)]

private theorem weight_nonneg (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :
    0 ≤ weight p |q| x i := (abs_weight p q x i) ▸ abs_nonneg _

private theorem total_pos (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) :
    0 < ∑ i, weight p |q| x i := by
  obtain ⟨i, hi⟩ := act
  refine sum_pos' (fun j _ => weight_nonneg p q x j) ⟨i, mem_univ i, ?_⟩
  rw [weight, Pi.abs_apply]
  exact div_pos (abs_pos.mpr hi) (pow_pos (dist_pos.mpr (off i)) _)

theorem cancellation_mem (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    cancellation p q x ∈ Set.Icc (0 : ℝ) 1 := by
  have pos := sum_nonneg (s := univ) (fun i _ => weight_nonneg p q x i)
  refine ⟨div_nonneg (by positivity) pos, div_le_one_of_le₀ ?_ pos⟩
  simpa only [abs_weight] using abs_sum_le_sum_abs (weight p q x) univ

private theorem moment (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ∑ i, dist x (p i) ^ 2 * weight p |q| x i = Kelvin.potential p |q| x := by
  unfold Kelvin.potential
  refine sum_congr rfl fun i _ => ?_
  have := dist_ne_zero.mpr (off i)
  rw [weight]
  field_simp

theorem lengthSq_abs_lower (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    {d : ℝ} (hd : 0 ≤ d) (low : ∀ i, d ≤ dist x (p i)) :
    d ^ 2 ≤ lengthSq p |q| x := by
  rw [lengthSq, le_div_iff₀ (total_pos act off), mul_sum, ← moment off]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (low i) 2)
    (weight_nonneg p q x i)

private theorem first_moment (eq : Equilibrium p q x) (c : Space) :
    dist x c * |∑ i, weight p q x i| ≤ ∑ i, dist c (p i) * weight p |q| x i := by
  have mean : ∑ i, weight p q x i • (p i - c) = (∑ i, weight p q x i) • (x - c) := by
    have e := eq.2
    rw [field_eq, sub_eq_zero] at e
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, e]
  have h := norm_sum_le univ (fun i => weight p q x i • (p i - c))
  rw [mean, norm_smul, Real.norm_eq_abs, mul_comm, ← dist_eq_norm] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_weight, ← dist_eq_norm, dist_comm, mul_comm]

/-- For a coarse scale t and a finer scale s ≤ κt, every representative
site c at distance in [2t,6t] has a site outside its s-ball. A gap (s,L)
in distances from c forces sL ≤ 4D₀², with D₀² computed using |q|. -/
theorem signed_gap (act : ∃ i, q i ≠ 0) (eq : Equilibrium p q x)
    {s t : ℝ} {c : Space} (hs : 0 < s) (ht : 0 < t)
    (small : s ≤ cancellation p q x * t) (low : ∀ i, 2*t ≤ dist x (p i))
    (lo : 2*t ≤ dist x c) (hi : dist x c ≤ 6*t) :
    (∃ i, s < dist c (p i)) ∧ ∀ L : ℝ, s < L →
      (∀ i, s < dist c (p i) → L ≤ dist c (p i)) → s * L ≤ 4 * lengthSq p |q| x := by
  let u := dist x c / (2*t)
  have one : 1 ≤ u := (le_div_iff₀ (by positivity : 0 < 2*t)).mpr (by simpa using lo)
  have three : u ≤ 3 := (div_le_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith)
  have pu : 0 < u := lt_of_lt_of_le one_pos one
  have a : dist x c = u * (2*t) := (div_mul_cancel₀ _ (by positivity : 2*t ≠ 0)).symm
  have total := total_pos act eq.1
  have first : (2*s*u) * (∑ i, weight p |q| x i) ≤
      ∑ i, dist c (p i) * weight p |q| x i := by
    refine le_trans ?_ (first_moment eq c)
    rw [a]
    have scaled := mul_le_mul_of_nonneg_right small total.le
    rw [mul_right_comm (cancellation _ _ _), cancellation, div_mul_cancel₀ _ total.ne'] at scaled
    linarith only [mul_le_mul_of_nonneg_left scaled pu.le]
  constructor
  · by_contra! near
    have bound : (2*s*u) * (∑ i, weight p |q| x i) ≤ s * (∑ i, weight p |q| x i) := by
      refine first.trans ?_
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (near i) (weight_nonneg p q x i)
    exact bound.not_gt (mul_lt_mul_of_pos_right (by nlinarith) total)
  intro L hL gap
  have pos := hs.trans hL
  have pu' : 0 < 2*u - 1 := by linarith
  have term (i) : L * dist c (p i) - s * L ≤ 4 * (2*u-1) * dist x (p i)^2 := by
    have g : L * dist c (p i) - s * L ≤ dist c (p i) ^ 2 := by
      by_cases h : s < dist c (p i)
      · nlinarith [mul_le_mul_of_nonneg_right (gap i h) (dist_nonneg (x := c) (y := p i))]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) pos.le]
    have tri : dist c (p i) ≤ (1+u) * dist x (p i) := by
      linarith only [dist_triangle_left c (p i) x, a, mul_le_mul_of_nonneg_left (low i) pu.le]
    refine g.trans ((pow_le_pow_left₀ dist_nonneg tri 2).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ pu'
  apply le_of_mul_le_mul_right _ total
  rw [lengthSq, ← mul_assoc _ (4:ℝ), mul_assoc _ (_ / _), div_mul_cancel₀ _ total.ne',
    ← moment eq.1, mul_comm _ (4:ℝ)]
  have step := mul_le_mul_of_nonneg_left first pos.le
  calc
    _ = L * ((2*s*u) * (∑ i, weight p |q| x i)) - (s*L) * (∑ i, weight p |q| x i) := by ring
    _ ≤ _ := sub_le_sub step (le_refl _)
    _ ≤ _ := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← sub_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (term i) (weight_nonneg p q x i)

end
end Max.Hypotheses.PolyMax.Packing
