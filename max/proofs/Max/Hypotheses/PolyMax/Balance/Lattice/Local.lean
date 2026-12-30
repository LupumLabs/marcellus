import Max.Hypotheses.PolyMax.Balance.Lattice.Factor

/-! # All exceptional roots concentrate at the row

The total and axial moments express the combined absolute negative
weight entirely in terms of the positive row. Outside a fixed ball,
multiplication by the cube of the first distance makes the row side
uniformly small. This works for arbitrary row strengths in `(0,s³)`.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics Filter Topology Metric

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {m : ℕ} {s : ℝ} {u : ℝ × ℝ} {x : Space} {r : Fin m → ℝ}

private theorem weight_identity (h : Exceptional (sites m s) (array s u r) x) :
    let w := weight (sites m s) (array s u r) x;
    -(w (.inl 0) + w (.inl 1)) = ∑ i : Fin m, (2 + s * i) * w (.inr i) := by
  let w := weight (sites m s) (array s u r) x
  have ht : ∑ i, w i = 0 := h.2
  have hy : (∑ i, w i • sites m s i) 1 = 0 :=
    congrArg (fun v : Space => v 1) ((exceptional_iff _ _ _).mp h).2.2
  rw [sum_coord,Fintype.sum_sum_type,Fin.sum_univ_four] at hy
  rw [Fintype.sum_sum_type,Fin.sum_univ_four] at ht
  norm_num [sites,background,point] at hy
  change -(w _ + w _) = _
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,mul_comm (s * _)]
  linarith

private theorem ratio_le {a b : Space} {R : ℝ} (hr : 0 < R)
    (small : ‖b‖ ≤ R/2) (large : R ≤ ‖x‖) :
    dist x a ≤ (2 + 2 * ‖a‖ / R) * dist x b := by
  have low := dist_triangle x b 0
  have high := dist_triangle x 0 a
  rw [dist_zero_right,dist_zero_right] at low
  rw [dist_zero_right,dist_zero_left] at high
  have h : R ≤ 2 * dist x b := by linarith
  have t : ‖a‖ ≤ (2 * ‖a‖ / R) * dist x b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg a)]
  linarith

private theorem impossible_far {R : ℝ} (hr : 0 < R) (hs : 0 < s)
    (hu : 0 < u.1) (active : ∀ j, 0 < r j ∧ r j < s^3)
    (small : ∀ j : Fin m, ‖sites m s (.inr j)‖ ≤ R/2)
    (cost : ∑ j : Fin m, (2 + s*j)*s^3*(2 + 2*‖background 0‖/R)^3 < 3*√3*u.1)
    (h : Exceptional (sites m s) (array s u r) x) : ‖x‖ < R := by
  by_contra! far
  let w := weight (sites m s) (array s u r) x
  let d (i) := dist x (sites m s i)
  have pos (i) : 0 < d i := dist_pos.mpr (h.1.1 i)
  have neg : w (.inl 1) < 0 := by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (show 0 < 3*√3*u.1 by positivity))
      (pow_pos (pos _) _)
  have e : -w (.inl 0) * d (.inl 0)^3 = 3*√3*u.1 := by
    change -(-(3*√3*u.1) / d (.inl 0)^3) * d (.inl 0)^3 = _
    rw [neg_div,neg_neg,div_mul_cancel₀ _ (pow_ne_zero 3 (pos _).ne')]
  apply cost.not_ge
  calc
    _ = -w (.inl 0) * d (.inl 0)^3 := e.symm
    _ ≤ -(w (.inl 0)+w (.inl 1))*d (.inl 0)^3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_pos (pos _) _).le
    _ = ∑ j : Fin m, (2+s*j) * w (.inr j) * d (.inl 0)^3 := by
      rw [← Finset.sum_mul]
      exact congrArg (· * d (.inl 0)^3) (weight_identity h)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ratio : d (.inl 0) ≤ (2 + 2*‖background 0‖/R) * d (.inr j) :=
        ratio_le hr (small j) far
      have pw := pow_le_pow_left₀ (pos _).le ratio 3
      rw [mul_pow] at pw
      change (r j / d (.inr j)^3)*d (.inl 0)^3 ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos (pos _) _),mul_assoc]
      exact mul_le_mul (active j).2.le pw (pow_pos (pos _) _).le (by positivity)

/-- A property uniform over all row charges strictly between zero and `s³`. -/
def Controlled (m : ℕ) (s : ℝ) (u : ℝ × ℝ) : Prop :=
  ∀ r : Fin m → ℝ, (∀ j, 0 < r j ∧ r j < s^3) → ∀ x,
    Exceptional (sites m s) (array s u r) x → x 0 = 0 ∧ 0 < correction s u x

theorem controlled (m : ℕ) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), 0 < p.1 → Controlled m p.1 p.2 := by
  have ne (i : Fin 4) : (0 : Space) ≠ background i := by
    intro h
    have e := congrArg (fun x : Space => x 1) h
    fin_cases i <;> norm_num [background] at e
  have pos : ∀ᶠ q : (ℝ × ℝ × ℝ) × Space in 𝓝 ((0,1,0),0),
      0 < correction q.1.1 q.1.2 q.2 :=
    (smooth_correction 0 (1,0) ne).continuousAt.eventually
      (lt_mem_nhds (by norm_num [correction_zero]))
  obtain ⟨R,hR,ball⟩ := Metric.eventually_nhds_iff.mp pos
  have close : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), dist p (0,1,0) < R :=
    Metric.eventually_nhds_iff.mpr ⟨R,hR,fun _ h => h⟩
  have sm : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), ∀ j : Fin m, ‖sites m p.1 (.inr j)‖ ≤ R/2 := by
    apply eventually_all.mpr
    intro j
    have h : ContinuousAt (fun p : ℝ × ℝ × ℝ => ‖sites m p.1 (.inr j)‖) (0,1,0) := by
      apply ContinuousAt.norm
      change ContinuousAt (fun p : ℝ × ℝ × ℝ => point p.1 (j,0)) _
      have e : (fun p : ℝ × ℝ × ℝ => point p.1 (j,0)) =
          fun p => p.1 • point 1 (j,0) := by
        ext p i
        fin_cases i <;> simp [point]
      rw [e]
      fun_prop
    have zero : sites m 0 (.inr j) = 0 := by
      ext i
      fin_cases i <;> simp [sites,point]
    exact h.eventually (ge_mem_nhds (by simp only [zero,norm_zero]; positivity))
  have cost : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0),
      ∑ j : Fin m, (2 + p.1*j)*p.1^3*(2 + 2*‖background 0‖/R)^3 < 3*√3*p.2.1 := by
    apply (show ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      ∑ j : Fin m, (2 + p.1*j)*p.1^3*(2 + 2*‖background 0‖/R)^3) (0,1,0) from by
      fun_prop).eventually_lt (show ContinuousAt (fun p : ℝ × ℝ × ℝ => 3*√3*p.2.1) (0,1,0)
        from by fun_prop)
    simp
  have positive : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), 0 < p.2.1 :=
    continuousAt_snd.fst.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [close,sm,cost,positive] with p hp hsm hc hu hs r active x hx
  have b := impossible_far hR hs hu active hsm hc hx
  have good : 0 < correction p.1 p.2 x := ball (y := (p,x)) (by
    rw [Prod.dist_eq,dist_zero_right]
    exact max_lt hp b)
  have f := (factor p.2 r hx.1.1).1
  have e : gross p.1 p.2 r x = 0 := hx.2
  rw [hx.1.2,PiLp.zero_apply,e,zero_add] at f
  exact ⟨(mul_eq_zero.mp f.symm).resolve_right good.ne',good⟩

end
end Max.Hypotheses.PolyMax.Balance.Lattice
