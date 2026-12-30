import Max.Hypotheses.PolyMax.Annulus.Fractional.Sparse

/-! # Relative change from the four signed coordinate projections -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Path Finset

variable {m k : ℕ} {b B : ℝ}

private theorem scaled_log {x y : ℝ} (px : 0 < x) (py : 0 < y) (bound : y ≤ B) :
    y-x ≤ B * |Real.log x - Real.log y| := by
  have h := Real.log_le_sub_one_of_pos (div_pos px py)
  rw [Real.log_div px.ne' py.ne'] at h
  have d := mul_le_mul_of_nonneg_left h py.le
  rw [mul_sub y (x/y) 1,mul_div_cancel₀ _ py.ne',mul_one] at d
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (abs_nonneg _))
  linarith only [d,mul_le_mul_of_nonneg_left (neg_abs_le (Real.log x - Real.log y)) py.le]

private theorem relative {x y : ℝ} (px : 0 < x) (py : 0 < y) (hx : x ≤ B) (hy : y ≤ B) :
    |x-y| ≤ B * |Real.log x - Real.log y| := by
  refine abs_sub_le_iff.mpr ⟨?_,scaled_log px py hy⟩
  rw [abs_sub_comm]
  exact scaled_log py px hx

private def height (b x : ℝ) := b + max 0 x

private def delta (b x y : ℝ) := |Real.log (height b x) - Real.log (height b y)|

private theorem component (hb : 0 < b) (hB : b ≤ B) {x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x-y| ≤ 2*B * (delta b x y + delta b (-x) (-y)) := by
  have high (u : ℝ) (hu : |u| ≤ B) : height b u ≤ 2*B := by
    have le := max_le (hb.le.trans hB) ((le_abs_self _).trans hu)
    unfold height; linarith
  have low (u : ℝ) : 0 < height b u := hb.trans_le (le_add_of_nonneg_right (le_max_left ..))
  have repr (u : ℝ) : u = height b u - height b (-u) := by
    unfold height
    rcases le_total 0 u with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]; ring
    rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]; ring
  rw [mul_add]
  refine le_trans (b := |(height b x - height b y) - (height b (-x) - height b (-y))|) ?_ ?_
  · apply le_of_eq; congr 1; linarith only [repr x,repr y]
  refine (abs_sub ..).trans (add_le_add (relative (low _) (low _) (high x hx) (high y hy))
    (relative (low _) (low _) (high (-x) ?_) (high (-y) ?_)))
  · rwa [abs_neg]
  rwa [abs_neg]

private def cost (b : ℝ) (x y : ℂ) :=
  2 * ((delta b x.re y.re + delta b (-x.re) (-y.re)) +
    (delta b x.im y.im + delta b (-x.im) (-y.im)))

private theorem charge {x y : ℂ} (hb : 0 < b) (h : b ≤ max ‖x‖ ‖y‖) :
    gap x y ≤ cost b x y := by
  have l := le_max_left ‖x‖ ‖y‖
  have r := le_max_right ‖x‖ ‖y‖
  have re := component hb h ((Complex.abs_re_le_norm x).trans l) ((Complex.abs_re_le_norm y).trans r)
  have im := component hb h ((Complex.abs_im_le_norm x).trans l) ((Complex.abs_im_le_norm y).trans r)
  rw [gap,div_le_iff₀ (hb.trans_le h)]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add re im).trans_eq ?_)
  unfold cost; ring

private theorem sum_delta (hb : 0 < b) (le : b ≤ B) {f : Fin m → ℝ} (hi : ∀ i, f i ≤ B)
    (levels : Levels f k) : ∑ i, delta b (f (src i)) (f (dst i)) ≤
      k * Real.log (2*B/b) := by
  apply ((levels.floor 0).shift b).sum hb (by linarith)
  · exact fun i => le_add_of_nonneg_right (le_max_left ..)
  intro i
  have u := max_le (hb.le.trans le) (hi i)
  linarith

/-- Total change pays a fixed cost on the few edges touching deep labels. -/
theorem change_le {z : Fin m → ℂ} (hb : 0 < b) (le : b ≤ B) (hi : ∀ i, ‖z i‖ ≤ B)
    (small : (Finset.univ.filter fun i => ‖z i‖ ≤ b).card ≤ 3)
    (levels : ∀ a c : ℝ, Levels (fun i => a * (z i).re + c * (z i).im) k) :
    change z ≤ 8*k * Real.log (2*B/b) + 12 := by
  have re (i) := (Complex.abs_re_le_norm (z i)).trans (hi i)
  have im (i) := (Complex.abs_im_le_norm (z i)).trans (hi i)
  have pos (i) : 0 ≤ cost b (z (src i)) (z (dst i)) := by unfold cost delta; positivity
  refine (except_three _ small (show (0:ℝ) ≤ 2 by norm_num) pos (fun _ => gap_le_two ..)
    (fun i h _ => charge hb ((lt_of_not_ge (fun t => h (mem_filter.mpr
      ⟨Finset.mem_univ _,t⟩))).le.trans (le_max_left ..)))).trans ?_
  simp only [cost,← mul_sum,sum_add_distrib]
  have a := sum_delta hb le (fun i => (le_abs_self _).trans (re i))
    (k := k) (by simpa using levels 1 0)
  have c := sum_delta hb le (fun i => (neg_le_abs _).trans (re i))
    (k := k) (by simpa using levels (-1) 0)
  have d := sum_delta hb le (fun i => (le_abs_self _).trans (im i))
    (k := k) (by simpa using levels 0 1)
  have e := sum_delta hb le (fun i => (neg_le_abs _).trans (im i))
    (k := k) (by simpa using levels 0 (-1))
  linarith only [a,c,d,e]

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
