import Max.Hypotheses.PolyMax.Conditioned.Polynomial
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # Relative accuracy of the polynomial test

For a distant site, its inverse cube is evaluated at a ratio close
to one. Vanishing error there recovers the extra factor of distance
that separates the derivative scale from the field scale.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {r ε : ℝ}
    {c : Chart Space} {P : Polynomial ℝ}

structure Accurate (P : Polynomial ℝ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  small : ε ≤ 1/64
  error : ∀ z : ℝ, 1/8 ≤ z → z ≤ 12 → |(Real.sqrt z)^3 * P.eval z - 1| ≤ ε * |z-1|

structure Domain (p : Fin n → Space) (c : Chart Space) (y : Space) : Prop where
  radial : 0 < dist y c.center
  bounds : ∀ i, 0 < c.scaleAt (p i) y ∧ 3/8 ≤ dist y (p i) / c.scaleAt (p i) y ∧
    dist y (p i) / c.scaleAt (p i) y ≤ 10/3

theorem Domain.away (g : Domain p c y) (i : Fin n) : y ≠ p i := by
  obtain ⟨pos,lo,_⟩ := g.bounds i
  exact dist_pos.mp (lt_of_lt_of_le (by positivity) ((le_div_iff₀ pos).mp lo))

theorem domain_of_fits [DecidableEq Space] (h : Fits (Finset.univ.image p) c x r)
    (close : dist x y ≤ r/8) : Domain p c y := by
  have pos := h.positive
  exact ⟨by linarith [h.minimal _ h.center,dist_triangle x y c.center],
    fun i => h.bounds close (Finset.mem_image_of_mem p (Finset.mem_univ i))⟩

private theorem ratio {d R t : ℝ} (pos : 0 < R) (low : 0 < d) (upper : d/R ≤ 10/3)
    (near : |d-R| ≤ 4*t) : |(d/R)^2-1| * d ≤ 80*t := by
  have ht : 0 ≤ t := by linarith [abs_nonneg (d-R)]
  have eq : (d/R)^2-1 = (d/R + 1) * (d-R)/R := by field_simp; ring
  rw [eq,abs_div,abs_of_pos pos,abs_mul,abs_of_pos (by positivity : 0 < d/R + 1),
    div_mul_eq_mul_div, mul_div_assoc]
  calc
    _ ≤ (5 * (4*t)) * 4 := mul_le_mul
      (mul_le_mul (by linarith) near (abs_nonneg _) (by norm_num))
      (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

private theorem Accurate.term (h : Accurate P ε) (g : Domain p c y) (i : Fin n) :
    let d := dist y (p i)
    let w := kernel c P (p i) y
    (1/2 ≤ d^3 * w ∧ d^3 * w ≤ 2) ∧ |d^3*w-1| * d ≤ 80*ε*dist y c.center := by
  intro d w
  let R := c.scaleAt (p i) y
  obtain ⟨pos,lo,hi⟩ := g.bounds i
  change 0 < R at pos
  change 3/8 ≤ d/R at lo
  change d/R ≤ 10/3 at hi
  have hd : 0 < d := dist_pos.mpr (g.away i)
  have lower : 1/8 ≤ (d/R)^2 := le_trans (by norm_num : (1:ℝ)/8 ≤ (3/8)^2)
    (pow_le_pow_left₀ (by norm_num) lo 2)
  have upper : (d/R)^2 ≤ 12 := le_trans
    (pow_le_pow_left₀ (by positivity : 0 ≤ d/R) hi 2) (by norm_num)
  have err := h.error _ lower upper
  rw [Real.sqrt_sq (by positivity : 0 ≤ d/R), div_pow] at err
  have eq : d^3*w = d^3 / R^3 * P.eval ((d/R)^2) := by
    change d^3 * (P.eval ((d/R)^2) / R^3) = _
    ring
  rw [eq]
  constructor
  · have a := err.trans (mul_le_mul h.small (by rw [abs_le]; constructor <;> linarith :
      |(d/R)^2-1| ≤ 12) (abs_nonneg _) (by norm_num))
    constructor <;> linarith [(abs_le.mp a).1, (abs_le.mp a).2]
  · have near : |d-R| ≤ 4*dist y c.center := by
      have t := g.radial
      have le : d ≤ 10/3*R := (div_le_iff₀ pos).mp hi
      unfold R Chart.scaleAt at *
      split_ifs at * <;> rw [abs_le] <;> unfold d at * <;>
        constructor <;> linarith [dist_triangle y c.center (p i),dist_triangle_left c.center (p i) y]
    refine (mul_le_mul_of_nonneg_right err hd.le).trans ?_
    rw [mul_assoc, mul_comm 80, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ratio pos hd hi near) h.nonneg

theorem Accurate.size (h : Accurate P ε) (g : Domain p c y) (q : Fin n → ℝ) :
    dist y c.center * slope p q y ≤ 2 * size c P p q y ∧
      size c P p q y ≤ 2 * (dist y c.center * slope p q y) := by
  have le (i) : |q i| / dist y (p i)^3 ≤ 2 * (|q i| * kernel c P (p i) y) ∧
      |q i| * kernel c P (p i) y ≤ 2 * (|q i| / dist y (p i)^3) := by
    have term := (h.term g i).1
    have pos := pow_pos (dist_pos.mpr (g.away i)) 3
    constructor
    · rw [div_le_iff₀ pos]
      nlinarith only [mul_le_mul_of_nonneg_left term.1 (abs_nonneg (q i))]
    · rw [← mul_div_assoc,le_div_iff₀ pos]
      nlinarith only [mul_le_mul_of_nonneg_left term.2 (abs_nonneg (q i))]
  unfold Conditioned.size slope
  rw [mul_left_comm 2,mul_left_comm 2 (dist y c.center),Finset.mul_sum _ _ 2,Finset.mul_sum _ _ 2]
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (le i).1) dist_nonneg,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (le i).2) dist_nonneg⟩

private theorem contribution {a t d w : ℝ} (hd : 0 < d) (dw : |d^3*w-1| * d ≤ t) :
    |a*w - a/d^3| * d ≤ t * (|a| / d^3) := by
  have eq : a*w - a/d^3 = a/d^3 * (d^3*w-1) := by field_simp
  rw [eq,abs_mul,abs_div,abs_of_pos (pow_pos hd 3),mul_assoc,mul_comm t]
  exact mul_le_mul_of_nonneg_left dw (by positivity)

theorem Accurate.vector (h : Accurate P ε) (g : Domain p c y) (q : Fin n → ℝ) :
    ‖vector c P p q y - field p q y‖ ≤ 80*ε * (dist y c.center * slope p q y) := by
  unfold Conditioned.vector field slope
  rw [← Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← dist_eq_norm y (p i)]
  exact contribution (dist_pos.mpr (g.away i)) (h.term g i).2

end
end Max.Hypotheses.PolyMax.Conditioned
