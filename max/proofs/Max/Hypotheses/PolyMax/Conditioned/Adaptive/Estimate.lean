import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Geometry
import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Kernel
import Max.Hypotheses.PolyMax.Conditioned.Estimate

/-! # A strict local well of the squared polynomial approximation

The size of the polynomial multiplier varies between wells. Even its
variation across a single ball is allowed to be exponential in the
degree, paid for by the extra accuracy in the gap.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Adaptive

open Electrostatics Packing.Charts Finset

set_option autoImplicit false
noncomputable section

variable {n L k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {x y : Space} {j : Fin n} {c : Chart Space} {r : ℝ}

def error (k m : ℕ) (r s : ℝ) := r * s / 2^(2*k+2*m+32)

theorem estimate [DecidableEq Space] (h : Fits (univ.image p) c x r)
    (deep : theta p x j ≤ cutoff) (bits : (2:ℝ)^k * (theta p x j / 2)^L ≤ 2)
    (hy : dist x y ≤ r/8) (q : Fin n → ℝ) :
    ‖vector c (series (order L)) p q y - field p q y‖ ≤ error k (order L) r (slope p q y) := by
  have dom := domain_of_fits h hy
  rw [error,slope,mul_div_right_comm,Finset.mul_sum,vector,field,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,← dist_eq_norm y (p i)]
  let d := dist y (p i)
  let R := c.scaleAt (p i) y
  have hd : 0 < d := dist_pos.mpr (dom.away i)
  have hp : 0 < R := (dom.bounds i).1
  have high : (d/R)^2 ≤ 12 := (h.sq_bounds hy (mem_image_of_mem p (mem_univ i))).2
  obtain ⟨a,b⟩ := normalized h deep hy i
  have gain := scalar (by positivity) high hd.le h.positive.le (theta_nonneg p x j) deep bits a b
  rw [Real.sqrt_sq (by positivity : 0 ≤ d/R),div_pow] at gain
  have eq : q i * kernel c (series (order L)) (p i) y - q i/d^3 =
      q i / d^3 * (d^3/R^3 * (series (order L)).eval ((d/R)^2) - 1) := by
    change q i * ((series (order L)).eval ((d/R)^2) / R^3) - _ = _
    field_simp
  change |q i * kernel _ _ _ _ - q i/d^3| * d ≤ _ * (|q i| / d^3)
  rw [eq, abs_mul,abs_div,abs_of_pos (pow_pos hd _),mul_assoc,mul_comm _ (|q i| / d^3)]
  exact mul_le_mul_of_nonneg_left gain (by positivity)

private theorem variation [DecidableEq Space] (h : Fits (univ.image p) c x r)
    (hy : dist x y ≤ r/8) (q : Fin n → ℝ) (m : ℕ) :
    multiplier c m x ≤ 2^(2*m+4) * multiplier c m y ∧ slope p q x ≤ 8 * slope p q y := by
  have hr := h.positive
  have low (i) := h.minimal _ (mem_image_of_mem p (mem_univ i))
  have dom := domain_of_fits h hy
  constructor
  · rw [multiplier,multiplier,← mul_pow]
    exact pow_le_pow_left₀ dist_nonneg
      (by linarith [h.minimal _ h.center,dist_triangle x y c.center]) _
  · rw [slope,slope,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hd := hr.trans_le (low i)
    have hd' := dist_pos.mpr (dom.away i)
    have up : dist y (p i) ≤ 2 * dist x (p i) := by
      linarith [dist_triangle_left y (p i) x, low i]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg up 3) (abs_nonneg (q i))]

private theorem compare {s : ℝ} (k m : ℕ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (2^(2*m+4) * 2 * 8 + 1) * error k m r s ≤ r * s / 2^(2*k+16) := by
  have a : (1:ℝ) ≤ 2^(2*m+4) := one_le_pow₀ (by norm_num)
  have b : 2^(2*m+4) * 2 * 8 + (1:ℝ) ≤ 2^(2*m+16) := by
    rw [show 2*m+16 = 2*m+4+12 by omega,pow_add _ _ 12]
    linarith
  refine (mul_le_mul_of_nonneg_right b (by unfold error; positivity :
    0 ≤ error k m r s)).trans ?_
  rw [error,show 2*k+2*m+32=2*k+16+(2*m+16) by omega,pow_add _ (2*k+16)]
  apply le_of_eq
  field_simp

/-- The score is the norm of a polynomial vector in parabolic coordinates. -/
def score (c : Chart Space) (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (y : Space) :=
  multiplier c (order L) y * ‖vector c (series (order L)) p q y‖

/-- This level depends on the individual root and its clearance. -/
def level (c : Chart Space) (p : Fin n → Space) (q : Fin n → ℝ) (L k : ℕ) (r : ℝ)
    (x : Space) := multiplier c (order L) x * (2 * error k (order L) r (slope p q x))

theorem well [DecidableEq Space] (h : Fits (univ.image p) c x r)
    (active : ∃ i, q i ≠ 0) (good : SlopeResolved p q k x)
    (deep : theta p x j ≤ cutoff) (bits : (2:ℝ)^k * (theta p x j / 2)^L ≤ 2) :
    score c p q L x < level c p q L k r x ∧
      ∀ y, dist x y = radius k r → dist x y ≤ r/8 → level c p q L k r x ≤ score c p q L y := by
  have hr := h.positive
  have low (i) := h.minimal _ (mem_image_of_mem p (mem_univ i))
  have hit : ∃ i, dist x (p i) = r := by
    obtain ⟨a,ha,eq⟩ := h.realized
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨i,eq⟩
  have hx := hr.trans_le (h.minimal _ h.center)
  have sp := slope_pos active good.root.1
  constructor
  · have E := estimate h deep bits (by rw [dist_self]; positivity : dist x x ≤ r/8) q
    rw [good.root.2,sub_zero] at E
    have ep : 0 < error k (order L) r (slope p q x) := by unfold error; positivity
    exact mul_lt_mul_of_pos_left (E.trans_lt (by linarith only [ep])) (pow_pos hx _)
  intro y edge hy
  have sy := slope_pos active (domain_of_fits h hy).away
  have my : 0 ≤ multiplier c (order L) y := by unfold multiplier; positivity
  obtain ⟨mv,sv⟩ := variation h hy q (order L)
  have err : error k (order L) r (slope p q x) ≤ 8 * error k (order L) r (slope p q y) := by
    rw [error,error,← mul_div_assoc,mul_left_comm 8]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sv hr.le) (by positivity)
  have lower := good.barrier active hit low edge
  have triangle := norm_sub_norm_le (field p q y) (vector c (series (order L)) p q y)
  rw [norm_sub_rev] at triangle
  have bound : 2^(2*order L+4) * 2 * 8 * error k (order L) r (slope p q y) ≤
      ‖vector c (series (order L)) p q y‖ := by
    linarith only [triangle,lower,estimate h deep bits hy q,compare k (order L) hr.le sy.le]
  unfold level score
  refine (mul_le_mul mv (mul_le_mul_of_nonneg_left err (by norm_num : (0:ℝ) ≤ 2))
    (by unfold error; positivity) (by positivity)).trans ?_
  exact (show _ = multiplier c (order L) y * (2^(2*order L+4) * 2 * 8 *
    error k (order L) r (slope p q y)) by ring).le.trans (mul_le_mul_of_nonneg_left bound my)

end
end Max.Hypotheses.PolyMax.Conditioned.Adaptive
