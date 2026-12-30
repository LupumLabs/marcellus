import Max.Hypotheses.PolyMax.Projective.Count.Path

/-! # A nonnegative count from all the mixed signed counts -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}

variable {σ : Finset (Fin n) → ℝ} {z : ℂ}

/-- Real roots cost zero or two. Each nonreal root costs one. -/
def price (d w : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (z : ℂ) : ℝ :=
  if z.im = 0 then 1 - σ (arc d z) * orientation (cross d w z z).re else 1

def mass (d c : Fin n → ℝ) (r : Fin b → ℝ) (σ : Finset (Fin n) → ℝ) (y : Fin b → ℂ) :=
  ∏ i, price d (weights d c r y) σ (y i)

theorem price_conj (d w : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (z : ℂ) :
    price d w σ (conj z) = price d w σ z := by
  by_cases h : z.im = 0
  · rw [Complex.conj_eq_iff_im.mpr h]
  simp [price,h]

theorem price_real {w : Fin n → ℝ} (signs : ∀ s, σ s = 1 ∨ σ s = -1)
    (hz : z.im = 0) (simple : cross d w z z ≠ 0) :
    price d w σ z = 0 ∨ price d w σ z = 2 := by
  have e := Complex.conj_eq_iff_im.mpr hz
  have re : (cross d w z z).re ≠ 0 := by
    rw [← Complex.ofReal_ne_zero,Complex.conj_eq_iff_re.mp (show conj (cross d w z z) =
      cross d w z z by rw [conj_cross,e])]
    exact simple
  rw [price,if_pos hz]
  rcases signs (arc d z) with h|h <;> rcases re.lt_or_gt with l|l <;>
    norm_num [orientation,h,l,l.not_gt]

theorem Fiber.mass_nonneg (h : Fiber d c r S) (signs : ∀ s, σ s = 1 ∨ σ s = -1)
    (hy : y ∈ S) : 0 ≤ mass d c r σ y := by
  refine prod_nonneg fun i _ => ?_
  by_cases z : (y i).im = 0
  · rcases price_real (d := d) (w := weights d c r y) signs z (h.simple y hy i) with eq|eq <;>
      norm_num [eq]
  simp [price,z]

private def correction (d w : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (z : ℂ) :=
  if conj z = z then -σ (arc d z) * orientation (cross d w z z).re else 0

private theorem expand (d c : Fin n → ℝ) (r : Fin b → ℝ)
    (σ : Finset (Fin n) → ℝ) (y : Fin b → ℂ) :
    mass d c r σ y =
      ∑ s ∈ (univ : Finset (Fin b)).powerset, ∏ i ∈ s, correction d (weights d c r y) σ (y i) := by
  rw [← prod_one_add]
  refine prod_congr rfl fun i _ => ?_
  simp only [price,correction,Complex.conj_eq_iff_im]
  split <;> ring

private theorem sum_restricted (d c : Fin n → ℝ) (r : Fin b → ℝ) (S : Finset (Fin b → ℂ))
    (σ : Finset (Fin n) → ℝ) (s : Finset (Fin b)) :
    ∑ y ∈ S, ∏ i ∈ s, correction d (weights d c r y) σ (y i) =
      ∑ a : Fin b → Finset (Fin n), (∏ i ∈ s, -σ (a i)) * degree d c r S s a := by
  let f := fun y => ∏ i ∈ s, -σ (arc d (y i)) * orientation (slope d (weights d c r y) y i).re
  have eq : (∑ y ∈ S, ∏ i ∈ s, correction d (weights d c r y) σ (y i)) =
      ∑ y ∈ S with project s y = y, f y := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    unfold correction
    rw [prod_ite_zero]
    by_cases h : project s y = y
    · rw [if_pos h,if_pos (project_eq.mp h)]
      rfl
    rw [if_neg h,if_neg (mt project_eq.mpr h)]
  rw [eq,← sum_fiberwise _ (labels d s)]
  refine sum_congr rfl fun a _ => ?_
  rw [filter_filter]
  unfold degree restricted
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have key : a i = arc d (y i) := by
    rw [← (mem_filter.mp hy).2.2,labels,if_pos hi]
  rw [key]

/-- Sign labels can be chosen after specifying the two regular endpoints. -/
theorem Fiber.mass_invariant [NeZero n] (hd : Function.Injective d) (zero : d 0 = 0)
    (same : ∀ j, 0 < c j * c' j) (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, 0 ≤ r' i)
    (h : Fiber d c r S) (h' : Fiber d c' r' T) (σ : Finset (Fin n) → ℝ) :
    ∑ y ∈ S, mass d c r σ y = ∑ y ∈ T, mass d c' r' σ y := by
  simp_rw [expand]
  rw [sum_comm, sum_comm (s := T)]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [sum_restricted,degree_invariant hd zero same hr hr' h h' s]

end
end Max.Hypotheses.PolyMax.Projective
