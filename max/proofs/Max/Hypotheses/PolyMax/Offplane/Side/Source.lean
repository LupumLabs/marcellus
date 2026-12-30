import Max.Hypotheses.PolyMax.Offplane.Side.Loewner

/-! # A lower bound for the tangent gap of one source

Two real sums give the squared distances at the base and the tip. When both
are positive, a certificate bounds the gap below by a sum of two kernel pairings.
Each pairing is nonnegative on weights with a nonnegative graph form.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- The defect of one source in the ratios, cleared of denominators. For positive ratios ρ i,
real weights c i of any sign and τ ≥ 0 with τ² ∑ c = ∑ c ρ⁻²: τ⁵ times (∑ c) (∑ c ρ) minus
half the form of the base kernel in c, minus τ⁴ (∑ c)², minus half the form of the tip kernel
in the weights c ρ⁻², is nonnegative. -/
theorem defect_nonneg (ρ c : ι → ℝ) (τ : ℝ) (hρ : ∀ i, 0 < ρ i) (hτ : 0 ≤ τ)
    (hτ2 : τ ^ 2 * ∑ i, c i = ∑ i, c i * (ρ i)⁻¹ ^ 2) :
    0 ≤ τ ^ 5 * ((∑ i, c i) * (∑ i, c i * ρ i) -
          (1 / 2) * ∑ i, ∑ j, c i * c j * baseKernel (ρ i) (ρ j)) -
        τ ^ 4 * (∑ i, c i) ^ 2 -
        (1 / 2) * ∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * tipKernel (ρ i) (ρ j)) := by
  have ht : ∀ i, 0 < (ρ i)⁻¹ := fun i => inv_pos.mpr (hρ i)
  have m := master (fun i => (ρ i)⁻¹) c τ ht hτ
  beta_reduce at m
  have s1 : ∑ i, ∑ j, c i * c j * ρ j = (∑ i, c i) * (∑ i, c i * ρ i) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have s2 : ∑ i, ∑ j, c i * c j * ρ i = (∑ i, c i) * (∑ i, c i * ρ i) := by
    rw [mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e1 : ∑ i, ∑ j, c i * c j * baseKernel (ρ i) (ρ j)
      = ∑ i, ∑ j, c i * c j * ρ i + ∑ i, ∑ j, c i * c j * ρ j
        - (5 / 2) * ∑ i, ∑ j, c i * c j * (hom3 (ρ i)⁻¹ (ρ j)⁻¹ / hom4 (ρ i)⁻¹ (ρ j)⁻¹) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [baseKernel_eq (hρ i) (hρ j), ← hom3_inv (hρ i) (hρ j)]
    ring
  have e2 : ∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * tipKernel (ρ i) (ρ j))
      = (1 / 2) * (∑ i, c i * (ρ i)⁻¹ ^ 2) ^ 2
        - (5 / 2) * ∑ i, ∑ j, c i * c j
            * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 / hom4 (ρ i)⁻¹ (ρ j)⁻¹)) := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [tipKernel_eq (hρ i) (hρ j), ← square_inv (hρ i) (hρ j)]
    ring
  have e3 : ∑ i, ∑ j, c i * c j
        * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 / hom4 (ρ i)⁻¹ (ρ j)⁻¹))
      = ∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 4 * (ρ j)⁻¹ ^ 4 / hom4 (ρ i)⁻¹ (ρ j)⁻¹) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, s1, s2, e2, e3, ← hτ2]
  linarith [m]

private theorem clear_powers (l1 M SA1 SA2 s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hl1 : l1 = s ^ 2)
    (d : 0 ≤ (r / s) ^ 5 * (l1 * M - (1 / 2) * SA1) - (r / s) ^ 4 * l1 ^ 2 - (1 / 2) * SA2) :
    (1 / 2) * SA1 / s ^ 5 + (1 / 2) * SA2 / r ^ 5 ≤ M / s ^ 3 - 1 / r := by
  subst hl1
  have hs' := hs.ne'
  have hr' := hr.ne'
  rw [← sub_nonneg]
  have key : M / s ^ 3 - 1 / r - ((1 / 2) * SA1 / s ^ 5 + (1 / 2) * SA2 / r ^ 5)
      = ((r / s) ^ 5 * (s ^ 2 * M - (1 / 2) * SA1) - (r / s) ^ 4 * (s ^ 2) ^ 2 - (1 / 2) * SA2)
          / r ^ 5 := by
    field_simp
    ring
  rw [key]
  exact div_nonneg d (pow_pos hr 5).le

/-- The certificate of one source. For positive ratios ρ i and real weights c i of any sign
with l₁ = ∑ c > 0 and l₂ = ∑ c ρ⁻² > 0: half the form of the base kernel in c over √l₁⁵,
plus half the form of the tip kernel in the weights c ρ⁻² over √l₂⁵, is at most
(∑ c ρ) / √l₁³ - 1 / √l₂. -/
theorem source_certificate (ρ c : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (h1 : 0 < ∑ i, c i) (h2 : 0 < ∑ i, c i * (ρ i)⁻¹ ^ 2) :
    (1 / 2) * (∑ i, ∑ j, c i * c j * baseKernel (ρ i) (ρ j)) / Real.sqrt (∑ i, c i) ^ 5 +
        (1 / 2) *
          (∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * tipKernel (ρ i) (ρ j))) /
            Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) ^ 5 ≤
      (∑ i, c i * ρ i) / Real.sqrt (∑ i, c i) ^ 3 -
        1 / Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) := by
  have hs : 0 < Real.sqrt (∑ i, c i) := Real.sqrt_pos.mpr h1
  have hr : 0 < Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) := Real.sqrt_pos.mpr h2
  have hτ2 : (Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) / Real.sqrt (∑ i, c i)) ^ 2 * ∑ i, c i
      = ∑ i, c i * (ρ i)⁻¹ ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    exact div_mul_cancel₀ _ h1.ne'
  have d := defect_nonneg ρ c _ hρ (div_pos hr hs).le hτ2
  exact clear_powers _ _ _ _ _ _ hs hr (Real.sq_sqrt h1.le).symm d

/-- For positive ratios ρ i and weights W whose graph form ∑ W i j (d i - d j)² is
nonnegative for every d, the sum of W i j times the base kernel at ρ i, ρ j is
nonnegative. -/
theorem baseKernel_pairing (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, W i j * baseKernel (ρ i) (ρ j) := by
  have hp : ((4 : ℕ) : ℝ) / 5 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have g := divided_pairing hp (fun i => (ρ i)⁻¹ ^ 5) (fun _ => 1)
    (fun i => pow_pos (inv_pos.mpr (hρ i)) 5) W hQ
  beta_reduce at g
  have e : ∑ i, ∑ j, W i j * baseKernel (ρ i) (ρ j)
      = (5 / 4) * ∑ i, ∑ j,
          (W i j * (1 : ℝ) ^ 2 * divided (((4 : ℕ) : ℝ) / 5) ((ρ i)⁻¹ ^ 5) ((ρ i)⁻¹ ^ 5)
          + W i j * (1 : ℝ) ^ 2 * divided (((4 : ℕ) : ℝ) / 5) ((ρ j)⁻¹ ^ 5) ((ρ j)⁻¹ ^ 5)
          + -2 * W i j * 1 * 1 * divided (((4 : ℕ) : ℝ) / 5) ((ρ i)⁻¹ ^ 5) ((ρ j)⁻¹ ^ 5)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := inv_pos.mpr (hρ i)
    have hj := inv_pos.mpr (hρ j)
    have ei : ρ i * (ρ i)⁻¹ = 1 := mul_inv_cancel₀ (hρ i).ne'
    have ej : ρ j * (ρ j)⁻¹ = 1 := mul_inv_cancel₀ (hρ j).ne'
    have di : hom3 (ρ i)⁻¹ (ρ i)⁻¹ / hom4 (ρ i)⁻¹ (ρ i)⁻¹ = 4 / 5 * ρ i := by
      rw [div_eq_iff (hom4_pos hi hi).ne']
      unfold hom3 hom4
      linear_combination (-4 * (ρ i)⁻¹ ^ 3) * ei
    have dj : hom3 (ρ j)⁻¹ (ρ j)⁻¹ / hom4 (ρ j)⁻¹ (ρ j)⁻¹ = 4 / 5 * ρ j := by
      rw [div_eq_iff (hom4_pos hj hj).ne']
      unfold hom3 hom4
      linear_combination (-4 * (ρ j)⁻¹ ^ 3) * ej
    rw [divided_four hi hi, divided_four hj hj, divided_four hi hj, ← hom3_inv (hρ i) (hρ j),
      baseKernel_eq (hρ i) (hρ j)]
    linear_combination (-(5 / 4) * W i j) * di + (-(5 / 4) * W i j) * dj
  rw [e]
  exact mul_nonneg (by norm_num) g

/-- For positive ratios ρ i and weights W whose graph form ∑ W i j (d i - d j)² is
nonnegative for every d, the sum of W i j times the tip kernel at ρ i, ρ j is
nonnegative. -/
theorem tipKernel_pairing (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, W i j * tipKernel (ρ i) (ρ j) := by
  have hp : ((1 : ℕ) : ℝ) / 5 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have g := divided_pairing hp (fun i => ρ i ^ 5) (fun i => ρ i ^ 2)
    (fun i => pow_pos (hρ i) 5) W hQ
  beta_reduce at g
  have e : ∑ i, ∑ j, W i j * tipKernel (ρ i) (ρ j)
      = (5 / 4) * ∑ i, ∑ j,
          (W i j * (ρ i ^ 2) ^ 2 * divided (((1 : ℕ) : ℝ) / 5) (ρ i ^ 5) (ρ i ^ 5)
          + W i j * (ρ j ^ 2) ^ 2 * divided (((1 : ℕ) : ℝ) / 5) (ρ j ^ 5) (ρ j ^ 5)
          + -2 * W i j * ρ i ^ 2 * ρ j ^ 2 * divided (((1 : ℕ) : ℝ) / 5) (ρ i ^ 5) (ρ j ^ 5)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have di : (ρ i ^ 2) ^ 2 * (1 / hom4 (ρ i) (ρ i)) = 1 / 5 := by
      rw [mul_one_div, div_eq_iff (hom4_pos (hρ i) (hρ i)).ne']
      unfold hom4
      ring
    have dj : (ρ j ^ 2) ^ 2 * (1 / hom4 (ρ j) (ρ j)) = 1 / 5 := by
      rw [mul_one_div, div_eq_iff (hom4_pos (hρ j) (hρ j)).ne']
      unfold hom4
      ring
    rw [divided_one (hρ i) (hρ i), divided_one (hρ j) (hρ j), divided_one (hρ i) (hρ j),
      tipKernel_eq (hρ i) (hρ j)]
    linear_combination (-(5 / 4) * W i j) * di + (-(5 / 4) * W i j) * dj
  rw [e]
  exact mul_nonneg (by norm_num) g

end Max.Hypotheses.PolyMax.Offplane.Side
