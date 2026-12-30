import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBalance

/-! # Angular tests with any positive radial order

An observation x uses the unit direction u of each source displacement
and the ratio t of the nearest distance to its length. A kernel vanishes
at least linearly as t tends to zero. Only its deviation from the values
at t = 1 needs a Lipschitz estimate. This allows finite truncations with
many radial orders and different angular polynomials. The coefficient
budget of the sum is additive, even when the terms have opposite signs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernel

open Electrostatics Conditioned SplitScale NormedSpace Finset

set_option autoImplicit false
noncomputable section

abbrev Kernel := ℝ → Space → ℝ

structure Control (F : Kernel) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  size : ∀ t, 0 ≤ t → t ≤ 1 → ∀ u, ‖u‖ = 1 → |F t u| ≤ C*t
  change : ∀ t, 0 ≤ t → t ≤ 1 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
    |F t u - F 1 v| ≤ C*(1-t+‖u-v‖)

theorem combine {ι : Type*} {C : ι → ℝ} {F : ι → Kernel} (s : Finset ι)
    (h : ∀ i ∈ s, Control (F i) (C i)) :
    Control (fun t u => ∑ i ∈ s, F i t u) (∑ i ∈ s, C i) := by
  refine ⟨sum_nonneg (fun i hi => (h i hi).nonneg),?_,?_⟩
  · intro t t0 t1 u one
    rw [sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).size t t0 t1 u one)
  intro t t0 t1 u v a b
  rw [← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).change t t0 t1 u v a b)

theorem deficit {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : ℕ) :
    1-t^d ≤ (d:ℝ)*(1-t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,
      mul_le_mul_of_nonneg_right (show t^d ≤ 1 from pow_le_one₀ t0 t1) (sub_nonneg.mpr t1)]

/-- A homogeneous angular weight of positive degree, scaled by t^d.
The two constants A and B may absorb any signed scalar coefficient. -/
theorem power {P : Space → ℝ} {A B : ℝ} {d : ℕ} (hd : 1 ≤ d) (a : 0 ≤ A) (b : 0 ≤ B)
    (size : ∀ u, ‖u‖ = 1 → |P u| ≤ A)
    (change : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |P u - P v| ≤ B*‖u-v‖) :
    Control (fun t u => t^d * P u) (max (d*A) B) := by
  have low : A ≤ d*A := le_mul_of_one_le_left a (by exact_mod_cast hd)
  have m := le_max_left ((d:ℝ)*A) B
  have n := le_max_right ((d:ℝ)*A) B
  refine ⟨b.trans n,?_,?_⟩
  · intro t t0 t1 u hu
    rw [abs_mul,abs_of_nonneg (pow_nonneg t0 d),mul_comm]
    exact mul_le_mul ((size _ hu).trans (low.trans m))
      (pow_le_of_le_one t0 t1 (by omega)) (pow_nonneg t0 d) (b.trans n)
  intro t t0 t1 u v hu hv
  rw [one_pow,one_mul,show t^d*P u - P v = -(1-t^d)*P u + (P u-P v) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr (show t^d ≤ 1 from pow_le_one₀ t0 t1)),mul_add]
  refine add_le_add ?_ ((change _ _ hu hv).trans
    (mul_le_mul_of_nonneg_right n (norm_nonneg _)))
  apply (mul_le_mul (deficit t0 t1 d) (size _ hu) (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr t1))).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right m (sub_nonneg.mpr t1)

variable {n : ℕ} [NeZero n]

def response (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (F : Kernel) :=
  ∑ i, q i / dist x (p i)^3 * F (gap p x / dist x (p i)) (normalize (x-p i))

/-- A single test may be chosen after the observation. Multiplying all
coefficients and C by the same positive factor preserves the condition. -/
def Detected (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (K : ℕ) : Prop :=
  ∃ (C : ℝ) (F : Kernel), 0 < C ∧ Control F C ∧
    C * slope p q x ≤ 2^K * |response p q x F|

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernel
