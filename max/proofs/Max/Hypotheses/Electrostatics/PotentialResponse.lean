import Max.Hypotheses.Electrostatics.MomentResponse
import Max.Hypotheses.Electrostatics.Kelvin
import Max.Hypotheses.Electrostatics.SphereSampling

/-! # Where the potential adds an independent constraint -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false

open Module Kelvin

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {n : ℕ} {x : V}

/-- On the unit sphere the radial field already determines the potential. -/
theorem potential_eq (unit : ∀ i, ‖p i‖ = 1) (away : ∀ i, x ≠ p i) (h : ι → ℝ) :
    potential p h x = (1 - ‖x‖ ^ 2) * (∑ i, weight p h x i) + 2 * inner ℝ x (field p h x) := by
  rw [potential, field, inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := dist_ne_zero.mpr (away i)
  have eq : dist x (p i) ^ 2 = 1 - ‖x‖ ^ 2 + 2 * inner ℝ x (x - p i) := by
    rw [dist_eq_norm, norm_sub_sq_real, unit, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  rw [real_inner_smul_right, weight]
  field_simp
  linear_combination h i * eq

/-- Exact image, including the rank loss at non-site points of the support sphere. -/
theorem Unisolvent.potential_field_iff (grid : Unisolvent p (2 * n + 3))
    (unit : ∀ i, ‖p i‖ = 1) (dim : 1 < finrank ℝ V)
    (hx : x ≠ 0) (away : ∀ i, x ≠ p i) (u : ℝ) (v : V) :
    (∃ h ∈ variations p n, potential p h x = u ∧ field p h x = v) ↔
      (‖x‖ = 1 → u = 2 * inner ℝ x v) := by
  constructor
  · rintro ⟨h, _, rfl, rfl⟩ on
    simp [potential_eq unit away, on]
  intro compat
  let s := (u - 2 * inner ℝ x v) / (1 - ‖x‖ ^ 2)
  obtain ⟨h, eq⟩ := grid.response_surjective unit dim hx away (s, v)
  have sum : ∑ i, weight p h x i = s := congrArg Prod.fst eq
  have hv : field p h x = v := congrArg Prod.snd eq
  refine ⟨h, h.property, ?_, hv⟩
  rw [potential_eq unit away, sum, hv]
  by_cases on : ‖x‖ = 1
  · simp [on, compat on]
  have ne : 1 - ‖x‖ ^ 2 ≠ 0 := by
    intro e
    exact on (by nlinarith [norm_nonneg x])
  rw [show (1 - ‖x‖ ^ 2) * s = u - 2 * inner ℝ x v from mul_div_cancel₀ _ ne, sub_add_cancel]

/-- Determination only through the preserved degree is insufficient.
An interpolating grid leaves no free direction at all. -/
theorem variations_eq_bot (interpolate : ∀ y : ι → ℝ, ∃ f ∈ space V n, ∀ i, f (p i) = y i) :
    variations p n = ⊥ := by
  refine le_bot_iff.mp fun h hh => ?_
  have eq := (sampled_iff p n h).mp (interpolate h) h hh
  have zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (h i))).mp eq
  change h = 0
  exact funext fun i => mul_self_eq_zero.mp (zero i (Finset.mem_univ i))

theorem Unisolvent.no_slack [FiniteDimensional ℝ V] (grid : Unisolvent p n)
    (unit : ∀ i, ‖p i‖ = 1) (dim : finrank ℝ V = 3) (card : Fintype.card ι = (n + 1) ^ 2) :
    variations p n = ⊥ :=
  variations_eq_bot (grid.interpolate unit dim card)

end Max.Hypotheses.Electrostatics.SpherePolynomial
