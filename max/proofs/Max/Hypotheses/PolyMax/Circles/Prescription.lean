import Max.Hypotheses.PolyMax.Circles.Field
import Max.Hypotheses.PolyMax.Circles.Interpolation

/-! # Prescribing the exact equilibrium locus in the testing plane -/

namespace Max.Hypotheses.PolyMax.Circles

open Electrostatics Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {u : ι → ℝ} {s : Finset ℝ} {k : ℝ → ℕ}

/-- With fixed nodes, realize all prescribed scalar orders simultaneously.
Each testing-plane equilibrium is exceptional. -/
theorem prescribe_test (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (hs : ∀ t ∈ s, t ∈ Set.Icc (-1 : ℝ) 1)
    (hk : ∀ t ∈ s, 0 < k t) (size : (∑ t ∈ s, k t) + 1 = Fintype.card ι) :
    ∃ c : ι → ℝ, (∀ j, charge c j ≠ 0) ∧ Alternating u c ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, analyticOrderAt (test u c) t = ↑(if t ∈ s then k t else 0)) ∧
      ∀ x : Space, x 1 = 0 →
        (Equilibrium (site u) (charge c) x ↔ parameter x ∈ s) ∧
        (Exceptional (site u) (charge c) x ↔ parameter x ∈ s) := by
  obtain ⟨d, nz, alt, ord⟩ := prescribe_orders hu inj (by norm_num : (0 : ℝ) < 3/2) hs size
  let c i := d i / height (u i)
  have pos (i) := height_pos (hu i)
  have e : coeff u c = d := funext fun i => div_mul_cancel₀ _ (pos i).ne'
  have orders (t) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      analyticOrderAt (test u c) t = ↑(if t ∈ s then k t else 0) := by
    rw [test, e, ord t ht]
  refine ⟨c, charge_ne_zero (fun i => div_ne_zero (nz i) (pos i).ne'), ?_, orders, ?_⟩
  · intro i j lt gap
    unfold c
    rw [div_mul_div_comm]
    exact div_neg_of_neg_of_pos (alt i j lt gap) (mul_pos (pos i) (pos j))
  intro x hx
  rw [equilibrium_iff hu hx, Circles.exceptional_iff hu hx, and_self]
  have an : AnalyticAt ℝ (test u c) (parameter x) :=
    analytic_profile hu _ _ (parameter_mem x)
  have iff_zero : analyticOrderAt (test u c) (parameter x) ≠ 0 ↔ test u c (parameter x) = 0 :=
    analyticOrderAt_ne_zero.trans (and_iff_right an)
  rw [← iff_zero, orders _ (parameter_mem x)]
  by_cases h : parameter x ∈ s
  · simp [h, (hk _ h).ne']
  · simp [h]

/-- Any distinct parameters, with zero denoting a straight line, give the
entire equilibrium locus on the plane. Parameters ±1 give singleton fibers.
The charge magnitudes are chosen after the nodes and parameters are fixed. -/
theorem prescribe {m : ℕ} {u : Fin (m+1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (inj : Function.Injective u)
    (hs : ∀ t ∈ s, t ∈ Set.Icc (-1 : ℝ) 1) (size : s.card = m) :
    Fintype.card (Fin (m+1) × Bool) = 2*m + 2 ∧ Function.Injective (site u) ∧
    (∀ j, ‖site u j‖ = 1 ∧ site u j 2 = 0) ∧
    ∃ c : Fin (m+1) → ℝ, (∀ j, charge c j ≠ 0) ∧ Alternating u c ∧
      {x : Space | x 1 = 0 ∧ Equilibrium (site u) (charge c) x} = ⋃ t ∈ s, fiber t ∧
      {x : Space | x 1 = 0 ∧ Exceptional (site u) (charge c) x} = ⋃ t ∈ s, fiber t := by
  obtain ⟨c, nz, alt, _, locus⟩ := prescribe_test hu inj hs (k := fun _ => 1)
    (fun _ _ => Nat.one_pos) (by simp [size])
  refine ⟨by simp; omega, site_injective hu inj, site_circle hu, c, nz, alt, ?_, ?_⟩
  · ext x
    by_cases hx : x 1 = 0
    · simp [fiber, hx, (locus x hx).1]
    · simp [fiber, hx]
  · ext x
    by_cases hx : x 1 = 0
    · simp [fiber, hx, (locus x hx).2]
    · simp [fiber, hx]

end
end Max.Hypotheses.PolyMax.Circles
