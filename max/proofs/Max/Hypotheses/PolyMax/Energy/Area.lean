import Max.Hypotheses.PolyMax.Energy.Area.Cauchy

/-! # Counting equilibria by signed area in level space

The main theorems are `Energy.area` for arbitrary integrable real tests
and `Energy.area_angles` for the bounded coordinates arctan ∘ level.
Both Jacobians are absolutely integrable with the indicated weights.
The absolute integral instead counts every regular fiber branch.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory Area

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {w : Space → ℝ}

theorem integrable_signedFiber (p : Fin n → Space) (q : Fin n → ℝ) (hw : Integrable w) :
    Integrable fun a => signedFiber p q a * w a := by
  obtain ⟨C⟩ := charts_nonempty p q
  have hm : AEMeasurable (fun a => ∑' i, C.term w i a) volume :=
    AEMeasurable.tsum (fun i => (C.integrable_term hw i).aemeasurable)
  have eq : (fun a => ∑' i, C.term w i a) =ᵐ[volume] fun a => signedFiber p q a * w a := by
    filter_upwards [ae_regular p q] with a ha using C.tsum_term w ha (regular_fiber_bound ha).1
  refine (integrable_multiplicity p q hw).mono (hm.congr eq).aestronglyMeasurable ?_
  filter_upwards [ae_regular p q, eq] with a ha h
  have fin := (regular_fiber_bound ha).1
  rw [← h, ← C.tsum_norm_term w ha fin, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  exact norm_tsum_le_tsum_norm (C.summable_norm_term w ha fin)

/-- In arctangent coordinates, unsigned area integrates the full
multiplicity against the product of three unnormalized Cauchy densities. -/
theorem area_angles_unsigned (p : Fin n → Space) (q : Fin n → ℝ) :
    ∫ x in {x | domain p q x}, |(fderiv ℝ (angles p q) x).det| =
      ∫ a, ((fiber p q a).ncard : ℝ) * cauchyWeight a := by
  have hn (a : Space) : ‖cauchyWeight a‖ = cauchyWeight a :=
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
  have h := area_unsigned p q integrable_cauchyWeight
  simp_rw [hn] at h
  refine Eq.trans ?_ h
  refine setIntegral_congr_fun (domain_open p q).measurableSet fun x hx => ?_
  rw [det_angles hx, Real.norm_eq_abs]

/-- Any test of positive total mass detects the same excess count.
No pointwise nonnegativity of the test is required. -/
theorem area_le_iff (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (hw : Integrable w) (mass : 0 < ∫ a, w a) (B : ℝ) :
    (∫ x in {x | domain p q x}, w (level p q x) * (fderiv ℝ (level p q) x).det) ≤
      B * (∫ a, w a) ↔ ({x | Equilibrium p q x}.ncard : ℝ) ≤ n + B := by
  rw [area hp hq far reg hw, mul_le_mul_iff_left₀ mass, sub_le_iff_le_add', add_comm]

end
end Max.Hypotheses.PolyMax.Energy
