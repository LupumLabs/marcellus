import Max.Hypotheses.Electrostatics.KernelGreatCircle

/-! # An antipodally paired outer zero set forces affine inner span -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset Real MeasureTheory SphereEnergy

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r : ℝ} {p : V → ℝ} {D j : ℕ}

namespace TwoRadius

variable (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
  (budget : 2*(j+1) ≤ D) (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
  (outer : ∀ z ∈ Band.support x w, p z.val = 0)
  (opposite : ∀ z ∈ Band.support x w, p (-z.val) = 0)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hp active in
private theorem reflected_factor :
    ∃ q ∈ space V j, (∀ z, ‖z‖ = 1 → q z = p (-z)) ∧ ¬ ∀ z, ‖z‖ = 1 → q z = 0 := by
  obtain ⟨q,hq,eq⟩ := (turn (LinearIsometryEquiv.neg ℝ) (restrict hp)).property
  have antipode (z : V) (hz : ‖z‖ = 1) : q z = p (-z) := congrFun eq ⟨z,hz⟩
  refine ⟨q,hq,antipode,fun h => active fun z hz => ?_⟩
  simpa using (antipode (-z) (by simp [hz])).symm.trans (h _ (by simp [hz]))

include mom dim budget hp active outer opposite

private theorem paired {a : V → ℝ} {c : ℝ} (ha : HarmonicLayer 1 a)
    (inner : ∀ z ∈ Band.support y v, a z.val = c) : ∀ z, ‖z‖ = 1 → a z = 0 := by
  by_contra normal
  obtain ⟨q,hq,antipode,ne⟩ := reflected_factor hp active
  have h₁ := mom.latitude_bias dim budget hp active outer ha normal inner
  have h₂ := mom.latitude_bias dim budget hq ne (fun z hz =>
    (antipode _ z.property).trans (opposite z hz)) ha normal inner
  have flip : Plane.avg (fun z => a z * p z ^ 2) = -Plane.avg (fun z => a z * q z ^ 2) := by
    have h := area_invariant (LinearIsometryEquiv.neg ℝ) (fun z => a z * p z ^ 2)
      ((continuous_of_mem ha.mem).mul ((continuous_of_mem hp).pow 2))
    have neg (z : Metric.sphere (0 : V) 1) :
        a (LinearIsometryEquiv.neg ℝ z.val) * p (LinearIsometryEquiv.neg ℝ z.val) ^ 2 =
          -(a z.val * q z.val ^ 2) := by
      change a (-z.val) * p (-z.val) ^ 2 = _
      rw [ha.antipode _ (by simp), antipode _ (by simp)]
      ring
    simp only [neg, average_eq, integral_neg, smul_neg] at h
    simpa only [Plane.avg, average_eq] using h
  rw [flip, mul_neg] at h₁
  exact h₁.not_ge (neg_nonpos.mpr h₂.le)

/-- Only the zeros of p need to be paired. The weights may be asymmetric. -/
theorem affine_inner : Unisolvent (fun i : Band.support y v => i.val.val) 1 := by
  intro f hf zero
  obtain ⟨l,hl,h⟩ := split_layer dim (m := 0) hf
  rw [space, pow_zero] at hl
  obtain ⟨d,rfl⟩ := Submodule.mem_one.mp hl
  have vanish := mom.paired dim budget hp active outer opposite (c := -d) (a := f - _)
    h (fun z hz => by
      have hz' : f z.val = 0 := zero ⟨z,hz⟩
      simp [hz'])
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (mom.three_inner dim budget hp active outer))
  intro u hu
  have eq : f z.val = 0 := zero ⟨z,hz⟩
  have same := vanish z.val z.property
  simp only [Pi.sub_apply, eq] at same
  exact (sub_eq_zero.mp (vanish u hu)).trans (sub_eq_zero.mp same).symm

theorem four_inner : 4 ≤ (Band.support y v).card := by
  have h := mom.affine_inner dim budget hp active outer opposite
  simpa using h.card_bound (fun i => i.val.property) dim

omit budget opposite in
/-- Pair the zeros by multiplying by the reflected polynomial. -/
theorem affine_inner_of_double_degree (room : 2*(2*j+1) ≤ D) :
    Unisolvent (fun i : Band.support y v => i.val.val) 1 := by
  obtain ⟨q,hq,antipode,ne⟩ := reflected_factor hp active
  refine mom.affine_inner dim (by omega) (mul_mem hp hq) ?_ ?_ ?_
  · exact fun h => ne ((product_zero dim hp hq h).resolve_left active)
  · intro z hz
    simp [outer z hz]
  · intro z hz
    rw [Pi.mul_apply, antipode _ (by simp [z.property]), neg_neg, outer z hz, mul_zero]

end TwoRadius
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
