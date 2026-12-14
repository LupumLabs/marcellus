import Navier.Stokes3Analytic.Observation.AbsolutePatchExpansion
import Navier.Stokes3Analytic.Reality

/-! Signed endpoint intervals for the physical reference and its Euclidean comparison radius.
Each interval belongs to a single shared character lane and scale power. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure

open AbsolutePatchExpansion
open scoped BigOperators

noncomputable section

/-- Lower endpoint of a real scalar interval times an exact signed group coefficient. -/
def signedLower (a lo hi : ℝ) : ℝ := if 0 ≤ a then a * lo else a * hi

/-- Upper endpoint of a real scalar interval times an exact signed group coefficient. -/
def signedUpper (a lo hi : ℝ) : ℝ := if 0 ≤ a then a * hi else a * lo

theorem signed_endpoints {lo hi x : ℝ} (a : ℝ) (hx : lo ≤ x ∧ x ≤ hi) :
    signedLower a lo hi ≤ a * x ∧ a * x ≤ signedUpper a lo hi := by
  by_cases h : 0 ≤ a
  · exact ⟨by simpa [signedLower, h] using mul_le_mul_of_nonneg_left hx.1 h,
      by simpa [signedUpper, h] using mul_le_mul_of_nonneg_left hx.2 h⟩
  · have hn := (lt_of_not_ge h).le
    exact ⟨by simpa [signedLower, h] using mul_le_mul_of_nonpos_left hx.2 hn,
      by simpa [signedUpper, h] using mul_le_mul_of_nonpos_left hx.1 hn⟩

def lower (R : Reference) (G : Geometry) (lo hi : Key → ℝ) (j : Fin 3) : ℝ :=
  ∑ k ∈ groupKeys R G, signedLower (groupCoefficient R G j k) (lo k) (hi k)

def upper (R : Reference) (G : Geometry) (lo hi : Key → ℝ) (j : Fin 3) : ℝ :=
  ∑ k ∈ groupKeys R G, signedUpper (groupCoefficient R G j k) (lo k) (hi k)

/-- Sound outward bounds for the scalar at each derived key enclose every real component
of the reference traction. This includes complete intervals wider than a requested width. -/
theorem component_enclosed (R : Reference) (G : Geometry) (lo hi : Key → ℝ)
    (enclosed : ∀ k ∈ groupKeys R G, lo k ≤ value k ∧ value k ≤ hi k) (j : Fin 3) :
    lower R G lo hi j ≤ (R.traction G j).re ∧ (R.traction G j).re ≤ upper R G lo hi j := by
  rw [traction_eq_grouped]
  exact ⟨Finset.sum_le_sum fun k hk => (signed_endpoints (groupCoefficient R G j k) (enclosed k hk)).1,
    Finset.sum_le_sum fun k hk => (signed_endpoints (groupCoefficient R G j k) (enclosed k hk)).2⟩

/-- For finite data the reference Fourier traction is the patch integral of the stress
formed with the actual spatial derivative of the reconstructed velocity. -/
theorem physical_eq_traction (R : Reference) (G : Geometry) :
    Physical.physicalTrue R.nu R.L (G.patch R.L) R.velocity
      (Pressure.pressure R.L R.velocity R.velocity + R.f) = R.traction G := by
  apply Physical.traction_eq_physicalTrue
  · exact summable_of_ne_finset_zero (s := R.S) fun m hm => by simp [R.velocity_supported m hm]
  · exact summable_of_ne_finset_zero (s := R.S) fun m hm => by simp [R.velocity_supported m hm]
  · apply summable_of_ne_finset_zero (s := AbsolutePatchPressure.pressureCarrier R.S ∪ R.T.image R.prescribedMode)
    intro m hm
    have hp := AbsolutePatchPressure.pressure_eq_zero_outside R.velocity_supported R.L
      (fun h => hm (Finset.mem_union_left _ h))
    have hf := R.prescribed_supported m (fun h => hm (Finset.mem_union_right _ h))
    simp only [Pi.add_apply, hp, hf, add_zero, norm_zero, mul_zero]

/-- The scalar fold's endpoints enclose the physical patch integral in every coordinate. -/
theorem physical_component_enclosed (R : Reference) (G : Geometry) (lo hi : Key → ℝ)
    (enclosed : ∀ k ∈ groupKeys R G, lo k ≤ value k ∧ value k ≤ hi k) (j : Fin 3) :
    let v := Physical.physicalTrue R.nu R.L (G.patch R.L) R.velocity
      (Pressure.pressure R.L R.velocity R.velocity + R.f)
    lower R G lo hi j ≤ (v j).re ∧ (v j).re ≤ upper R G lo hi j := by
  simpa only [physical_eq_traction] using component_enclosed R G lo hi enclosed j

/-- A fiber whose exact coefficients cancel contributes the singleton interval zero for
every choice of primitive endpoints. -/
theorem cancelled_group (R : Reference) (G : Geometry) (j : Fin 3) (k : Key)
    (cancelled : groupCoefficient R G j k = 0) (lo hi : ℝ) :
    signedLower (groupCoefficient R G j k) lo hi = 0 ∧
      signedUpper (groupCoefficient R G j k) lo hi = 0 := by
  simp [cancelled, signedLower, signedUpper]

/-- A replay may omit any raw terms whose signed component coefficient is exactly zero. -/
theorem traction_eq_of_nonzero_covered (R : Reference) (G : Geometry) (j : Fin 3)
    (retained : Finset Term) (from_expansion : retained ⊆ terms R G)
    (covered : ∀ t ∈ terms R G, coefficient R G j t ≠ 0 → t ∈ retained) :
    (R.traction G j).re = ∑ t ∈ retained, coefficient R G j t * value (key R G t) := by
  rw [traction_eq_terms]
  symm
  refine Finset.sum_subset from_expansion fun t ht missing => ?_
  have h : coefficient R G j t = 0 := by by_contra h; exact missing (covered t ht h)
  rw [h, zero_mul]

/-- Physical real traction in the Euclidean norm used by the target-reference estimate. -/
def referenceVector (R : Reference) (G : Geometry) : EuclideanSpace ℝ (Fin 3) :=
  Reality.re (R.traction G)

def midpoint (lo hi : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => (lo j + hi j) / 2

def radiusSquared (lo hi : Fin 3 → ℝ) : ℝ := ∑ j, ((hi j - lo j) / 2) ^ 2

/-- The exact sum of the squared component half-widths bounds the squared Euclidean
distance from the box midpoint. -/
theorem reference_distance_sq_le (R : Reference) (G : Geometry) (lo hi : Fin 3 → ℝ)
    (box : ∀ j, lo j ≤ (R.traction G j).re ∧ (R.traction G j).re ≤ hi j) :
    ‖referenceVector R G - midpoint lo hi‖ ^ 2 ≤ radiusSquared lo hi := by
  rw [EuclideanSpace.real_norm_sq_eq, radiusSquared]
  refine Finset.sum_le_sum fun j _ => ?_
  change ((R.traction G j).re - (lo j + hi j) / 2) ^ 2 ≤ ((hi j - lo j) / 2) ^ 2
  nlinarith [mul_nonneg (sub_nonneg.mpr (box j).1) (sub_nonneg.mpr (box j).2)]

/-- The nonlinear target-reference radius is added once to the finite patch box radius. -/
theorem target_distance_le (R : Reference) (G : Geometry) (lo hi : Fin 3 → ℝ)
    (box : ∀ j, lo j ≤ (R.traction G j).re ∧ (R.traction G j).re ≤ hi j)
    (target : EuclideanSpace ℝ (Fin 3)) (B : ℝ) (bridge : ‖target - referenceVector R G‖ ≤ B) :
    ‖target - midpoint lo hi‖ ≤ B + Real.sqrt (radiusSquared lo hi) := by
  calc
    ‖target - midpoint lo hi‖ ≤ ‖target - referenceVector R G‖ +
        ‖referenceVector R G - midpoint lo hi‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add bridge (Real.le_sqrt_of_sq_le (reference_distance_sq_le R G lo hi box))

/-- Projecting an existing complex Euclidean traction error to the physical real
coordinates preserves its upper bound. -/
theorem re_distance_le (x y : EuclideanSpace ℂ (Fin 3)) :
    ‖Reality.re x - Reality.re y‖ ≤ ‖x - y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  change ((x j).re - (y j).re) ^ 2 ≤ ‖x j - y j‖ ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg ((x j).im - (y j).im)]

/-- Use the Fourier/physical bridge in its existing complex norm and charge that
difference radius exactly once. -/
theorem target_distance_le_of_complex_bridge (R : Reference) (G : Geometry) (lo hi : Fin 3 → ℝ)
    (box : ∀ j, lo j ≤ (R.traction G j).re ∧ (R.traction G j).re ≤ hi j)
    (target : EuclideanSpace ℂ (Fin 3)) (B : ℝ) (bridge : ‖target - R.traction G‖ ≤ B) :
    ‖Reality.re target - midpoint lo hi‖ ≤ B + Real.sqrt (radiusSquared lo hi) :=
  target_distance_le R G lo hi box (Reality.re target) B ((re_distance_le _ _).trans bridge)

end

end Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.physical_component_enclosed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.physical_component_enclosed

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.cancelled_group'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.cancelled_group

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.traction_eq_of_nonzero_covered'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.traction_eq_of_nonzero_covered

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.target_distance_le_of_complex_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure.target_distance_le_of_complex_bridge
