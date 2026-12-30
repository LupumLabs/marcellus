import Max.Hypotheses.PolyMax.Realization.Unit.Certificate

/-! # Lower bounds for physical Coulomb fields

`positive_example` and `signed_example` give the geometry and sign counts.
`unit_concentrated` keeps all charge magnitudes equal to one and permits
arbitrarily small caps. Certificate existence does not bound precision.
-/

namespace Max.Hypotheses.PolyMax.Realization

set_option autoImplicit false

/-- A concrete count using the meridian rule instead of the square grid. -/
theorem positive_92 :
    ∃ C : Certificate 92 331, SphericalCertificate C ∧ ∀ i, 0 < C.charges i :=
  positive_certificate (D := 10) (by decide) (by decide)

/-- Both clusters together exceed the classical quadratic count. -/
theorem signed_108 :
    ∃ C : Certificate 108 11700, SphericalCertificate C ∧
      ((∃ i, 0 < C.charges i) ∧ ∃ i, C.charges i < 0) :=
  signed_certificate (D := 27) (by decide) (by decide)

/-- Sharing the two poles yields a sub-hundred-site example. -/
theorem signed_96 :
    ∃ C : Certificate 96 9200, SphericalCertificate C ∧
      ((∃ i, 0 < C.charges i) ∧ ∃ i, C.charges i < 0) :=
  tight_certificate (D := 25) (by decide) (by decide)

/-- The index forces 56 additional roots beyond the two selected
clusters. The cap may be arbitrarily small. -/
theorem unit_120 {b : ℝ} (hb : b < 1) :
    ∃ C : Certificate 120 14672, UnitCertificate C b := by
  have count : unitCount 29 = 14672 := by
    norm_num [unitCount, clusterSize, Electrostatics.HarmonicJet.δ, show Odd 29 by decide]
  rw [← count]
  exact unit_certificate (by decide) (by decide) (by decide) hb

end Max.Hypotheses.PolyMax.Realization
