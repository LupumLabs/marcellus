import Max.Hypotheses.Electrostatics.KernelJetsCertificateSound
import Max.Hypotheses.Electrostatics.StripCertificates.Degree12To44
import Max.Hypotheses.Electrostatics.StripCertificates.Degree46To56
import Max.Hypotheses.Electrostatics.StripCertificates.Degree58To64
import Max.Hypotheses.Electrostatics.StripCertificates.Degree66To70
import Max.Hypotheses.Electrostatics.StripCertificates.Degree72To76
import Max.Hypotheses.Electrostatics.StripCertificates.Degree78To82
import Max.Hypotheses.Electrostatics.StripCertificates.Degree84To86
import Max.Hypotheses.Electrostatics.StripCertificates.Degree88To90
import Max.Hypotheses.Electrostatics.StripCertificates.Degree92To94
import Max.Hypotheses.Electrostatics.StripCertificates.Degree96To98
import Max.Hypotheses.Electrostatics.StripCertificates.Degree100To102
import Max.Hypotheses.Electrostatics.StripCertificates.Degree104To106
import Max.Hypotheses.Electrostatics.StripCertificates.Degree108
import Max.Hypotheses.Electrostatics.StripCertificates.Degree110

/-! # Sharp two-layer strip threshold in unrestricted degrees -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false

namespace Certificate

private theorem covered (n : ℕ) (he : Even n) (lo : 12 ≤ n) (hi : n ≤ 110) :
    ∃ xs, check n xs = true := by
  obtain ⟨k, rfl⟩ := he
  have lower : 6 ≤ k := by omega
  have upper : k ≤ 55 := by omega
  interval_cases k
  · exact checked12
  · exact checked14
  · exact checked16
  · exact checked18
  · exact checked20
  · exact checked22
  · exact checked24
  · exact checked26
  · exact checked28
  · exact checked30
  · exact checked32
  · exact checked34
  · exact checked36
  · exact checked38
  · exact checked40
  · exact checked42
  · exact checked44
  · exact checked46
  · exact checked48
  · exact checked50
  · exact checked52
  · exact checked54
  · exact checked56
  · exact checked58
  · exact checked60
  · exact checked62
  · exact checked64
  · exact checked66
  · exact checked68
  · exact checked70
  · exact checked72
  · exact checked74
  · exact checked76
  · exact checked78
  · exact checked80
  · exact checked82
  · exact checked84
  · exact checked86
  · exact checked88
  · exact checked90
  · exact checked92
  · exact checked94
  · exact checked96
  · exact checked98
  · exact checked100
  · exact checked102
  · exact checked104
  · exact checked106
  · exact checked108
  · exact checked110

/-- Indices are one less than the physical degrees used by the checker. -/
theorem witnesses (j : ℕ) (he : Even (j+1)) (lo : 12 ≤ j+1) (hi : j+1 ≤ 110) :
    Nonempty (OuterWitness j) := by
  obtain ⟨xs, hc⟩ := covered _ he lo hi
  exact sound he hc

end Certificate

/-- Degrees four and six attain the entire range for any two positive
degrees. The strict outer margin excludes equality. -/
theorem unrestricted_threshold {s : ℝ} (hs : 0 ≤ s) :
    (∃ i j, i ≤ j ∧ StripPair i j s) ↔ s < threshold :=
  pair_iff_of_witnesses hs Certificate.witnesses

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
