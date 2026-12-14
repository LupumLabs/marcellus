import Mhd.Certificates.FFT.Spectrum

/-! Kernel checks for sign, ordering, rounding and support. -/

namespace Mhd.Certificates.FFT.Tests

/-- The exact four-point sum uses successive powers of i at index one. -/
theorem signed_four :
    ((plan 1 2).evaluate #[3,-4,2,1]).values = #[(2,0),(1,-5),(8,0),(1,5)] := by
  decide +kernel

/-- The eighth roots require nontrivial interval endpoints in both quadrants. -/
theorem padded_eight :
    let s := (plan 1024 3).evaluate #[3,-4,2,1]
    s.values = #[(2048,0),(-548,-124),(1024,-5120),(6696,-4219),
      (8192,0),(6692,4220),(1024,5120),(-552,123)] ∧ s.error = 33 := by
  decide +kernel

theorem negative_floor :
    butterfly 4 (3,2) (0,0) (-3,2) = ((-4,0),(4,0)) := by decide +kernel

theorem unit_scale_reflection :
    twiddle 1 2 3 = ((-1,0),1) := by decide +kernel

end Mhd.Certificates.FFT.Tests
