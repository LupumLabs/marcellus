import Mhd.Kyp.Hall.Locality.SampledFFT

/-! Kernel replay of small paired certificates and rejection cases. -/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled

theorem degree_eight_of_fft : scalarDegree 8 = 3 :=
  (degree_fraction_of_fft (n := 4) (d := 3) (u := 1024)
    (p := #[1,2,2,2]) (q := #[1,1]) (by decide +kernel)).1

namespace FFTTests

/-- Both four-point outputs have error four. For the constant dual,
the reflected mass is 3·(4+4), exactly six times normalization. -/
theorem inclusive_dual : checkFFT 2 2 4 #[2,4,2] #[1] = true := by decide +kernel

theorem strict_primal : checkFFT 2 2 6 #[1,2,1] #[1] = false := by decide +kernel

theorem insufficient_precision :
    checkFFT 4 3 128 #[1,2,2,2] #[1,1] = false := by decide +kernel

theorem excessive_dual_mass :
    checkFFT 4 3 1024 #[1,2,2,2] #[1,0] = false := by decide +kernel

theorem invalid_support :
    checkFFT 4 3 1024 #[1,2,2,2,0] #[1,1] = false ∧
    checkFFT 4 3 1024 #[1,2,2,2] #[1] = false := by decide +kernel

theorem invalid_grid :
    checkFFT 3 2 1024 #[1,2,1] #[1,1] = false := by decide +kernel

theorem invalid_normalization :
    checkFFT 2 2 (-4) #[-2,-4,-2] #[-1] = false ∧
    checkFFT 2 2 1024 #[1,2,1] #[0] = false := by decide +kernel

end FFTTests
end Mhd.Kyp.Hall.Model.Cycle.Sampled
