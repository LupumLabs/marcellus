import Max.Arithmetic.DyadicCompetingSlope
import Max.Arithmetic.DyadicThreeSlope

/-!. The first competing slope cannot improve on nine.
The shared affine value is a separator, even when neither profile is affine. -/

namespace Max.Arithmetic.DyadicThreeSlope

open InterpolationJetRank DyadicThresholdCertificates DyadicExchange DyadicFrontier

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K V : ℕ} {U : ℤ}

/-- The full lower bound at 81 includes the cost of the free exponent. -/
theorem eighty_one_lower (hu : depth (U - 1) = 12) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) : Bound rows 81 U (profile K 12 3) := by
  rw [reorder rows hr]
  apply DyadicBlockSplit.compose_pow
  intro n hn _
  apply DyadicBoundary.lower hn hu
  have h := DyadicBlock.nine_upper (k := 0) hn (by decide : 4 ≤ 12) hu (by
    intro x z
    simp)
  exact Nat.sub_add_cancel (by simpa using h) |>.le

/-- At twelve the reduced sweep contains precisely the two slopes 9 and 81. -/
theorem shallowest_iff_of_le_twelve (hv : 3 ≤ V) (hl : V ≤ 12) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ Bound rows 9 (perturbation (V - 3)) k := by
  rcases hl.eq_or_lt with rfl | lt
  · rw [sweep_iff hv rows hr, show sweepSize 12 = 2 by decide]
    refine ⟨fun h => h 0, ?_⟩
    intro h d
    fin_cases d
    · exact h
    · have hu := generator_depth hv
      have le := nine_upper hv hu rows hr h
      intro x y z
      exact (pow_dvd_pow (2 : ℤ) le).trans (eighty_one_lower hu rows hr x y z)
  exact shallowest_iff_of_lt_twelve hv lt rows hr k

#print axioms shallowest_iff_of_le_twelve

end Max.Arithmetic.DyadicThreeSlope
