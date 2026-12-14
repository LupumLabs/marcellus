import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Correlation
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Metric

/-! A conditional physical factor bound from independently verified native rows and a stream.
Applying it to a serialized packet requires a proof that the generated rows in compact Legendre
coordinates satisfy `ExactNativeRows`. The stream decoder must establish physical weak-kernel
membership and identify the signed pairing and energy of its eight-square rotation. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix
open RectangularSweep.RT0Weak (weakKernel)

noncomputable section

/-- Number of multiplier positions for five divergence blocks and fifteen face blocks. The
generator must identify its ordered rows with these positions when reconstructing a packet. -/
abbrev Row (k : ℕ) := Fin (5 * (k + 1) * (k + 4))

/-- The row kernel in compact Legendre coordinates must agree with physical weak-kernel
membership for every real coefficient vector. Reusing the padded monomial rows from `PhysicalRTk`
requires a verified change of basis, cell permutation and treatment of both hanging half-traces. -/
def ExactNativeRows {k : ℕ} (A : Matrix (Row k) (Slot k) ℚ) : Prop :=
  ∀ y, (A.map (Rat.castHom ℝ)) *ᵥ y = 0 ↔ evaluate k y ∈ weakKernel

/-- The physical field determined by a specified matrix and its rational row multipliers. -/
def physicalField {k : ℕ} (A : Matrix (Row k) (Slot k) ℚ) (l : Row k → ℚ) : PatchField :=
  evaluate k (fun j => ((rangeField slotMass A l j : ℚ) : ℝ))

private theorem cast_rangeField {k : ℕ} (A : Matrix (Row k) (Slot k) ℚ) (l : Row k → ℚ) :
    (fun j => ((rangeField slotMass A l j : ℚ) : ℝ)) =
      rangeField (fun j => (slotMass j : ℝ)) (A.map (Rat.castHom ℝ)) (fun i => (l i : ℝ)) := by
  funext j
  simp [rangeField, Matrix.mulVec, dotProduct, Matrix.map_apply]

/-- Given the native row-kernel identification, every rational multiplier vector yields a field
in the physical quotient, including rounded multipliers. -/
theorem physicalField_mem {k : ℕ} {A : Matrix (Row k) (Slot k) ℚ} (hrows : ExactNativeRows A)
    (l : Row k → ℚ) : physicalField A l ∈ nativeQuotient k := by
  refine ⟨LinearMap.mem_range_self _ _, ((nativeSpace k).mem_orthogonal' _).mpr ?_⟩
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  rw [physicalField, evaluate_inner, cast_rangeField]
  exact rangeField_mem _ (fun j => by exact_mod_cast (slotMass_pos j).ne')
    _ _ _ ((hrows y).mpr hy)

/-- For a matrix satisfying `ExactNativeRows`, a rational field belongs to the physical quotient
exactly when that matrix's weighted transpose reconstructs it from rational multipliers. -/
theorem physical_quotient_iff_exists_multiplier {k : ℕ} {A : Matrix (Row k) (Slot k) ℚ}
    (hrows : ExactNativeRows A) (x : Slot k → ℚ) :
    evaluate k (fun j => (x j : ℝ)) ∈ nativeQuotient k ↔
      ∃ l, rangeField slotMass A l = x := by
  refine ⟨fun hx => ?_, ?_⟩
  · apply (inQuotient_iff_exists_multiplier slotMass (fun j => (slotMass_pos j).ne') A x).mp
    intro y hy
    have hyReal : (A.map (Rat.castHom ℝ)) *ᵥ (fun j => (y j : ℝ)) = 0 := by
      funext j
      change (A.map (Rat.castHom ℝ) *ᵥ ((Rat.castHom ℝ) ∘ y)) j = 0
      rw [← RingHom.map_mulVec, hy]
      simp
    have hyNative : evaluate k (fun j => (y j : ℝ)) ∈ nativeSpace k :=
      ⟨LinearMap.mem_range_self _ _, (hrows _).mp hyReal⟩
    have hpair := ((nativeSpace k).mem_orthogonal' _).mp hx.2 _ hyNative
    rw [evaluate_inner] at hpair
    have hcast : ((massPair slotMass x y : ℚ) : ℝ) =
        massPair (fun j => (slotMass j : ℝ)) (fun j => (x j : ℝ)) (fun j => (y j : ℝ)) := by
      simp [massPair, dotProduct]
    exact_mod_cast hcast.trans hpair
  · rintro ⟨l, rfl⟩
    exact physicalField_mem hrows l

/-- Exact native energy recomputed from the reconstructed coordinates. -/
def nativeEnergy {k : ℕ} (A : Matrix (Row k) (Slot k) ℚ) (l : Row k → ℚ) : ℚ :=
  massPair slotMass (rangeField slotMass A l) (rangeField slotMass A l)

theorem physicalField_norm_sq {k : ℕ} (A : Matrix (Row k) (Slot k) ℚ)
    (l : Row k → ℚ) : ‖physicalField A l‖ ^ 2 = (nativeEnergy A l : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, physicalField, evaluate_inner]
  simp [nativeEnergy, massPair, dotProduct]

/-- Scalar inequality on three rational numbers. Their physical meaning is supplied separately
by the hypotheses of `factor_failure_of_exact_rows_and_stream`. -/
def StrictCorrelation (N G B : ℚ) : Prop := 0 < N ∧ 0 < G ∧ 341 * N * G < 441 * B ^ 2

instance (N G B : ℚ) : Decidable (StrictCorrelation N G B) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A shared positive denominator cancels from both signs and the homogeneous strict margin.
This is the exact integer decision on three signed numerators. -/
theorem strictCorrelation_common_denominator_iff (n g b d : ℤ) (hd : 0 < d) :
    StrictCorrelation ((n : ℚ) / d) ((g : ℚ) / d) ((b : ℚ) / d) ↔
      0 < n ∧ 0 < g ∧ 341 * n * g < 441 * b ^ 2 := by
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have hleft : 341 * ((n : ℚ) / d) * (g / d) = (341 * n * g : ℚ) / (d : ℚ) ^ 2 := by
    ring
  have hright : 441 * ((b : ℚ) / d) ^ 2 = (441 * b ^ 2 : ℚ) / (d : ℚ) ^ 2 := by
    ring
  rw [StrictCorrelation, div_pos_iff_of_pos_right hd', div_pos_iff_of_pos_right hd', hleft, hright,
    div_lt_div_iff_of_pos_right (sq_pos_of_pos hd')]
  norm_cast

/-- Given a matrix with the exact physical native kernel and a feasible stream with verified
energy and signed pairing, strict scalar correlation refutes the factor at the reconstructed
field. Its native energy is computed from the proved physical diagonal mass. -/
theorem factor_failure_of_exact_rows_and_stream {k : ℕ} {A : Matrix (Row k) (Slot k) ℚ}
    (hrows : ExactNativeRows A)
    (l : Row k → ℚ) {v : PatchField} (hv : v ∈ weakKernel) {G B : ℚ}
    (hG : ‖v‖ ^ 2 = (G : ℝ)) (hB : inner ℝ (physicalField A l) v = (B : ℝ))
    (hpass : StrictCorrelation (nativeEnergy A l) G B) :
    physicalField A l ∈ nativeQuotient k ∧ physicalField A l ≠ 0 ∧
      ‖weakKernelᗮ.starProjection (physicalField A l)‖ ^ 2 <
        100 / 441 * ‖physicalField A l‖ ^ 2 ∧
      (21 / 10 : ℝ) * minimumError weakKernel 0 (physicalField A l) <
        minimumError (nativeSpace k) 0 (physicalField A l) := by
  obtain ⟨hNpos, hGpos, hstrict⟩ := hpass
  have hu := physicalField_mem hrows l
  refine ⟨hu, ?_⟩
  simpa only [Submodule.orthogonal_orthogonal] using
    physical_factor_failure weakKernelᗮ (nativeSpace k) hu.2
      (weakKernel.le_orthogonal_orthogonal hv) (physicalField_norm_sq A l) hG hB
      (by exact_mod_cast hNpos) (by exact_mod_cast hGpos) (by exact_mod_cast hstrict)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
