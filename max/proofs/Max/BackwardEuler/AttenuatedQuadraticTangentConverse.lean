import Max.BackwardEuler.AttenuatedQuadraticTangentStochastic

/-! # Normalize a stochastic eigenrow into a sharp invariant polygon

Rotate and scale a maximal-modulus coordinate onto the physical reset covector.
The column weights of the same real stochastic matrix then witness every transformed
coordinate in the convex hull, and the hull remains inside the physical tangent disk.
-/

namespace Max.AttenuatedQuadraticTangent

noncomputable section
set_option autoImplicit false

open Max.NeutralQuadraticEnvelope
open AttenuatedRotationReset (rowAdvance)
open scoped Classical Matrix BigOperators

/-- A nonzero eigenrow of a real column-stochastic matrix gives an actual anchor
among its coordinates and the original column weights for the entire scaled cloud. -/
theorem normalized_cloud_of_eigenrow {ι : Type*} [Fintype ι] [Nonempty ι] {ρ : ℝ}
    (Q : Matrix ι ι ℝ) (z : ι → ℂ) (hz : z ≠ 0)
    (hmix : z ᵥ* Q.map Complex.ofRealHom = ((ρ : ℂ) * star (generator : ℂ)) • z) :
    ∃ s : ι → ℂ, (∃ a, s a = 1 / 4) ∧ (∀ i, ‖s i‖ ≤ 1 / 4) ∧
      ∀ j, rowAdvance ρ (s j) = ∑ i, Q i j • s i := by
  obtain ⟨a, _, maxA⟩ := Finset.univ.exists_max_image (fun i => ‖z i‖) Finset.univ_nonempty
  have nz : z a ≠ 0 := by
    intro z0
    apply hz
    funext i
    have h := maxA i (Finset.mem_univ i)
    simpa [z0] using h
  let scale := (1 / 4 : ℂ) / z a
  let s (i : ι) := scale * z i
  have anchor : s a = 1 / 4 := div_mul_cancel₀ _ nz
  refine ⟨s, ⟨a, anchor⟩, ?_, ?_⟩
  · intro i
    calc
      ‖s i‖ = ‖scale‖ * ‖z i‖ := norm_mul _ _
      _ ≤ ‖scale‖ * ‖z a‖ := mul_le_mul_of_nonneg_left (maxA _ (Finset.mem_univ _)) (norm_nonneg _)
      _ = 1 / 4 := by rw [← norm_mul, ← show s a = scale * z a from rfl, anchor]; norm_num
  · intro j
    have col := congrFun hmix j
    change ∑ i, z i * (Q i j : ℂ) = (ρ : ℂ) * star (generator : ℂ) * z j at col
    calc
      rowAdvance ρ (s j) = scale * ((ρ : ℂ) * star (generator : ℂ) * z j) := by
        unfold rowAdvance s
        ring
      _ = scale * ∑ i, z i * (Q i j : ℂ) := by rw [col]
      _ = ∑ i, Q i j • s i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change scale * (z i * (Q i j : ℂ)) = (Q i j : ℂ) * (scale * z i)
        ring

/-- The stochastic eigenvalue condition alone produces a finite anchored cloud
of the same cardinality, with a forward-invariant convex hull and radius one quarter. -/
theorem anchored_cloud_of_stochastic_eigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] {ρ : ℝ}
    (Q : Matrix ι ι ℝ) (hQ : Q ∈ Matrix.colStochastic ℝ ι)
    (eigen : Module.End.HasEigenvalue (Q.map Complex.ofRealHom).vecMulLinear
      ((ρ : ℂ) * star (generator : ℂ))) :
    ∃ s : ι → ℂ, (∃ a, s a = 1 / 4) ∧ (∀ i, ‖s i‖ ≤ 1 / 4) ∧
      Set.MapsTo (rowAdvance ρ) (convexHull ℝ (Set.range s)) (convexHull ℝ (Set.range s)) := by
  obtain ⟨z, hz⟩ := eigen.exists_hasEigenvector
  obtain ⟨s, anchor, disk, mix⟩ :=
    normalized_cloud_of_eigenrow Q z hz.2 hz.apply_eq_smul
  refine ⟨s, anchor, disk, ?_⟩
  let D := convexHull ℝ (Set.range s)
  let T : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ ((ρ : ℂ) * star (generator : ℂ))).restrictScalars ℝ
  have incl : Set.range s ⊆ T ⁻¹' D := by
    rintro _ ⟨j, rfl⟩
    change rowAdvance ρ (s j) ∈ D
    rw [mix]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ => Matrix.nonneg_of_mem_colStochastic hQ (i := i) (j := j))
      (Matrix.sum_col_of_mem_colStochastic hQ j) (fun i _ => subset_convexHull _ _ ⟨i, rfl⟩)
  exact convexHull_min incl ((convex_convexHull ℝ _).linear_preimage T)

end
end Max.AttenuatedQuadraticTangent

/-- info: 'Max.AttenuatedQuadraticTangent.normalized_cloud_of_eigenrow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.normalized_cloud_of_eigenrow

/-- info: 'Max.AttenuatedQuadraticTangent.anchored_cloud_of_stochastic_eigenvalue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.anchored_cloud_of_stochastic_eigenvalue
