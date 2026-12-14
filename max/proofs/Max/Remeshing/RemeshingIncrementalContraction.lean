import Max.Remeshing.RemeshingWriteHalo

/-! Difference contraction and coarse reproduction force the mass adjoint. -/

namespace Max.RemeshingIncrementalContraction

open LinearMap (BilinForm IsAdjointPair)
open RemeshingWriteHalo (NestedMass)

set_option autoImplicit false

variable {K C E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]
  {Mc : BilinForm K C} {Mf : BilinForm K E} {I : C →ₗ[K] E} {P : E →ₗ[K] C}

/-- Any departure from the projection amplifies the difference from a suitable injected field. -/
theorem exists_amplified_difference (mass : NestedMass Mc Mf I) (adjoint : IsAdjointPair Mc Mf I P)
    {x : E} {y : C} (different : y ≠ P x) :
    ∃ c, Mf (x - I c) (x - I c) < Mc (y - c) (y - c) := by
  let w := y - P x
  let z := x - I (P x)
  let energy := Mc w w
  let residual := Mf z z
  have energy_pos : 0 < energy := mass.coarseMetric.pos w (sub_ne_zero.mpr different)
  have residual_nonneg : 0 ≤ residual := by
    by_cases zero : z = 0
    · simp [residual, zero]
    · exact (mass.fineMetric.pos z zero).le
  let t := residual / energy
  let c := P x - t • w
  have recombine : P (I c) = c := LinearMap.congr_fun (mass.leftInverse adjoint) c
  have coarse : P x - c = t • w := by simp [c, sub_sub_cancel]
  have output : y - c = (1 + t) • w := by
    rw [add_smul, one_smul]
    dsimp only [c, w]
    abel
  have detail : x - I c - I (P (x - I c)) = z := by
    rw [map_sub P, recombine, map_sub I (P x) c]
    dsimp only [z]
    abel
  refine ⟨c, ?_⟩
  rw [mass.pairing_split adjoint, detail, map_sub P, recombine, coarse, output,
    BilinForm.smul_left, BilinForm.smul_right, BilinForm.smul_left, BilinForm.smul_right]
  have ht : t * energy = residual := div_mul_cancel₀ residual energy_pos.ne'
  change t * (t * energy) + residual < (1 + t) * ((1 + t) * energy)
  calc
    _ < t * (t * energy) + residual + (energy + residual) := by linarith
    _ = (1 + t) * ((1 + t) * energy) := by rw [← ht]; ring

/-- Even nonlinear coarsening has only one reproducing choice at unit gain on differences. -/
theorem eq_massAdjoint_of_difference_contraction
    (mass : NestedMass Mc Mf I) (adjoint : IsAdjointPair Mc Mf I P) {R : E → C}
    (reproduces : ∀ c, R (I c) = c)
    (contracts : ∀ x x', Mc (R x - R x') (R x - R x') ≤ Mf (x - x') (x - x')) :
    R = P := by
  funext x
  by_contra different
  obtain ⟨c, witness⟩ := exists_amplified_difference mass adjoint different
  have h := contracts x (I c)
  rw [reproduces] at h
  exact witness.not_ge h

end Max.RemeshingIncrementalContraction

/-- info: 'Max.RemeshingIncrementalContraction.eq_massAdjoint_of_difference_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingIncrementalContraction.eq_massAdjoint_of_difference_contraction
