import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sampling in a finite-dimensional cube

We use the sup norm. The side condition on a point is locally constant wherever
the objective is nonzero. It can change arbitrarily on its zero set.
-/

set_option autoImplicit false
noncomputable section

open Filter Set Topology

namespace Max.Hypotheses.PolyMax.Height.Sampling

section Connected

variable {E : Type*} [TopologicalSpace E] {F : E → ℝ} {U : E → Prop}

theorem open_live (cont : Continuous F)
    (stable : ∀ z, F z ≠ 0 → ∀ᶠ y in 𝓝 z, U y ↔ U z) :
    IsOpen {z | F z ≠ 0 ∧ U z} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hx, ux⟩
  filter_upwards [cont.continuousAt.eventually_ne hx, stable x hx] with y hy uy
  exact ⟨hy, uy.mpr ux⟩

theorem open_live_not (cont : Continuous F)
    (stable : ∀ z, F z ≠ 0 → ∀ᶠ y in 𝓝 z, U y ↔ U z) :
    IsOpen {z | F z ≠ 0 ∧ ¬ U z} :=
  open_live (U := fun z => ¬ U z) cont fun z hz => (stable z hz).mono fun _ h => not_congr h

/-- A nonvanishing connected region retains its side condition throughout. -/
theorem propagate (cont : Continuous F)
    (stable : ∀ z, F z ≠ 0 → ∀ᶠ y in 𝓝 z, U y ↔ U z)
    {K : Set E} (conn : IsPreconnected K) (live : ∀ z ∈ K, F z ≠ 0)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (good : U x) : U y := by
  by_contra bad
  have cover : K ⊆ {z | F z ≠ 0 ∧ U z} ∪ {z | F z ≠ 0 ∧ ¬ U z} := by
    intro z hz
    exact (em (U z)).imp (And.intro (live z hz)) (And.intro (live z hz))
  obtain ⟨_, _, ⟨_, yes⟩, _, no⟩ :=
    conn _ _ (open_live cont stable) (open_live_not cont stable) cover
      ⟨x, hx, live x hx, good⟩ ⟨y, hy, live y hy, bad⟩
  exact no yes

end Connected

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}

theorem cube {x : ι → ℝ} : ‖x‖ ≤ 1 ↔ ∀ i, |x i| ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]

theorem open_cube {x : ι → ℝ} : ‖x‖ < 1 ↔ ∀ i, |x i| < 1 := by
  simp only [pi_norm_lt_iff zero_lt_one, Real.norm_eq_abs]

theorem interior_of_live (boundary : ∀ z, ‖z‖ = 1 → F z = 0)
    {x : ι → ℝ} (inside : ‖x‖ ≤ 1) (live : F x ≠ 0) : ‖x‖ < 1 :=
  inside.lt_of_ne fun h => live (boundary x h)

/-- The linear perturbation with the prescribed coordinate slopes. -/
def dot (a : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)

theorem dot_apply (a z : ι → ℝ) : dot a z = ∑ i, a i * z i := by
  simp [dot]

@[simp] theorem dot_single [DecidableEq ι] (a : ι → ℝ) (i : ι) :
    dot a (Pi.single i 1) = a i := by
  simp [dot_apply, Pi.single_apply]

theorem dot_abs_le (a : ι → ℝ) {z : ι → ℝ} (hz : ‖z‖ ≤ 1) :
    |dot a z| ≤ ∑ i, |a i| := by
  rw [dot_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (cube.mp hz i)

end Max.Hypotheses.PolyMax.Height.Sampling
