import Mathlib.Analysis.Calculus.MeanValue
import Max.Hypotheses.PolyMax.Height.Sampling.Maximum

/-! # Sampling a nonvanishing region at a prescribed denominator

The derivative budget is the number of coordinates times a uniform bound
on each partial derivative. This controls the loss over one mesh interval
in the sup norm, including the entire segment to the rounded point.
-/

set_option autoImplicit false
noncomputable section

namespace Max.Hypotheses.PolyMax.Height.Sampling

open Filter Set Topology

variable {ι : Type*}

/-- Coordinates on the grid with denominator `N`. -/
def grid (p : ι → ℤ) (N : ℕ) (i : ι) : ℝ := (p i : ℝ) / N

variable [Fintype ι]

/-- Approximate from below, retaining the closed cube and bounding each
integer numerator by the denominator. -/
theorem grid_near {x : ι → ℝ} (inside : ‖x‖ ≤ 1) {N : ℕ} (den : 0 < N) :
    ∃ p : ι → ℤ, (∀ i, (p i).natAbs ≤ N) ∧ ‖grid p N‖ ≤ 1 ∧
      ‖grid p N - x‖ ≤ 1 / (N : ℝ) := by
  let p (i : ι) := ⌊x i * (N : ℝ)⌋
  have pos : 0 < (N : ℝ) := by exact_mod_cast den
  have up (i : ι) : (p i : ℝ) ≤ x i * N := Int.floor_le _
  have bd (i : ι) : |(p i : ℝ)| ≤ N := by
    obtain ⟨hl, hu⟩ := abs_le.mp (cube.mp inside i)
    have lower : -(N : ℤ) ≤ p i := by
      apply Int.le_floor.mpr
      push_cast
      simpa using mul_le_mul_of_nonneg_right hl pos.le
    exact abs_le.mpr ⟨by exact_mod_cast lower,
      (up i).trans (by simpa using mul_le_mul_of_nonneg_right hu pos.le)⟩
  refine ⟨p, ?_, cube.mpr ?_, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  · intro i
    have h : |p i| ≤ (N : ℤ) := by exact_mod_cast bd i
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · intro i
    rw [grid, abs_div, abs_of_pos pos, div_le_iff₀ pos, one_mul]
    exact bd i
  · intro i
    have l : x i * N < (p i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [Pi.sub_apply, Real.norm_eq_abs, grid, div_sub' pos.ne', abs_div,
      abs_of_pos pos, div_le_div_iff_of_pos_right pos]
    exact abs_le.mpr ⟨by linarith, by linarith [up i]⟩

variable [DecidableEq ι]

/-- From entrywise bounds on a linear functional to its sup-norm bound. -/
theorem norm_le_of_entries {T : (ι → ℝ) →L[ℝ] ℝ} {B : ℝ} (pos : 0 ≤ B)
    (bound : ∀ i, |T (Pi.single i 1)| ≤ B) : ‖T‖ ≤ (Fintype.card ι : ℝ) * B := by
  refine T.opNorm_le_bound (by positivity) fun x => ?_
  have expand : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖T x‖ = ‖∑ i, x i • T (Pi.single i 1)‖ := by
      conv => lhs; rw [← expand]
      simp only [map_sum, map_smul]
    _ ≤ ∑ _i : ι, B * ‖x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using bound i)
        (norm_le_pi_norm x i) (norm_nonneg _) pos
    _ = (Fintype.card ι : ℝ) * B * ‖x‖ := by simp [mul_assoc]

variable {F : (ι → ℝ) → ℝ} {U : (ι → ℝ) → Prop}

/-- A witness with enough room in the derivative estimate gives an interior
grid witness in the same nonvanishing region, at any such denominator. -/
theorem sample (smooth : Differentiable ℝ F) (boundary : ∀ z, ‖z‖ = 1 → F z = 0)
    (stable : ∀ z, F z ≠ 0 → ∀ᶠ y in 𝓝 z, U y ↔ U z)
    {x : ι → ℝ} (inside : ‖x‖ ≤ 1) (good : U x) {B : ℝ} (pos : 0 ≤ B)
    (bound : ∀ z, ‖z‖ ≤ 1 → ∀ i, |fderiv ℝ F z (Pi.single i 1)| ≤ B)
    {N : ℕ} (den : 0 < N) (room : (Fintype.card ι : ℝ) * B / N < |F x|) :
    ∃ p : ι → ℤ, (∀ i, (p i).natAbs ≤ N) ∧ ‖grid p N‖ < 1 ∧
      F (grid p N) ≠ 0 ∧ U (grid p N) := by
  obtain ⟨p, bp, ip, near⟩ := grid_near inside den
  let D := Metric.closedBall (0 : ι → ℝ) 1
  let K := D ∩ Metric.closedBall x (1 / (N : ℝ))
  have cx : Convex ℝ D := convex_closedBall _ _
  have conn : IsPreconnected K := (cx.inter (convex_closedBall _ _)).isPreconnected
  have hx : x ∈ D := by simpa [D, Metric.mem_closedBall] using inside
  have xK : x ∈ K := ⟨hx, Metric.mem_closedBall_self (by positivity)⟩
  have pK : grid p N ∈ K :=
    ⟨by simpa [D, Metric.mem_closedBall] using ip,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using near⟩
  have norm (z) (hz : z ∈ D) : ‖fderiv ℝ F z‖ ≤ (Fintype.card ι : ℝ) * B :=
    norm_le_of_entries pos (bound z (by simpa [D, Metric.mem_closedBall] using hz))
  have live (z) (hz : z ∈ K) : F z ≠ 0 := by
    intro zero
    have dist : ‖z - x‖ ≤ 1 / (N : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
    have bad : |F x| < |F x| := calc
      |F x| = ‖F z - F x‖ := by simp [zero, Real.norm_eq_abs]
      _ ≤ (Fintype.card ι : ℝ) * B * ‖z - x‖ :=
        cx.norm_image_sub_le_of_norm_fderiv_le (fun y _ => smooth y) norm hx hz.1
      _ ≤ (Fintype.card ι : ℝ) * B * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left dist (by positivity)
      _ = (Fintype.card ι : ℝ) * B / N := by rw [mul_one_div]
      _ < |F x| := room
    exact lt_irrefl _ bad
  exact ⟨p, bp, interior_of_live boundary ip (live _ pK), live _ pK,
    propagate smooth.continuous stable conn live xK pK good⟩

end Max.Hypotheses.PolyMax.Height.Sampling
