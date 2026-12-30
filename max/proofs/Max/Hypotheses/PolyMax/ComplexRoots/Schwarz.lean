import Max.Hypotheses.PolyMax.ComplexRoots.Removal
import Mathlib.Analysis.Complex.Schwarz

/-! # A Schwarz bound across finitely many exceptional parameters -/

namespace Max.Hypotheses.PolyMax.ComplexRoots.Removal

open Filter Topology Set

set_option autoImplicit false
noncomputable section

open Metric

variable {f : ℂ → ℂ} {R : ℝ}

/-- The unit bound includes exceptional points. The assigned values there
need not match their removable extensions, except at the test point one. -/
theorem punctured_schwarz (big : 1 < R)
    (good : ∀ᶠ z in cofinite, ‖z‖ < R → AnalyticAt ℂ f z)
    (bound : ∀ z, ‖z‖ < R → ‖f z‖ ≤ 1)
    (zero : Tendsto f (𝓝[≠] 0) (𝓝 0)) (regular : ContinuousAt f 1) :
    ‖f 1‖ ≤ 1/R := by
  have local_bound (z) (hz : z ∈ ball (0:ℂ) R) : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ 1 := by
    filter_upwards [(isOpen_ball.mem_nhds hz : ball (0:ℂ) R ∈ 𝓝 z) |>
      mem_nhdsWithin_of_mem_nhds] with w hw using bound w (by simpa using hw)
  have local_good (z) (hz : z ∈ ball (0:ℂ) R) : ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ f w := by
    filter_upwards [good.filter_mono (nhdsNE_le_cofinite z),
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] with w hw inside
    exact hw (by simpa using inside)
  have step (z) (hz : z ∈ ball (0:ℂ) R) := remove (local_good z hz) (local_bound z hz)
  have h0 : fill f 0 = 0 := zero.limUnder_eq
  have an : DifferentiableOn ℂ (fill f) (ball (0:ℂ) R) :=
    fun z hz => (step z hz).1.differentiableAt.differentiableWithinAt
  have fits : MapsTo (fill f) (ball (0:ℂ) R) (closedBall (fill f 0) 1) := by
    intro z hz
    rw [mem_closedBall,h0,dist_zero_right]
    exact le_of_tendsto (step z hz).2.norm (local_bound z hz)
  have inside : (1:ℂ) ∈ ball (0:ℂ) R := by simpa using big
  simpa only [h0,fill_eq regular,dist_zero_right,norm_one,mul_one] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball an fits inside

/-- A finite set of exceptional parameters cannot separate two regular
points of a disc. Test equality to the first value by an indicator. -/
theorem same_value {α : Type*} {g : ℂ → α}
    (almost : ∀ᶠ z in cofinite, ‖z‖ < 2 → ∀ᶠ w in 𝓝 z, g w = g z)
    (left : ∀ᶠ w in 𝓝 (0:ℂ), g w = g 0)
    (right : ∀ᶠ w in 𝓝 (1:ℂ), g w = g 1) : g 0 = g 1 := by
  classical
  let f := fun z => if g z = g 0 then (0:ℂ) else 1
  have step (z : ℂ) (h : ∀ᶠ w in 𝓝 z, g w = g z) : AnalyticAt ℂ f z := by
    refine (analyticAt_const (v := f z)).congr ?_
    filter_upwards [h] with w hw
    simp [f,hw]
  have good : ∀ᶠ z in cofinite, ‖z‖ < 2 → AnalyticAt ℂ f z :=
    almost.mono fun z hz h => step z (hz h)
  have zero : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    have h := (step 0 left).continuousAt.continuousWithinAt (s := {(0:ℂ)}ᶜ)
    simpa [ContinuousWithinAt,f] using h
  have bound (z : ℂ) (_ : ‖z‖ < 2) : ‖f z‖ ≤ 1 := by unfold f; split <;> simp
  have small := punctured_schwarz (by norm_num) good bound zero (step 1 right).continuousAt
  by_contra ne
  norm_num [f,Ne.symm ne] at small

end
end Max.Hypotheses.PolyMax.ComplexRoots.Removal
