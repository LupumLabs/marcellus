import Max.BackwardEuler.AttenuatedRationalMargin
import Mathlib.Analysis.Complex.Convex

/-! # Exact controls for geometric rounding

A translated square tests equality and failure at the displacement threshold when the target
damping is zero. A singleton tests arbitrarily small motion with zero inradius at positive
target damping.
-/

namespace Max.AttenuatedRationalMargin

noncomputable section
set_option autoImplicit false

open Set
open AttenuatedRotationReset (rowAdvance)
open NeutralQuadraticEnvelope (generator_coordinates)

private def squareCloud (i : Bool × Bool) : ℂ :=
  ⟨if i.1 then 1 else -1, if i.2 then 1 else -1⟩

private def square : Set ℂ := Complex.Rectangle ⟨-1, -1⟩ ⟨1, 1⟩

private theorem mem_square {z : ℂ} : z ∈ square ↔ |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  rw [square, Complex.Rectangle, Complex.mem_reProdIm]
  change z.re ∈ uIcc (-1) 1 ∧ z.im ∈ uIcc (-1) 1 ↔ _
  simp only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), mem_Icc, abs_le]

private theorem square_hull : convexHull ℝ (range squareCloud) = square := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      rw [mem_square]
      cases i <;> cases j <;> norm_num [squareCloud]
    · rw [square, Complex.rectangle_eq_convexHull]
      exact convex_convexHull _ _
  · unfold square
    refine Complex.Convex.rectangle_subset (convex_convexHull _ _) ?_ ?_ ?_ ?_
    all_goals apply subset_convexHull
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, true), rfl⟩
    · refine ⟨(false, true), ?_⟩
      apply Complex.ext <;> norm_num [squareCloud, Complex.mul_re, Complex.mul_im]
    · refine ⟨(true, false), ?_⟩
      apply Complex.ext <;> norm_num [squareCloud, Complex.mul_re, Complex.mul_im]

private theorem square_stable : MapsTo (rowAdvance (1 / 2))
    (convexHull ℝ (range squareCloud)) (convexHull ℝ (range squareCloud)) := by
  intro z hz
  rw [square_hull, mem_square] at hz ⊢
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz.1
  obtain ⟨h₃, h₄⟩ := abs_le.mp hz.2
  norm_num [rowAdvance, generator_coordinates, Complex.mul_re, Complex.mul_im, abs_le]
  constructor <;> constructor <;> linarith only [h₁, h₂, h₃, h₄]

/-- A unit horizontal translation meets the bound exactly. Any larger translation fails. -/
theorem closed_threshold_control :
    let y (e : ℝ) (i : Bool × Bool) := squareCloud i + (e : ℂ)
    MapsTo (rowAdvance 0) (convexHull ℝ (range (y 1))) (convexHull ℝ (range (y 1))) ∧
    ∀ δ : ℝ, 0 < δ → ¬ MapsTo (rowAdvance 0)
      (convexHull ℝ (range (y (1 + δ)))) (convexHull ℝ (range (y (1 + δ)))) := by
  dsimp only
  constructor
  · have inside : Metric.closedBall (0 : ℂ) 1 ⊆ convexHull ℝ (range squareCloud) := by
      intro z hz
      rw [square_hull, mem_square]
      have hn := mem_closedBall_zero_iff.mp hz
      exact ⟨(Complex.abs_re_le_norm z).trans hn, (Complex.abs_im_le_norm z).trans hn⟩
    apply mapsTo_of_vertex_displacement (e := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) inside square_stable (fun i => ?_) (by norm_num)
    simp
  · intro δ hδ stable
    have hrange : range (fun i => squareCloud i + ((1 + δ : ℝ) : ℂ)) ⊆ {z : ℂ | δ ≤ z.re} := by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      change δ ≤ (squareCloud (i, j) + ((1 + δ : ℝ) : ℂ)).re
      cases i <;> norm_num [squareCloud]
      linarith
    have hz := stable (subset_convexHull ℝ _ ⟨(false, false), rfl⟩)
    have h : δ ≤ (rowAdvance 0 (squareCloud (false, false) + ((1 + δ : ℝ) : ℂ))).re :=
      convexHull_min hrange (convex_halfSpace_re_ge δ) hz
    simp [rowAdvance] at h
    exact hδ.not_ge h

/-- A zero-radius hull can lose invariance under an arbitrarily small displacement. -/
theorem zero_inradius_control {e : ℝ} (he : 0 < e) :
    let x : Unit → ℂ := fun _ => 0
    let y : Unit → ℂ := fun _ => e
    MapsTo (rowAdvance (3 / 4)) (convexHull ℝ (range x)) (convexHull ℝ (range x)) ∧
    (∀ i, ‖y i - x i‖ = e) ∧ Metric.closedBall 0 0 ⊆ convexHull ℝ (range x) ∧
    ¬ MapsTo (rowAdvance (1 / 2)) (convexHull ℝ (range y)) (convexHull ℝ (range y)) := by
  dsimp only
  simp only [range_const, convexHull_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rowAdvance]
  · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
  · simp
  · intro stable
    have moved := stable (mem_singleton (e : ℂ))
    have him := congrArg Complex.im (mem_singleton_iff.mp moved)
    norm_num [rowAdvance, generator_coordinates, Complex.mul_re, Complex.mul_im] at him
    linarith only [he, him]

end
end Max.AttenuatedRationalMargin

/-- info: 'Max.AttenuatedRationalMargin.closed_threshold_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalMargin.closed_threshold_control

/-- info: 'Max.AttenuatedRationalMargin.zero_inradius_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalMargin.zero_inradius_control
