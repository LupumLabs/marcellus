import Max.Remeshing.RemeshingScalarThreeStar

/-!
# A four-neighbor remote star in a scalar core

An alternating relation among the four extrapolated apex values constrains
the gradient cycle to the diagonals of the reciprocal spoke quadrilateral.
Positive face orientations make those diagonals independent.
-/

namespace Max.RemeshingScalarRankThree

open Max.RemeshingWhitneyNoDwellGeometry (Point dot)
open Max.RemeshingScalarCycle (det)
open Max.RemeshingScalarAffine (PlaneAffine dot_self_pos eq_of_gradient_and_value)
open Max.RemeshingScalarThreeStar (SpokeMatch spoke_gradient_sub)

set_option autoImplicit false

noncomputable section

private def reciprocal (u : Point) : Point := (dot u u)⁻¹ • u

private theorem ray_ne_zero {u v : Point} (positive : 0 < det u v) : u ≠ 0 := by
  rintro rfl
  simp [det] at positive

private theorem reciprocal_det_pos {u v : Point} (positive : 0 < det u v) :
    0 < det (reciprocal u) (reciprocal v) := by
  have right : v ≠ 0 := by
    rintro rfl
    simp [det] at positive
  calc
    0 < (dot u u)⁻¹ * (dot v v)⁻¹ * det u v :=
      mul_pos (mul_pos (inv_pos.mpr (dot_self_pos (ray_ne_zero positive)))
        (inv_pos.mpr (dot_self_pos right))) positive
    _ = det (reciprocal u) (reciprocal v) := by
      simp only [reciprocal, det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

private theorem diagonal_det (u v w x : Point) :
    det (u - w) (v - x) = det u v + det v w + det w x + det x u := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem coefficients_zero {u v : Point} {a b : ℝ}
    (nonparallel : det u v ≠ 0) (balance : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have first : a * u.1 + b * v.1 = 0 := congrArg Prod.fst balance
  have second : a * u.2 + b * v.2 = 0 := congrArg Prod.snd balance
  have left : a * det u v = 0 := by
    unfold det
    linear_combination v.2 * first - v.1 * second
  have right : b * det u v = 0 := by
    unfold det
    linear_combination u.1 * second - u.2 * first
  exact ⟨(mul_eq_zero.mp left).resolve_right nonparallel,
    (mul_eq_zero.mp right).resolve_right nonparallel⟩

private theorem gradient_jump {f g : PlaneAffine} {p x : Point}
    (nonzero : x - p ≠ 0) (matched : SpokeMatch f g p x) :
    f.gradient - g.gradient = (-2 * (f.value p - g.value p)) • reciprocal (x - p) := by
  have distinct : x ≠ p := fun h => nonzero (sub_eq_zero.mpr h)
  rw [spoke_gradient_sub distinct matched, reciprocal, smul_smul, div_eq_mul_inv]

/-- With four positive faces, alternating extrapolated values and all four
shared traces force one affine piece through the star. -/
theorem fourStar_affine_of_alternating_values {p u v w x : Point}
    {fUV fVW fWX fXU : PlaneAffine}
    (uv : 0 < det (u - p) (v - p)) (vw : 0 < det (v - p) (w - p))
    (wx : 0 < det (w - p) (x - p)) (xu : 0 < det (x - p) (u - p))
    (atU : SpokeMatch fXU fUV p u) (atV : SpokeMatch fUV fVW p v)
    (atW : SpokeMatch fVW fWX p w) (atX : SpokeMatch fWX fXU p x)
    (alternating : fUV.value p + fWX.value p = fVW.value p + fXU.value p) :
    fXU = fUV ∧ fUV = fVW ∧ fVW = fWX := by
  let u' := reciprocal (u - p)
  let v' := reciprocal (v - p)
  let w' := reciprocal (w - p)
  let x' := reciprocal (x - p)
  let a := -2 * (fXU.value p - fUV.value p)
  let b := -2 * (fUV.value p - fVW.value p)
  have jumpU : fXU.gradient - fUV.gradient = a • u' := gradient_jump (ray_ne_zero uv) atU
  have jumpV : fUV.gradient - fVW.gradient = b • v' := gradient_jump (ray_ne_zero vw) atV
  have jumpW : fVW.gradient - fWX.gradient = -(a • w') := by
    have opposite : -2 * (fVW.value p - fWX.value p) = -a := by
      dsimp [a]
      linarith only [alternating]
    rw [gradient_jump (ray_ne_zero wx) atW, opposite, neg_smul]
  have jumpX : fWX.gradient - fXU.gradient = -(b • x') := by
    have opposite : -2 * (fWX.value p - fXU.value p) = -b := by
      dsimp [b]
      linarith only [alternating]
    rw [gradient_jump (ray_ne_zero xu) atX, opposite, neg_smul]
  have balance : a • (u' - w') + b • (v' - x') = 0 := calc
    _ = a • u' + b • v' + -(a • w') + -(b • x') := by
      simp only [smul_sub]
      abel
    _ = _ := by rw [← jumpU, ← jumpV, ← jumpW, ← jumpX]; abel
  have orientation : 0 < det (u' - w') (v' - x') := by
    rw [diagonal_det]
    exact add_pos (add_pos (add_pos (reciprocal_det_pos uv) (reciprocal_det_pos vw))
      (reciprocal_det_pos wx)) (reciprocal_det_pos xu)
  obtain ⟨ha, hb⟩ := coefficients_zero orientation.ne' balance
  have firstValue : fXU.value p = fUV.value p := by
    dsimp [a] at ha
    linarith only [ha]
  have secondValue : fUV.value p = fVW.value p := by
    dsimp [b] at hb
    linarith only [hb]
  rw [ha, zero_smul, sub_eq_zero] at jumpU
  rw [hb, zero_smul, sub_eq_zero] at jumpV
  rw [ha, zero_smul, neg_zero, sub_eq_zero] at jumpW
  exact ⟨eq_of_gradient_and_value jumpU firstValue,
    eq_of_gradient_and_value jumpV secondValue,
    eq_of_gradient_and_value (x := p) jumpW (by linarith only [alternating, firstValue])⟩

/-- At the one-face remote run, the zero-sum cell values and odd remote
parity supply the four apex values. The two adjacent amplitudes vanish. -/
theorem remote_one_amplitudes_eq_zero {p u v w x : Point}
    {fUV fVW fWX fXU : PlaneAffine} {a c : ℝ}
    (uv : 0 < det (u - p) (v - p)) (vw : 0 < det (v - p) (w - p))
    (wx : 0 < det (w - p) (x - p)) (xu : 0 < det (x - p) (u - p))
    (atU : SpokeMatch fXU fUV p u) (atV : SpokeMatch fUV fVW p v)
    (atW : SpokeMatch fVW fWX p w) (atX : SpokeMatch fWX fXU p x)
    (remote : fUV.value p = 0) (after : fVW.value p = -2 * c)
    (central : fWX.value p = -2 * (a + c)) (before : fXU.value p = -2 * a) :
    a = 0 ∧ c = 0 := by
  obtain ⟨sameU, sameV, _⟩ := fourStar_affine_of_alternating_values uv vw wx xu
    atU atV atW atX (by rw [remote, after, central, before]; ring)
  rw [sameU, remote] at before
  rw [← sameV, remote] at after
  exact ⟨by linarith only [before], by linarith only [after]⟩

/-- Three full spoke matches and a fourth midpoint of value zero leave a
nonzero mode when the fourth trace is omitted. All four faces are positive. -/
theorem zero_midpoint_trace_counterexample :
    let p : Point := (0, 0)
    let u : Point := (1, 0)
    let v : Point := (0, 1)
    let w : Point := (-1, 0)
    let x : Point := (-1, -1)
    let fUV : PlaneAffine := ⟨(-8, 0), 0⟩
    let fVW : PlaneAffine := ⟨(-8, 4), -2⟩
    let fWX : PlaneAffine := ⟨(-12, 4), -4⟩
    let fXU : PlaneAffine := ⟨(-4, 0), -2⟩
    0 < det (u - p) (v - p) ∧ 0 < det (v - p) (w - p) ∧
    0 < det (w - p) (x - p) ∧ 0 < det (x - p) (u - p) ∧
    SpokeMatch fXU fUV p u ∧ SpokeMatch fUV fVW p v ∧ SpokeMatch fVW fWX p w ∧
    fWX.midpoint p x = 0 ∧ fXU.midpoint p x = 0 ∧
    fUV.value p = 0 ∧ fVW.value p = -2 ∧ fWX.value p = -4 ∧ fXU.value p = -2 ∧
    fWX.trace p x - fXU.trace p x = 12 := by
  norm_num [SpokeMatch, PlaneAffine.midpoint, PlaneAffine.value, PlaneAffine.trace_eq_det, det,
    Prod.fst_sub, Prod.snd_sub]

end
end Max.RemeshingScalarRankThree

/-- info: 'Max.RemeshingScalarRankThree.remote_one_amplitudes_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThree.remote_one_amplitudes_eq_zero
